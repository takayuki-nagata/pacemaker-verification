-- SPDX-License-Identifier: GPL-2.0-or-later
import PcmkVerif.Model.Controld.Expect
import PcmkVerif.Proofs.ControldTransition

/-!
# The model of what clients ask for against the design properties

The model of a request to erase the history of the resource, and of one to remove a node, has the design
properties of them (`design_*`), and steps for what they say can happen (`can_*`, each by an example). As in
`PcmkVerif.Proofs.ControldTransition`, the theorems are about the function of the model for one event, and a
`seen*` definition says what the function shows in the words of a property. The model has a client that asks a node whose CIB manager lets the entry be
deleted, and only operations that are recorded.
-/

namespace PcmkVerif.Proofs.Controld

open PcmkVerif.Model
open PcmkVerif.Model.Controld
open PcmkVerif.Model.Controld.Design (State Input Task ActionName)
open PcmkVerif.Model.Election (NodeId Reading)

/-! ## The request -/

/-- Whether a client whose request waited is told now, or one that asks now. -/
def tells (s : Step) : Bool := s.out.any fun | .erased true => true | _ => false

/-- What the controller `n`, which knows of an operation, shows as a client asks. That it forgets is seen from
that it knows of none afterwards and has the entry deleted, and that the clients of earlier requests are told
from that none waits any more. -/
def seenEraseTaken (n : Node) (known busy : Bool) : Design.EraseTaken :=
  let s := eraseAsked known busy { n }
  { known, erasable := true, busy, unregisters := s.out.any fun | .unregisters => true | _ => false,
    forgets := s.n.te.all (·.held.isNone) && s.out.any fun | .erased _ => true | _ => false,
    told := if tells s then some true else none, earlier := s.n.te.all (!·.waits) }

theorem design_eraseTaken (n : Node) (e : Engine) (known busy : Bool) (he : n.te = some e)
    (hh : e.held.isSome = true) :
    Design.designEraseTaken (seenEraseTaken n known busy) := by
  have hh : e.held.isNone = false := by cases h : e.held <;> simp_all
  cases known <;> cases busy <;>
    simp [Design.designEraseTaken, seenEraseTaken, eraseAsked, forget, tells, Step.emit, Step.map,
      Node.onEngine, he, hh]

/-- A client that asks again while the operation is still under way is told that the history was deleted. -/
theorem can_tell_while_busy :
    let n := { serving with te := serving.te.map ({ · with waits := true }) }
    tells (eraseAsked false true { n }) = true := by decide +kernel

/-! ## The operations of a dropped resource -/

/-- Whether the DC `n` has taken the result `d` of its own operation in the step `s` without a record: its
transition is as after `matchResult`. -/
def takesOwn (n : Node) (d : Done) (s : Step) : Bool :=
  n.dc && !s.out.any writesRecord &&
    s.n.te.map (·.actions) = (matchResult d { n }).n.te.map (·.actions)

/-- What the controller `n` shows as an operation ends whose resource was dropped, with the client still
waiting. That the resource is gone is the same as the operation ends and as the controller takes that, since
this is one step. A DC is not sent the result of its own operation, but takes it at once (`takesOwn`). -/
def seenErasedResult (n : Node) (registered isCancelled early : Bool) (d : Done) : Design.ErasedResult :=
  let s := looseEnd registered d early { n }
  { recorded := true, cancelled := isCancelled, gone := !registered, registered,
    writes := s.out.any writesRecord,
    tellsDc := takesOwn n d s || s.out.any fun | .send _ (.result _) | .direct _ => true | _ => false,
    erases := s.out.any fun | .erased _ => true | _ => false, answers := tells s }

/-- What the DC makes of a result writes nothing, sends nothing and has nothing erased. -/
theorem matchResult_out (d : Done) (n : Node) (p : Effect → Bool) (h : ∀ d o, p (.counted d o) = false) :
    (matchResult d { n }).out.any p = false := by
  unfold matchResult
  repeat' split
  all_goals first | rfl | (dsimp only; split <;> simp [Step.emit, Step.map, h])

theorem matchResult_waits (d : Done) (n : Node) :
    (matchResult d { n }).n.te.any (·.waits) = n.te.any (·.waits) := by
  have ha (n : Node) (p : Nat) : (n.abort p).te.any (·.waits) = n.te.any (·.waits) := by
    unfold Node.abort
    repeat' split
    all_goals simp_all [Node.push]
  have hs (f : GraphAction → GraphAction) (i : Nat) :
      (n.onEngine (·.setAction i f)).te.any (·.waits) = n.te.any (·.waits) := by
    simp only [Node.onEngine, Option.any_map]; rfl
  unfold matchResult
  repeat' split
  all_goals first
    | rfl
    | exact ha ..
    | (dsimp only; split
       · exact (ha ..).trans (hs ..)
       · exact hs ..)

/-- What the DC makes of a result does not depend on what the step did before. -/
theorem matchResult_n (d : Done) (s : Step) : (matchResult d s).n = (matchResult d { n := s.n }).n := by
  unfold matchResult
  dsimp only
  repeat' split
  all_goals first | rfl | simp_all

theorem design_erasedResult (n : Node) (e : Engine) (registered early : Bool) (d : Done)
    (he : n.te = some e) (hw : e.waits = true) :
    Design.designErasedResult (seenErasedResult n registered false early d) := by
  cases registered
  · have h1 := matchResult_out d n writesRecord fun _ _ => rfl
    have h2 := matchResult_waits d n
    cases hd : n.dc <;> cases early <;>
      simp_all [Design.designErasedResult, seenErasedResult, looseEnd, forget, tellDc, tells, writesRecord,
        Step.emit, Step.map, takesOwn, Node.onEngine, Function.comp_def]
  · simp [Design.designErasedResult, seenErasedResult, looseEnd, reportEnd, tells, writesRecord, Step.emit,
      Step.map, takesOwn]

/-- An operation that is dropped before it began: the resource is not registered as it ends. -/
theorem design_erasedResult_dropped (n : Node) (e : Engine) (early : Bool) (o : Order)
    (he : n.te = some e) (hw : e.waits = true) :
    Design.designErasedResult (seenErasedResult n false true early (cancelled o)) := by
  have h := design_erasedResult n e false early (cancelled o) he hw
  exact ⟨by simpa [seenErasedResult] using h.1, by simp [seenErasedResult], h.2.2⟩

/-- An operation that is under way as the history is erased ends without a record, and the client is told then. -/
theorem can_drop_loose :
    let o := orderOf 1 3 1 .stop 1
    let n := (erase {} true true [] false serving).n
    let s := looseEnds {} false ⟨o, .stopped⟩ false n
    tells s = true ∧ s.out.any writesRecord = false ∧
      s.out.contains (.send none (.result ⟨o, .stopped⟩)) = true := by decide +kernel

/-- What the DC `n` with the action `a` makes of an operation that was dropped before it began. -/
def seenDropped (n : Node) (a : GraphAction) : Design.DroppedTaken :=
  let m := (matchResult (cancelled a.order) { n }).n
  let now := m.te.bind (·.actions[a.order.name.action]?)
  let current := n.graph = .running && !a.confirmed
  { expectsZero := (cancelled a.order).outcome = expected a.order.task, current,
    ends := !a.confirmed && now.any (·.confirmed), fails := !a.confirmed && now.any (·.failed) }

/-- An abort leaves the actions alone. -/
theorem abort_actions (n : Node) (priority : Nat) (restart : Bool) :
    (n.abort priority restart).te.map (·.actions) = n.te.map (·.actions) := by
  unfold Node.abort
  repeat' split
  all_goals simp_all [Node.push]

theorem design_droppedTaken (n : Node) (e : Engine) (a : GraphAction) (he : n.te = some e)
    (hn : e.named a.order.name = some a) (ha : e.actions[a.order.name.action]? = some a)
    (hf : a.confirmed = false → a.failed = false) : Design.designDroppedTaken (seenDropped n a) := by
  have look (m : Node) (l : List GraphAction) (h : m.te.map (·.actions) = some l) (i : Nat) :
      m.te.bind (·.actions[i]?) = l[i]? := by cases hm : m.te <;> simp_all
  have ho : (cancelled a.order).order = a.order := rfl
  unfold Design.designDroppedTaken seenDropped matchResult
  cases hc : a.confirmed
  · have hf := hf hc
    by_cases hr : n.graph = .running
    · have hs (f : GraphAction → GraphAction) (p : Nat) (b : Bool) :
          ((n.onEngine (·.setAction a.order.name.action f)).abort p b).te.bind
            (·.actions[a.order.name.action]?) = some (f a) := by
        rw [look _ _ ((abort_actions ..).trans (by simp [Node.onEngine, he]; rfl))]
        simp [Engine.setAction, ha]
      by_cases hx : (cancelled a.order).outcome = expected a.order.task <;>
        simp [he, hn, ho, hc, hf, hr, hx, Step.map, Step.emit, hs]
      simp [Node.onEngine, he, Engine.setAction, ha]
    · have hk := look n.abort e.actions ((abort_actions ..).trans (by simp [he])) a.order.name.action
      simp [he, hr, hk, ha, hc, hf, Step.map]
  · simp

/-- A start and a stop that were never carried out look as if they had been. -/
theorem dropped_succeeds (o : Order) (h : o.task ≠ .other) :
    (cancelled o).outcome = expected o.task := by
  cases ht : o.task <;> simp_all [cancelled, expected]

/-- The DC counts a stop that was dropped before it began, and orders the start that was to come after it. -/
theorem can_count_dropped :
    let n := begins true 4 [{ task := .stop, node := 1 }, { task := .start, node := 2, inputs := [0] }]
      { leading with state := .policyEngine, graph := .done }
    let n := (drive {} driveFuel { n }).n
    let s := drive {} driveFuel (takes {} (cancelled (orderOf 1 4 0 .stop 1)) n)
    s.out.any (fun | .ordered o => o.task = .start && o.node = 2 | _ => false) = true := by decide +kernel

/-! ## A start whose resource is gone -/

/-- Begin an operation whose metadata has come (`metadataComes`), with the resource registered or not. -/
def beginLate (registered : Bool) (o : Order) (s : Step) : Step :=
  if registered then beginOrder o s else beginUnregistered o s

/-- What the controller `n` shows as it begins the operation `o`. -/
def seenBegunLate (n : Node) (registered : Bool) (o : Order) : Design.BegunLate :=
  let s := beginLate registered o { n }
  { recorded := true, registered, pending := s.out.any fun | .begin _ | .notBegun _ => true | _ => false,
    begins := s.out.any fun | .begin _ => true | _ => false,
    tellsDc := takesOwn n ⟨o, .refused⟩ s || s.out.any fun | .send _ (.result _) => true | _ => false,
    fails := s.n.queue.head?.any (·.input = .input .fail) }

theorem matchResult_emits (d : Done) (s : Step) (x : Effect) (h : x ∈ s.out) : x ∈ (matchResult d s).out := by
  unfold matchResult
  repeat' split
  all_goals first | exact h | (dsimp only; split <;> simp [Step.emit, Step.map, h])

theorem design_unregistered (n : Node) (registered : Bool) (o : Order) (hr : n.refuses o = false)
    (hq : n.queue = []) : Design.designUnregistered (seenBegunLate n registered o) := by
  cases registered
  · have none_ (p : Effect → Bool) (h : ∀ d a, p (.counted d a) = false) (hp : p (.notBegun o) = false)
        (ms : List Nat) :
        (matchResult ⟨o, .refused⟩ { n, out := [.notBegun o], marks := ms }).out.any p = false := by
      unfold matchResult
      repeat' split
      all_goals first
        | (simp [hp, Step.map]; done)
        | (dsimp only; split <;> simp [Step.emit, Step.map, h, hp])
    have hb := none_ (fun | .begin _ => true | _ => false) (fun _ _ => rfl) rfl
    have hw := none_ writesRecord (fun _ _ => rfl) rfl
    have hp (ms : List Nat) : ((matchResult ⟨o, .refused⟩ { n, out := [.notBegun o], marks := ms }).out.any
        fun | .begin _ | .notBegun _ => true | _ => false) = true :=
      List.any_eq_true.2 ⟨_, matchResult_emits _ _ (.notBegun o) (by simp), rfl⟩
    have hn (ms : List Nat) := matchResult_n ⟨o, .refused⟩ { n, out := [.notBegun o], marks := ms }
    refine ⟨?_, ?_, fun _ => ?_, ?_⟩ <;> cases hd : n.dc <;>
      simp only [seenBegunLate, beginLate, beginUnregistered, tellDc, Step.emit, Step.map, Node.raiseError,
        takesOwn, hr, hd, hb, hw, hp, hn, Bool.false_eq_true, ite_false, ite_true, List.nil_append] <;>
      simp
  · simp [Design.designUnregistered, seenBegunLate, beginLate, beginOrder, hr, Step.emit, hq]

/-- A start that waits for the metadata as the history is erased fails, and with it the controller: it is
taken into the record as pending, and the controller exits. -/
theorem can_fail_unregistered :
    let o := orderOf 1 3 1 .start 1
    let n := (takeOrder o { n := serving }).n
    let n := (erase {} true false [] false n).n
    let s := metadataComes {} 0 n (registered := false)
    s.out.contains (.notBegun o) = true ∧ s.n.exited = true := by decide +kernel

/-! ## A controller that failed -/

/-- What the controller `n` with the engine `e` shows as it takes the input for a failure in the state `last`. -/
def seenFailed (last : State) (n : Node) (e : Engine) : Design.Failed :=
  let acts := haltActs last .fail
  let reconnects := acts.any fun | .reconnect => true | _ => false
  let after := if reconnects then (doReconnect { n }).n.te else n.te
  { state := last, stopsGraph := acts.any fun | .cancel => true | _ => false, reconnects,
    forgets := after ≠ some e && after.all fun x => x.held.isNone && !x.waits }

theorem design_reconnect (last : State) (n : Node) (e : Engine) (he : n.te = some e)
    (h : e.held.isSome = true) : Design.designReconnect (seenFailed last n e) := by
  have hn : ({ e with held := none, waits := false } : Engine) ≠ e := fun x => by
    have := congrArg (·.held) x; simp only at this; simp [← this] at h
  cases last <;> simp [Design.designReconnect, seenFailed, haltActs, doReconnect, Step.map, he, hn]

/-- A DC whose own start fails for the erasure stays the DC, and knows nothing of its node any more. -/
theorem can_reconnect :
    let o := orderOf 1 3 1 .start 0
    let n := { leading with state := .transitionEngine, graph := .running,
                            te := leading.te.map ({ · with held := some ⟨o, .running⟩, asking := [o] }) }
    let m := (metadataComes {} 0 n (registered := false)).n
    m.dc = true ∧ m.exited = false ∧ m.te.any (·.held.isNone) = true := by decide +kernel

/-! ## The DC -/

/-- What the DC `n` shows of an erasure on the request of a client, if
the part's CIBs had an entry or not. The model has no action that takes a node down, and no two requests in one
second. -/
def seenErasure (n : Node) (entry : Bool) : Design.EraseSeen :=
  { fromDc := false, entry, down := false, refresh := true, newer := true,
    aborts := erasureShows true entry && abortedNow n (lookAnew { n }).n }

theorem design_eraseSeen (n : Node) (e : Engine) (entry : Bool) (he : n.te = some e) (hg : n.graph ≠ .gone)
    (hs : n.state.leavesGraph = false) (hw : n.watches = true) : Design.designEraseSeen (seenErasure n entry) := by
  simp [Design.designEraseSeen, seenErasure, erasureShows, lookAnew, hw, Step.map, abort_shows n e he hg hs]

/-! ## The removal of a node -/

/-- What the controller `n` shows of the node `p` as the message comes that has the node `q` forgotten. -/
def seenForget (n : Node) (src p q : NodeId) : Design.Forgotten :=
  { reached := true, named := p = q, active := n.active p, before := n.knows p,
    after := (receive src (.forget q) n).knows p }

theorem receive_forget (n : Node) (src q : NodeId) : receive src (.forget q) n = n.wake.forgetNode q := by
  simp [receive, Msg.fromDc, Msg.toDc]

/-- What a controller knows of a node after it forgot another, or this one. -/
theorem forgetNode_peers (n : Node) (p q : NodeId) : (n.forgetNode q).peers[p]? =
    if p = q ∧ n.active q = false then n.peers[p]?.map fun _ => {} else n.peers[p]? := by
  unfold Node.forgetNode Node.setPeer
  by_cases ha : n.active q = true
  · simp [ha]
  · rw [ite_eq_right ha]
    by_cases h : p = q
    · subst h; simp [ha]
    · simp [h, Ne.symm h]

theorem design_forget (n : Node) (src p q : NodeId) : Design.designForget (seenForget n src p q) := by
  have hw : n.wake.peers = n.peers := rfl
  have ha : n.wake.active q = n.active q := rfl
  simp only [Design.designForget, seenForget, receive_forget, Node.knows, forgetNode_peers, hw, ha]
  by_cases h : p = q
  · subst h
    cases n.peers[p]? <;> cases n.active p <;> simp
  · simp [h]

/-- A controller forgets a node that is down, and keeps one that is active. -/
theorem can_forget :
    let n := { leading with peers := leading.peers ++ [{ known := true }] }
    n.knows 2 = true ∧ (receive 1 (.forget 2) n).knows 2 = false ∧
      n.active 1 = true ∧ (receive 1 (.forget 1) n).knows 1 = true := by decide +kernel

/-- To remove the node `named` leaves what a controller knows of the others as it was, active or not, and also
their entries in the CIB. -/
theorem removes_only_named (n : Node) (src named : NodeId) (nodes : List NodeId) :
    Expect.expectRemovesOnlyNamed (Node := NodeId) (Standing := Option Peer × Bool)
      { named, changed := fun _ => False, before := fun q => (n.peers[q]?, nodes.contains q),
        after := fun q => ((receive src (.forget named) n).peers[q]?, (nodes.erase named).contains q) } := by
  intro q hq _
  have hw : n.wake.peers = n.peers := rfl
  have hc : (nodes.erase named).contains q = nodes.contains q := by
    rw [Bool.eq_iff_iff]; simp [List.mem_erase_of_ne hq]
  simp only at hq ⊢
  simp [receive_forget, forgetNode_peers, hw, hq]

/-- What the controller `n` writes of all nodes on an occasion. The model keeps one entry of a node for the two
that the CIB has, among the nodes and in the status, and Corosync's list can always be read. -/
def seenNodes (n : Node) (occasion : Design.NodesOccasion) (configured : List NodeId) :
    Design.NodesWritten NodeId :=
  let w := n.nodesWritten occasion configured
  { occasion, isDc := n.dc, usable := true, configured := fun p => p ∈ configured,
    known := fun p => p ∈ n.ids ∧ n.knows p = true, seen := fun p => p ∈ n.ids ∧ n.knows p = true,
    writes := w.isSome, node := fun p => p ∈ w.getD [], state := fun p => n.dc = true ∧ p ∈ w.getD [] }

theorem design_nodesWritten (n : Node) (occasion : Design.NodesOccasion) (configured : List NodeId)
    (h : occasion = .started → n.dc = false) :
    Design.designNodesWritten (seenNodes n occasion configured) := by
  by_cases ho : occasion = .started
  · simp [Design.designNodesWritten, seenNodes, Node.nodesWritten, ho, h ho]
  · cases hd : n.dc <;> simp [Design.designNodesWritten, seenNodes, Node.nodesWritten, ho, hd]

/-- As a join is over, the controller writes the nodes. -/
theorem enter_writes (n : Node) (h : n.state = .policyEngine) (hw : n.writes = none) :
    (n.enter .finalizeJoin).writes = n.nodesWritten .joined [] := by
  have hc (m : Node) : m.checkCounts.writes = m.writes := by
    unfold Node.checkCounts Node.raise Node.push Node.raiseFirst
    repeat' split
    all_goals simp [Node.say]
  simp only [Node.enter, Node.writeNodes, Node.want, Node.unwant, h, hc]
  simp [Node.say, Node.log, hw]
  rfl

/-- A DC that did not get the message writes the removed node into the CIB again as the membership changes. -/
theorem can_write_back :
    let n := { leading with peers := leading.peers ++ [{ known := true }] }
    (membershipChanged {} 2 [0, 1] true n).n.writes = some [0, 1, 2] ∧
      (membershipChanged {} 2 [0, 1] true (receive 1 (.forget 2) n)).n.writes = some [0, 1] := by decide +kernel

end PcmkVerif.Proofs.Controld
