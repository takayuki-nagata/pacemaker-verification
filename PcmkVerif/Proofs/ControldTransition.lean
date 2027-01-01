-- SPDX-License-Identifier: GPL-2.0-or-later
import PcmkVerif.Proofs.ControldDesign

/-!
# The model of the transitions against the design properties

The model of what a controller does with transitions (`PcmkVerif.Model.Controld.Transition`) has the
design properties of them (`design_*`), and it has steps for what they say can happen (`can_*`, each
by an example). As in `PcmkVerif.Proofs.ControldDesign`, the theorems are about the function of the model
for one event, not about the whole step of the state machine around it, and a `seen*` definition says what
the function shows in the words of a property. `coverage/design/controld.json` lists what they leave
open. None of them depends on the scheduler of the model (`plans`), which is ours.
-/

namespace PcmkVerif.Proofs.Controld

open PcmkVerif.Model
open PcmkVerif.Model.Controld
open PcmkVerif.Model.Controld.Design (State Input Task ActionName)
open PcmkVerif.Model.Election (NodeId Reading)

attribute [local simp] Node.say Step.say

/-! ## Which actions are ordered, and when a transition is over -/

/-- What the DC `n` with the engine `e` shows of the action `a` as it goes through the graph: it orders one
after another of those that fire (`drive_orders`). -/
def seenFiring (n : Node) (e : Engine) (a : GraphAction) : Design.Firing :=
  { running := n.graph = .running, state := n.state, waiting := e.waiting a, failed := e.failures a,
    foremost := a.priority = topPriority, outranked := a.priority < e.aborted, pseudo := false,
    full := false, busy := false, begun := n.goesOn && e.fires a }

theorem design_ordered (n : Node) (e : Engine) (a : GraphAction) (hx : n.exited = false)
    (h1 : a.ordered = false) (h2 : a.confirmed = false) (h3 : a.givenUp = false) :
    Design.designOrdered (seenFiring n e a) := by
  simp only [Design.designOrdered, seenFiring, Node.goesOn, Engine.fires, hx, h1, h2, h3]
  cases n.state.leavesGraph <;> simp [and_assoc]

/-- What was ordered, has ended or was given up is not ordered (again). -/
theorem fires_once (e : Engine) (a : GraphAction) (h : e.fires a = true) :
    a.ordered = false ∧ a.confirmed = false ∧ a.givenUp = false := by
  simp only [Engine.fires, Bool.and_eq_true, Bool.not_eq_true'] at h
  exact ⟨h.1.1.1.1.1, h.1.1.1.1.2, h.1.1.1.2⟩

/-- The action that the DC orders next is one that fires, and there is one if any does. -/
theorem ready_fires (e : Engine) :
    (∀ i, e.ready = some i → ∃ a, e.actions[i]? = some a ∧ e.fires a = true) ∧
      (e.ready = none ↔ ∀ a ∈ e.actions, e.fires a = false) := by
  constructor
  · intro i h
    obtain ⟨hl, hf, _⟩ := List.findIdx?_eq_some_iff_getElem.1 h
    exact ⟨e.actions[i], List.getElem?_eq_getElem hl, hf⟩
  · simp [Engine.ready, List.findIdx?_eq_none_iff]

/-- The DC orders what fires, one after another, until nothing does; then it ends the transition if that
is over. -/
theorem drive_orders (r : Reading) (fuel : Nat) (s : Step) (e : Engine) (he : s.n.te = some e) :
    drive r (fuel + 1) s =
      if s.n.goesOn = false then s else match e.ready with
        | some i => drive r fuel (orderAction i s)
        | none => if e.over then s.andThen (graphEnds r e.restart) else s := by
  rw [drive]; simp only [he]; cases s.n.goesOn <;> rfl

/-- What the DC shows as it has gone through the graph. -/
def seenPass (e : Engine) : Design.Pass :=
  { underway := e.underway, begun := (e.ready.map fun _ => 1).getD 0,
    left := e.actions.countP fun a => !a.ordered, over := e.over }

theorem design_over (e : Engine) : Design.designOver (seenPass e) := by
  unfold Design.designOver seenPass Engine.over
  cases e.ready <;> simp

/-! ## Aborts, and the answers of the scheduler -/

/-- What the controller `n` with the engine `e` shows as it aborts its transition. That it awaits no answer
is how the model is made: its scheduler reads the CIB and answers in one step. -/
def seenAborted (n : Node) (e : Engine) (priority : Nat) : Design.Aborted :=
  let m := n.abort priority
  let raises := n.queue.length < m.queue.length
  { state := n.state, running := n.graph = .running, priority, before := e.aborted,
    after := (m.te.map (·.aborted)).getD 0, awaitsAnswer := false, raises,
    asks := raises && (n.take { input := .calculate }).state = .policyEngine,
    stillRuns := m.graph = .running }

/-- In which states the input for asking the scheduler has it asked. -/
theorem calculate_state (n : Node) :
    (n.take { input := .calculate }).state = .policyEngine ↔
      n.state ∈ [State.idle, .policyEngine, .transitionEngine] := by
  simp only [Node.take, List.foldl_nil]
  by_cases h1 : n.state = .idle <;> by_cases h2 : n.state = .transitionEngine <;>
    simp [h1, h2, enter_keeps]

theorem design_aborted (n : Node) (e : Engine) (priority : Nat) (he : n.te = some e)
    (hg : n.graph ≠ .gone) : Design.designAborted (seenAborted n e priority) := by
  unfold Design.designAborted seenAborted
  have hc := calculate_state n
  simp only [Bool.and_eq_true, decide_eq_true_eq, hc]
  unfold Node.abort
  cases hs : n.state.leavesGraph <;> cases h : n.graph <;> simp_all [Node.push]

/-- An abort that ran, of an engine without one before. -/
def abortedNow (before after : Node) : Bool :=
  before.queue.length < after.queue.length || (after.te.any fun e => e.aborted ≠ 0)

/-- What the DC `n` shows as it takes the answer `ps` of the scheduler, the transition number `graph`.
`transition-delay` is not in the model. -/
def seenAnswer (n : Node) (current : Bool) (graph : Nat) (ps : List Planned) : Design.AnswerTaken :=
  let m := begins current graph ps n
  { state := n.state, running := n.graph = .running, current, delayed := false,
    begins := n.graph ≠ .running && m.graph = .running &&
      (m.te.any fun e => e.graph = graph && e.actions = e.unpack graph ps),
    aborts := n.queue.length < m.queue.length || (n.graph = .running && abortedNow n m) }

theorem design_answerTaken (n : Node) (e : Engine) (current : Bool) (graph : Nat)
    (ps : List Planned) (he : n.te = some e) (ha : e.aborted = 0) (hd : n.dc = true)
    (hx : n.exited = false) (hg : n.graph ≠ .gone) :
    Design.designAnswerTaken (seenAnswer n current graph ps) := by
  unfold Design.designAnswerTaken seenAnswer begins abortedNow Node.abort
  by_cases hs : n.state = .policyEngine
  · cases current <;> cases h : n.graph <;>
      simp_all [State.leavesGraph, Node.push, graphStarts, Node.noDowns, Node.onEngine, Engine.unpack,
        Engine.term, topPriority]
  · simp [hs, he, ha]

/-! ## Orders, on the node -/

/-- Whether a node asks the agent for its metadata before it begins an order. -/
def asksAgent (n : Node) (o : Order) : Bool :=
  match n.te, (takeOrder o { n }).n.te with
  | some e, some e' => e'.asking.length = e.asking.length + 1
  | _, _ => false

/-- What a node shows of the order `o`: it takes it as `n`, and begins or refuses it as `m`, which is `n`
itself unless it asks the agent first. Of the agent, only that it has metadata that matter; the
shutdown of a node is not in the model, and a controller that is gone has no orders left. The sender
is no argument of the functions (`fromItsDc`, `sameDc`). -/
def seenOrder (n m : Node) (cached : Bool) (o : Order) (fromItsDc sameDc : Bool) :
    Design.OrderTaken :=
  let asks := asksAgent n o
  let last := if asks then m else n
  let s := if asks then beginOrder o { n := m } else takeOrder o { n }
  let begins := s.out.any fun | .begin .. => true | _ => false
  { task := o.task, fromItsDc, sameDc := !asks || sameDc, atOrder := n.state, atBegin := last.state,
    asksAgent := asks, cached, usesParameters := true, shutdown := false, disconnected := false, begins,
    refuses := !begins && (s.out = [.send none (.result ⟨o, .refused⟩)] ||
      last.dc && s = matchResult ⟨o, .refused⟩ { n := last }) }

/-- What the DC makes of a result begins no operation, and leaves the orders alone that wait. -/
theorem matchResult_begins (d : Done) (n : Node) :
    ((matchResult d { n }).out.any fun | .begin .. => true | _ => false) = false := by
  unfold matchResult
  repeat' split
  all_goals first | rfl | (dsimp only; split <;> rfl)

theorem abort_asking (n : Node) (priority : Nat) (restart : Bool) :
    (n.abort priority restart).te.map (·.asking) = n.te.map (·.asking) := by
  unfold Node.abort
  repeat' split
  all_goals simp_all [Node.push]

theorem matchResult_asking (d : Done) (n : Node) :
    (matchResult d { n }).n.te.map (·.asking) = n.te.map (·.asking) := by
  unfold matchResult
  split
  · rfl
  · rename_i e he
    split
    · exact abort_asking ..
    · split
      · rfl
      · dsimp only
        have h (f : GraphAction → GraphAction) (i : Nat) :
            (n.onEngine (·.setAction i f)).te.map (·.asking) = n.te.map (·.asking) := by
          simp only [Node.onEngine, Option.map_map]; rfl
        split
        · exact (abort_asking ..).trans (h _ _)
        · exact h _ _

theorem beginOrder_asking (o : Order) (n : Node) :
    (beginOrder o { n }).n.te.map (·.asking) = n.te.map (·.asking) := by
  unfold beginOrder tellDc
  repeat' split
  · exact matchResult_asking ..
  all_goals rfl

/-- What becomes of an order when it is about to begin. -/
theorem begins_or_refuses (n : Node) (o : Order) :
    let s := beginOrder o { n }
    let begins := s.out.any fun | .begin .. => true | _ => false
    let refuses := !begins && (s.out = [.send none (.result ⟨o, .refused⟩)] ||
      n.dc && s = matchResult ⟨o, .refused⟩ { n })
    (refuses = true ↔ o.task ≠ .stop ∧ n.state ∉ [State.notDc, .policyEngine, .transitionEngine]) ∧
      begins = !refuses := by
  have hr : n.refuses o = true ↔
      o.task ≠ .stop ∧ n.state ∉ [State.notDc, .policyEngine, .transitionEngine] := by
    simp [Node.refuses, and_assoc]
  have hb := matchResult_begins ⟨o, .refused⟩ n
  rw [← hr]
  unfold beginOrder tellDc
  cases h : n.refuses o
  · simp
  · cases hd : n.dc
    · simp
    · simp only [ite_true, hb]; simp

theorem design_orderTaken (n m : Node) (e : Engine) (o : Order) (a b : Bool) (he : n.te = some e) :
    Design.designOrderTaken (seenOrder n m e.cached o a b) := by
  have hasks : asksAgent n o = true ↔ o.task ≠ .stop ∧ (o.task = .start ∨ e.cached = false) := by
    unfold asksAgent
    by_cases hc : (o.task = .start || (o.task = .other && !e.cached)) = true
    · simp only [takeOrder, he, hc, ite_true, map_n, Node.onEngine, Option.map_some,
        List.length_append, List.length_singleton, decide_true, true_iff]
      cases ht : o.task <;> simp_all
    · have hl := beginOrder_asking o n
      simp only [takeOrder, he, hc]
      rw [he] at hl
      constructor
      · intro h
        cases hq : (beginOrder o { n }).n.te with
        | none => simp [hq] at h
        | some e' => simp [hq] at h hl; rw [hl] at h; omega
      · cases ht : o.task <;> simp_all
  have hn := begins_or_refuses n o
  have hm := begins_or_refuses m o
  have ht : asksAgent n o = false → takeOrder o { n } = beginOrder o { n } := by
    intro h
    have : (o.task = .start || (o.task = .other && !e.cached)) = false := by
      rw [← Bool.not_eq_true, hasks] at h
      cases ht : o.task <;> simp_all
    simp [takeOrder, he, this]
  unfold Design.designOrderTaken seenOrder
  dsimp only at hn hm ⊢
  cases hk : asksAgent n o
  · rw [hk] at hasks
    simp only [ht hk, Bool.false_eq_true, ite_false]
    refine ⟨by simp, by simpa using hasks, by simp, fun _ => ⟨?_, hn.2⟩⟩
    rw [hn.1]; simp
  · rw [hk] at hasks
    simp only [ite_true]
    refine ⟨by simp, by simpa using hasks, by simp, fun _ => ⟨?_, hm.2⟩⟩
    rw [hm.1]; simp

/-! ## Results, on the node -/

/-- Whether an effect is a write to the record in the CIB, of what began or of what ended. -/
def writesRecord : Effect → Bool
  | .begin _ | .wrote _ => true
  | _ => false

/-- What a step `s` of the node `n` shows of an operation. What the DC refuses of its own orders it is told
at once (`told`). The operations are such as the record keeps, on a resource that is known. -/
def seenReported (n : Node) (begun refused told : Bool) (s : Step) (d : Done) : Design.Reported :=
  { begun, refused, recorded := true, known := true, pendingToo := true, postponed := false,
    state := n.state, writes := s.out.any writesRecord,
    tellsDc := told || s.out.any fun | .send _ (.result _) => true | _ => false,
    keeps := (s.n.te.bind (·.held)) = some d && (n.te.bind (·.held)) ≠ some d }

/-- An operation that begins. -/
theorem reported_begun (n : Node) (o : Order) (d : Done) (h : n.refuses o = false) :
    Design.designReported (seenReported n true false false (beginOrder o { n }) d) := by
  simp [Design.designReported, seenReported, beginOrder, h, writesRecord]

/-- An operation that is refused by a node that is not the DC. -/
theorem reported_refused (n : Node) (o : Order) (d : Done) (h : n.refuses o = true)
    (hd : n.dc = false) :
    Design.designReported (seenReported n false true false (beginOrder o { n }) d) := by
  simp [Design.designReported, seenReported, beginOrder, tellDc, h, hd, writesRecord]

/-- An operation that has ended, of which the node did not know yet. -/
theorem reported_ended (n : Node) (e : Engine) (d : Done) (he : n.te = some e)
    (h : e.held ≠ some d) :
    Design.designReported (seenReported n false false false (reportEnd d { n }) d) := by
  simp [Design.designReported, seenReported, reportEnd, writesRecord, Node.onEngine, Node.wake,
    he, h]

/-- Which controller learns how an operation ended: the one that runs on the node. The model does not keep which
one gave the operation, so this holds for either value of `gaveIt`. What the model does with `hearsEnd` is in
`ends_told`. -/
theorem design_endTold (s : Cluster) (n : NodeId) (gaveIt : Bool) :
    Design.designEndTold { gaveIt, connected := s.running n, told := s.hearsEnd n } := rfl

/-- What the model does as an operation ends: the controller takes the result where it learns of it, and
otherwise nothing but the node's executor changes. -/
theorem ends_told (s : Cluster) (n : NodeId) (x : Exec) (d : Done) (began : List Order)
    (h : (s.member n).exec.pop = (x, some d, began)) :
    gen s (.operationEnds n) =
      let s' := s.modify n ({ · with exec := x })
      if s.hearsEnd n then (s'.steps n (.operationEnds n d) fun r => operationEnds r d).map fun (e, t) =>
        ({ e with began := began ++ e.began }, t)
      else [({ action := .operationEnds n d, began }, s')] := by
  simp only [gen, h]
  cases s.hearsEnd n <;> rfl

/-! ## Results, on the DC -/

/-- What the DC `n` with the engine `e` shows of the result `d`, which names the action `a` if there is one. A
result that says only that the action began has no counterpart: the model's DC does not look at it. -/
def seenResult (n : Node) (e : Engine) (d : Done) : Design.ResultMatched :=
  let a := e.actions[d.order.name.action]?
  let m := (matchResult d { n }).n
  { name := d.order.name, pending := false, own := e.uuid, graph := e.graph,
    running := n.graph = .running, there := a.isSome,
    confirmed := a.any (·.confirmed), givenUp := a.any (·.givenUp),
    sameOperation := a.any fun a => a.order = d.order,
    bad := a.any fun a => d.outcome ≠ expected a.order.task,
    confirms := a.any (!·.confirmed) &&
      ((m.te.bind (·.actions[d.order.name.action]?)).any (·.confirmed)),
    aborts := abortedNow n m }

/-- An abort shows where the controller goes on with a transition or could begin one. -/
theorem abort_shows (n : Node) (e : Engine) (he : n.te = some e) (hg : n.graph ≠ .gone)
    (hs : n.state.leavesGraph = false) : abortedNow n n.abort = true := by
  unfold abortedNow Node.abort
  cases h : n.graph <;> simp_all [Node.push, topPriority]

theorem design_resultMatched (n : Node) (e : Engine) (d : Done) (he : n.te = some e)
    (h0 : e.aborted = 0) (hg : n.graph ≠ .gone) (hs : n.state.leavesGraph = false)
    (hf : ∀ a ∈ e.actions, a.confirmed = false → a.failed = a.givenUp) :
    Design.designResultMatched (seenResult n e d) := by
  have hb := abort_shows n e he hg hs
  have hk : n.abort.te.map (·.actions) = some e.actions := by
    unfold Node.abort; cases h : n.graph <;> simp_all [Node.push]
  have hk' : (n.abort.te.bind (·.actions[d.order.name.action]?)) =
      e.actions[d.order.name.action]? := by
    cases hq : n.abort.te <;> simp_all
  unfold Design.designResultMatched Design.ResultMatched.Named seenResult matchResult
  by_cases hn : n.graph = .running ∧ d.order.name.controller = e.uuid ∧
      d.order.name.graph = e.graph
  · obtain ⟨h, hc, hr⟩ := hn
    simp only [he, Engine.named, h, hc, hr, decide_true, Bool.and_self, ite_true]
    cases ha : e.actions[d.order.name.action]? with
    | none => simp [ha, hb, hk']
    | some a =>
      cases hc : a.confirmed
      · have hf := hf a (List.mem_of_getElem? ha) hc
        cases hu : a.givenUp <;> by_cases ho : d.outcome = expected a.order.task <;>
          simp [ha, hc, hf, hu, ho, h, he, h0, hs, Node.abort, Node.onEngine, Engine.setAction,
            abortedNow]
      · simp [ha, hc, h0, abortedNow, he]
  · have hm : (if n.graph = .running then e.named d.order.name else none) = none := by
      unfold Engine.named
      by_cases h : n.graph = .running <;> simp_all
    have hn' : ¬ (d.order.name.controller = e.uuid ∧ d.order.name.graph = e.graph ∧
        n.graph = .running ∧ e.actions[d.order.name.action]?.isSome = true) :=
      fun h => hn ⟨h.2.2.1, h.1, h.2.1⟩
    simp only [he, hm, map_n, hk', hb, decide_eq_true_eq]
    simp only [hn', not_false_eq_true, true_or, and_true, false_and, and_false, iff_false]
    cases e.actions[d.order.name.action]? <;> simp

/-! ## Names -/

/-- Two transitions, each by the name of the controller of a node and the number that its scheduler gives the
next one: that of node `n` in the state `s`, and that of the same node in a later state `t`. The
controller is taken for the same if its name is, so the first part of `designNumbered` says nothing here:
that a controller keeps its name is shown apart where it is. -/
def seenNumbered (s t : Cluster) (n : NodeId) (sameScheduler : Bool) : Design.Numbered :=
  let name (x : Cluster) : Nat × Nat := (((x.member n).ctl.te.map (·.uuid)).getD 0, (x.member n).nextGraph)
  { first := name s, second := name t, sameController := (name s).1 = (name t).1, sameScheduler,
    connected := (s.member n).ctl.dc }

/-- The actions of a transition have the name of the controller and the number that the scheduler gave. -/
theorem unpack_named (e : Engine) (graph : Nat) (ps : List Planned) (a : GraphAction)
    (h : a ∈ e.unpack graph ps) :
    a.order.name.controller = e.uuid ∧ a.order.name.graph = graph ∧ a.order.term = e.term := by
  simp only [Engine.unpack, List.mem_map] at h
  obtain ⟨_, _, rfl⟩ := h
  exact ⟨rfl, rfl, rfl⟩

/-- What a fencer tells a controller does not start a scheduler again. -/
theorem restart_not_told (s : Cluster) (p n : NodeId) : s.toldNext p ≠ some (.restartScheduler n) := by
  intro h
  unfold Cluster.toldNext at h
  obtain ⟨⟨f, i⟩, _, hf⟩ := List.exists_of_findSome?_eq_some h
  dsimp only at hf
  repeat' split at hf
  all_goals simp at hf

/-- The scheduler of a node is never started again between the steps of a fencing. -/
theorem restart_not_urgent (s : Cluster) (n : NodeId) : Kind.restartScheduler n ∉ s.urgent := by
  have getD_mem (l : List (Fencing × Nat)) (g : Fencing × Nat → Option (List Kind))
      (hg : ∀ x ∈ l, ∀ ks, g x = some ks → Kind.restartScheduler n ∉ ks) :
      Kind.restartScheduler n ∉ (l.findSome? g).getD [] := by
    cases hx : l.findSome? g with
    | none => simp
    | some ks =>
      obtain ⟨x, hm, hf⟩ := List.exists_of_findSome?_eq_some hx
      exact hg x hm ks hf
  refine getD_mem _ _ fun ⟨f, i⟩ _ ks hf => ?_
  dsimp only at hf
  have told (p : NodeId) :
      Kind.restartScheduler n ∉ if (s.member p).outbox.isEmpty then (s.toldNext p).toList else [.order p] := by
    split
    · simpa using restart_not_told s p n
    · simp
  split at hf
  · cases hf; simp
  split at hf
  · cases hf
  obtain ⟨p, _, rfl⟩ := Option.map_eq_some_iff.1 hf
  exact told p

theorem restart_not_work (m : Member) (a n : NodeId) : Kind.restartScheduler n ∉ m.work a := by
  have when (b : Bool) (k : Kind) (hk : Kind.restartScheduler n ≠ k) :
      Kind.restartScheduler n ∉ if b then [k] else [] := by cases b <;> simp [hk]
  have mapped (l : List Nat) (f : Nat → Kind) (hf : ∀ i, Kind.restartScheduler n ≠ f i) :
      Kind.restartScheduler n ∉ l.map f := by
    simp only [List.mem_map, not_exists, not_and]; exact fun i _ h => hf i h.symm
  unfold Member.work
  simp only [List.mem_append, not_or]
  refine ⟨when _ _ (by split <;> simp), ?_⟩
  split
  · simp
  split <;> simp only [List.mem_append, not_or]
  · exact ⟨when _ _ (by simp), when _ _ (by simp)⟩
  · refine ⟨⟨⟨⟨⟨⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩ <;>
      first | exact when _ _ (by simp) | exact mapped _ _ (by simp)

theorem restart_unnoticed (s : Cluster) (n : NodeId) (h : Kind.restartScheduler n ∈ kinds s) :
    (s.member n).ctl.dc = false := by
  unfold kinds at h
  dsimp only at h
  split at h
  · exact absurd h (restart_not_urgent s n)
  simp only [List.mem_append] at h
  repeat' rcases h with h | h
  all_goals first
    | (obtain ⟨a, _, h⟩ := List.mem_flatMap.1 h
       exact absurd h (restart_not_work _ a n))
    | (simp only [Cluster.fenceWork] at h; grind [restart_not_told])
    | grind
    | (exfalso
       try simp only [Cluster.fenceWork, List.mem_flatMap] at h
       grind)

theorem foldl_max_ge (l : List Nat) (k : Nat) : k ≤ l.foldl max k ∧ ∀ x ∈ l, x ≤ l.foldl max k := by
  induction l generalizing k with
  | nil => simp
  | cons a l ih =>
    have h := ih (max k a)
    refine ⟨Nat.le_trans (Nat.le_max_left ..) h.1, fun x hx => ?_⟩
    rcases List.mem_cons.1 hx with rfl | hx
    · exact Nat.le_trans (Nat.le_max_right ..) h.1
    · exact h.2 x hx

/-! That a change leaves the numbers of the schedulers alone. -/

theorem map_modify {α : Type} (k : Member → α) (s : Cluster) (n : NodeId) (f : Member → Member)
    (h : ∀ m, k (f m) = k m) : (s.modify n f).members.map k = s.members.map k := by
  apply List.ext_getElem?
  intro i
  simp only [Cluster.modify, List.getElem?_map, List.getElem?_modify]
  split <;> cases s.members[i]? <;> simp [h]

theorem map_modifyAll {α : Type} (k : Member → α) (ns : List NodeId) (s : Cluster)
    (f : Member → Member) (h : ∀ m, k (f m) = k m) :
    (s.modifyAll ns f).members.map k = s.members.map k := by
  unfold Cluster.modifyAll
  induction ns generalizing s with
  | nil => rfl
  | cons n ns ih => rw [List.foldl_cons, ih, map_modify _ _ _ _ h]

theorem map_addNodes {α : Type} (k : Member → α) (s : Cluster) (n : NodeId) (ps : List NodeId)
    (h : ∀ m v l, k { m with version := v, nodes := l } = k m) :
    (s.addNodes n ps).members.map k = s.members.map k := by
  unfold Cluster.addNodes
  dsimp only
  repeat' split
  all_goals first | rfl | exact map_modifyAll k _ _ _ fun m => h m _ _

def numbers (s : Cluster) : List Nat := s.members.map (·.graphs)

theorem numbers_modify (s : Cluster) (n : NodeId) (f : Member → Member)
    (h : ∀ m, (f m).graphs = m.graphs) : numbers (s.modify n f) = numbers s := map_modify _ s n f h

theorem numbers_modifyAll (ns : List NodeId) (s : Cluster) (f : Member → Member)
    (h : ∀ m, (f m).graphs = m.graphs) : numbers (s.modifyAll ns f) = numbers s :=
  map_modifyAll _ ns s f h

theorem map_watched {α : Type} (k : Member → α) (s : Cluster) (ns : List NodeId) (f : Watch → Watch)
    (h : ∀ m w, k { m with watch := w } = k m) : (s.watched ns f).members.map k = s.members.map k := by
  unfold Cluster.watched
  split
  · rfl
  · exact map_modifyAll k _ _ _ fun m => h m _

/-- What is kept for the properties of fencing changes nothing else. -/
theorem map_needsFencing {α : Type} (k : Member → α) (s : Cluster) (ns : List NodeId) (p : NodeId)
    (h : ∀ m w, k { m with watch := w } = k m) :
    (s.needsFencing ns p).members.map k = s.members.map k := by
  unfold Cluster.needsFencing
  rw [map_watched k _ _ _ h, map_watched k _ _ _ h]

theorem length_needsFencing (s : Cluster) (ns : List NodeId) (p : NodeId) :
    (s.needsFencing ns p).members.length = s.members.length := by
  simpa using congrArg List.length (map_needsFencing (fun _ => ()) s ns p fun _ _ => rfl)

theorem numbers_order (s : Cluster) (n : NodeId) : numbers (s.order n) = numbers s := by
  unfold Cluster.order Cluster.enqueue
  repeat' split
  all_goals simp only [numbers_modifyAll, numbers_modify, implies_true]
  split <;> simp only [numbers_modifyAll, numbers_modify, implies_true]

theorem numbers_addNodes (s : Cluster) (n : NodeId) (ps : List NodeId) :
    numbers (s.addNodes n ps) = numbers s := map_addNodes _ s n ps fun _ _ _ => rfl

theorem numbers_apply (s : Cluster) (n : NodeId) (st : Step) : numbers (s.apply n st) = numbers s := by
  unfold Cluster.apply
  dsimp only
  repeat' split
  all_goals simp only [numbers_order, numbers_addNodes, numbers_modifyAll, numbers_modify, implies_true]

theorem foldl_keeps {α β : Type} (P : α → Prop) (f : α → β → α) (h : ∀ a b, P a → P (f a b))
    (l : List β) (a : α) (ha : P a) : P (l.foldl f a) := by
  induction l generalizing a with
  | nil => exact ha
  | cons b l ih => exact ih _ (h a b ha)

theorem numbers_setRecord (s : Cluster) (ns : List NodeId) (p : NodeId) (f : Record → Record) :
    numbers (s.setRecord ns p f) = numbers s := numbers_modifyAll _ _ _ fun _ => rfl

theorem numbers_perform (s : Cluster) (n : NodeId) (out : List Effect) :
    numbers (s.perform n out).1 = numbers s := by
  unfold Cluster.perform
  refine foldl_keeps (fun a : Cluster × List Order × List Seen =>
    numbers a.1 = numbers s) _ ?_ out _ rfl
  rintro ⟨t, b, c⟩ e h
  dsimp only at h ⊢
  repeat' split
  all_goals simp only [numbers_setRecord, numbers_modify, implies_true, h]
  · rw [show numbers _ = _ from map_needsFencing _ _ _ _ fun _ _ => rfl]; exact h
  · exact h

theorem numbers_applyAll (s : Cluster) (n : NodeId) (st : Step) :
    numbers (s.applyAll n st).1 = numbers s := by
  unfold Cluster.applyAll
  dsimp only
  refine foldl_keeps (fun a : Cluster × List Order × List Effect => numbers a.1 = numbers s) _ ?_ _ _ ?_
  · rintro a d h
    refine foldl_keeps (fun a : Cluster × List Order × List Effect => numbers a.1 = numbers s) _ ?_ _ _ h
    rintro ⟨t, b, o⟩ p h
    simp only [numbers_perform, numbers_apply]; exact h
  · simp only [numbers_perform, numbers_apply]

theorem numbers_steps (s : Cluster) (n : NodeId) (a : Move) (f : Reading → Node → Step)
    (x : Event × Cluster) (h : x ∈ s.steps n a f) : numbers x.2 = numbers s := by
  unfold Cluster.steps at h
  dsimp only at h
  repeat' split at h
  all_goals simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  all_goals rcases h with rfl | rfl
  all_goals simp only [id, numbers_applyAll, numbers_apply]

theorem nextGraph_eq (s : Cluster) (n : NodeId) :
    (s.member n).nextGraph = (numbers s).getD n 0 + 1 := by
  unfold Member.nextGraph Cluster.member numbers
  simp only [List.getD_eq_getElem?_getD, List.getElem?_map]
  cases s.members[n]? <;> rfl

/-- As the scheduler of the DC `n` answers with a transition, the next one gets a higher number. -/
theorem graphStarts_numbered (s : Cluster) (n : NodeId) (hr : s.resource = true)
    (hn : n < s.members.length) (x : Event × Cluster) (h : x ∈ gen s (.graphStarts n)) :
    (x.2.member n).nextGraph = (s.member n).nextGraph + 1 := by
  simp only [gen, hr, ite_true, List.mem_flatMap] at h
  obtain ⟨⟨ps, moved⟩, _, h⟩ := h
  have h := numbers_steps _ _ _ _ _ h
  have hm (b : Budget) (g : Nat) : numbers { s.modify n ({ · with graphs := g }) with budget := b } =
      (numbers s).set n g := by
    apply List.ext_getElem?
    intro i
    simp only [numbers, Cluster.modify, List.getElem?_map, List.getElem?_modify, List.getElem?_set,
      List.length_map]
    by_cases hi : n = i
    · subst hi; simp [hn]
    · cases s.members[i]? <;> simp [hi]
  have h : numbers x.2 = (numbers s).set n (s.member n).nextGraph := by
    rw [h]
    split
    · exact hm _ _
    · exact hm s.budget _
  rw [nextGraph_eq, h]
  have : n < (numbers s).length := by simpa [numbers] using hn
  simp [List.getD_eq_getElem?_getD, this]

/-- The numbers go up as the scheduler of the DC answers. The scheduler of a node is started again only if
the node is not the DC, and then counts from 1, while the controller goes on as it was, with its name. That
the DC keeps its name as it begins a transition is not shown. -/
theorem design_numbered (s : Cluster) (n : NodeId) (hr : s.resource = true)
    (hn : n < s.members.length) :
    (∀ x ∈ gen s (.graphStarts n), Design.designNumbered (seenNumbered s x.2 n true)) ∧
      (Kind.restartScheduler n ∈ kinds s → ∀ x ∈ gen s (.restartScheduler n),
        (x.2.member n).nextGraph = 1 ∧ (x.2.member n).ctl = (s.member n).ctl ∧
          Design.designNumbered (seenNumbered s x.2 n false)) := by
  refine ⟨fun x hx => ?_, fun hk x hx => ?_⟩
  · have := graphStarts_numbered s n hr hn x hx
    simp [Design.designNumbered, seenNumbered, this]
  · have hd := restart_unnoticed s n hk
    simp only [gen, List.mem_singleton] at hx
    subst hx
    refine ⟨?_, ?_, by simp [Design.designNumbered, seenNumbered, hd]⟩
    all_goals simp [Cluster.member, Cluster.modify, Member.nextGraph, hn]

/-- A controller that is started has a name that nothing in the cluster has, and its scheduler counts
from 1. -/
theorem spawn_numbered (s : Cluster) (n : NodeId) (hr : s.resource = true) (hn : n < s.members.length)
    (x : Event × Cluster) (h : x ∈ gen s (.spawn n)) :
    ((x.2.member n).ctl.te.map (·.uuid)) = some (freshName s.controllers) ∧
      (x.2.member n).nextGraph = 1 := by
  let k (m : Member) : Option Nat × Nat := (m.ctl.te.map (·.uuid), m.nextGraph)
  have hrank (t : Cluster) : t.normRanks.members.map k = t.members.map k := by
    simp only [Cluster.normRanks, List.map_map]
    refine List.map_congr_left fun m _ => ?_
    simp only [Function.comp]; split <;> rfl
  have hq (t : Cluster) (ns : List NodeId) (d : Delivery) :
      (t.enqueue ns d).members.map k = t.members.map k := map_modifyAll k _ _ _ fun _ => rfl
  suffices h : (x.2.members.map k)[n]? = some (some (freshName s.controllers), 1) by
    rw [List.getElem?_map] at h
    simp only [Cluster.member, List.getD_eq_getElem?_getD]
    cases hx : x.2.members[n]? with
    | none => simp [hx] at h
    | some m => simpa [hx, k] using h
  simp only [gen, List.mem_singleton] at h
  subst h
  dsimp only
  rw [hrank]
  have h1 (c : Prop) [Decidable c] (t : Cluster) (ns : List NodeId) (d : Delivery) :
      (if c then t.enqueue ns d else t).members.map k = t.members.map k := by split <;> simp [hq]
  have h2 (c : Prop) [Decidable c] (t : Cluster) (ns : List NodeId) (d : Delivery) :
      (if c then t else t.enqueue ns d).members.map k = t.members.map k := by split <;> simp [hq]
  have h3 (f : Member → Member) : (s.modify n f).resource = true := hr
  have h4 (t : Cluster) (ps : List NodeId) : (t.addNodes n ps).members.map k = t.members.map k :=
    map_addNodes k t n ps fun _ _ _ => rfl
  simp only [h1, h2, h3, h4, ite_true]
  simp [Cluster.modify, hn, k, Member.nextGraph]

/-- The name of a controller that is started is one that nothing in the cluster has. -/
theorem freshName_fresh (names : List Nat) : freshName names ∉ names := by
  intro h
  have := (foldl_max_ge names 0).2 _ h
  unfold freshName at this
  omega

/-! ## Time that is up, nodes that are lost -/

/-- What the DC `n` shows as the time for the action number `i` is up. -/
def seenTimeUp (n : Node) (i : Nat) (o : Order) : Design.TimeUp :=
  let s := giveUp i { n }
  let a := s.n.te.bind (·.actions[i]?)
  { running := n.graph = .running, recorded := true, confirms := a.any (·.confirmed),
    fails := a.any (·.failed), aborts := abortedNow n s.n, writes := s.out = [.gaveUp o] }

/-- For an action that the DC still waits for, in a state in which it goes on with a transition, and as
the first abort of it. In other states the abort is dropped (`design_aborted`). -/
theorem design_timeUp (n : Node) (e : Engine) (i : Nat) (a : GraphAction) (he : n.te = some e)
    (h0 : e.aborted = 0) (hs : n.state.leavesGraph = false) (ha : e.actions[i]? = some a)
    (hc : a.confirmed = false) (hf : a.failed = false) :
    Design.designTimeUp (seenTimeUp n i a.order) := by
  unfold Design.designTimeUp seenTimeUp giveUp
  cases h : n.graph <;>
    simp [he, ha, hc, hf, h, h0, hs, Node.abort, Node.onEngine, Engine.setAction, abortedNow,
      topPriority]

/-- What the DC shows of the action `a`, not given up before, as node `p` is lost. -/
def seenLost (p : NodeId) (a : GraphAction) : Design.NodeLost :=
  { onNode := a.order.node = p, pseudo := false, fencing := a.fence, ended := a.confirmed,
    fails := a.lostWith p }

theorem design_nodeLost (p : NodeId) (a : GraphAction) (h : a.givenUp = false) :
    Design.designNodeLost (seenLost p a) := by
  simp [Design.designNodeLost, seenLost, GraphAction.lostWith, h]
  grind

/-- As the DC hears that node `p` left the process group and did not expect it, or finds that it left
the membership, it gives up those actions. -/
theorem loseActions_te (n : Node) (e : Engine) (p : NodeId) (he : n.te = some e)
    (hr : n.graph = .running) :
    (n.loseActions p).te.map (·.actions) = some (e.lose p).actions := by
  unfold Node.loseActions
  simp only [he, hr, decide_true, Bool.true_and]
  split
  · unfold Node.abort
    dsimp only
    split
    · rfl
    · simp
  · rename_i h
    have hl : ∀ a ∈ e.actions, a.lostWith p = false := by simpa using h
    have : (e.lose p).actions = e.actions.map id :=
      List.map_congr_left fun a ha => by simp [hl a ha]
    rw [he, this, List.map_id]; rfl

/-! ## The role of the DC -/

/-- What a controller shows as it becomes the DC, or stops being it: the orders that it sends then are none
to call another back, as there is no such message in the model. -/
def seenRoleChange (n : Node) (becomes : Bool) : Design.RoleChange :=
  let s := if becomes then doTakeOver { n } else doReleased { n }
  { becomes, after := s.n.graph, underway := (n.te.map (·.underway)).getD 0,
    calledBack := s.out.length }

/-- A controller becomes the DC with no transition, as it dropped any when it last stopped being it. -/
theorem design_roleChange (n : Node) (becomes : Bool) (h : becomes = true → n.graph = .gone) :
    Design.designRoleChange (seenRoleChange n becomes) := by
  cases becomes
  · simp [Design.designRoleChange, seenRoleChange, doReleased, Node.raise, Node.push]
  · simp [Design.designRoleChange, seenRoleChange, doTakeOver, h rfl]

/-- A new DC has no actions, and nothing of the engine of another. -/
theorem role_blank (n : Node) (e : Engine) (he : n.te = some e) (hg : n.graph = .gone) :
    (doTakeOver { n }).n.te.map (·.actions) = some [] ∧
      (doReleased { n }).n.te.map (·.actions) = some [] := by
  constructor
  · simp [doTakeOver, he, hg, Engine.blank]
  · simp [doReleased, he, Engine.blank, Node.raise, Node.push]

/-! ## The record of a node that joined -/

/-- The result that a record says is the last, if that operation has ended. -/
def lastEnded (r : Record) : Option Done :=
  match r.last with
  | some (o, some x) => some ⟨o, x⟩
  | _ => none

/-- What the confirmation in the effects of a step says that the node knows. -/
def confirmed (out : List Effect) : Option Done :=
  (out.findSome? fun | .send _ (.confirm _ held) => some held | _ => none).join

/-- What becomes of the record of node `src`, whose controller is `m` as it confirms, when the DC `d` of the
cluster `s` takes the confirmation. There is one resource, and `shutdown-lock` is not in the model. -/
def seenHistory (s : Cluster) (d src : NodeId) (m : Node) : Design.HistoryTaken Unit Done :=
  let n := (s.member d).ctl
  let reported := confirmed (doAnswerVerdict d n.joinId true { n := m }).out
  let st := doTakeConfirmation src n.joinId reported { n }
  let after := recordOf ((s.perform d st.out).1.member d).records src
  { held := fun _ => m.te.bind (·.held), reported := fun _ => reported,
    now := fun _ => n.te.bind (·.held), own := src = d, after := fun _ => lastEnded after,
    lockBefore := fun _ => false, lockAfter := fun _ => false,
    pendingAfter := fun _ => after.last.any (·.2.isNone) }

theorem member_modify (s : Cluster) (n p : NodeId) (f : Member → Member)
    (h : p < s.members.length) :
    (s.modify n f).member p = if n = p then f (s.member p) else s.member p := by
  simp only [Cluster.member, Cluster.modify, List.getD_eq_getElem?_getD, List.getElem?_modify,
    List.getElem?_eq_getElem h]
  split <;> simp

/-- A change to all nodes of a list that changes nothing the second time reaches each of them. -/
theorem member_modifyAll (ns : List NodeId) (s : Cluster) (p : NodeId) (f : Member → Member)
    (hf : ∀ m, f (f m) = f m) (h : p < s.members.length) :
    (s.modifyAll ns f).member p = if p ∈ ns then f (s.member p) else s.member p := by
  unfold Cluster.modifyAll
  induction ns generalizing s with
  | nil => simp
  | cons n ns ih =>
    rw [List.foldl_cons, ih _ (by simpa [Cluster.modify] using h), member_modify _ _ _ _ h]
    by_cases hn : n = p
    · subst hn; by_cases hp : n ∈ ns <;> simp [hp, hf]
    · simp [hn, Ne.symm hn]

/-- A change of a record that changes nothing the second time is in the CIB of each of the nodes. -/
theorem record_setRecord (s : Cluster) (ns : List NodeId) (p q : NodeId) (f : Record → Record)
    (hf : ∀ r, f (f r) = f r) (hp : p < s.members.length) (hq : q < s.members.length) (h : p ∈ ns) :
    recordOf ((s.setRecord ns q f).member p).records q = f (recordOf (s.member p).records q) := by
  unfold Cluster.setRecord
  rw [member_modifyAll _ _ _ _ _ hp]
  · simp [h, recordOf, List.getD_eq_getElem?_getD, List.getElem?_range hq]
  · intro m
    simp only [Member.mk.injEq, true_and, and_true]
    refine List.map_congr_left fun r hr => ?_
    have hr := List.mem_range.mp hr
    by_cases h : r = q <;>
      simp [h, recordOf, List.getD_eq_getElem?_getD, List.getElem?_range hr, List.getElem?_range hq, hf]

/-- The last operation in the record of node `src` in the CIB of each node, after the controller of `n` did
`e`: `seenSpread` says whether the CIB of a node has `last` there. -/
def seenSpread (s : Cluster) (n src : NodeId) (e : Effect) (last : Option (Order × Option Outcome)) :
    Design.RecordSpread NodeId where
  part := s.partOf n
  has p := (recordOf ((s.perform n [e]).1.member p).records src).last = last

/-- What a controller writes of an operation that began or ended on its node reaches the whole part. -/
theorem spread_own (s : Cluster) (n : NodeId) (o : Order) (d : Done) (hn : n < s.members.length)
    (hp : ∀ p ∈ s.partOf n, p < s.members.length) :
    Design.designRecordSpread (seenSpread s n n (.begin o) (some (o, none))) ∧
      Design.designRecordSpread (seenSpread s n n (.wrote d) (some (d.order, some d.outcome))) := by
  constructor <;> intro p (h : p ∈ s.partOf n)
  · simp only [seenSpread, Cluster.perform, List.foldl_cons, List.foldl_nil]
    rw [record_setRecord _ _ _ _ _ (by intro _; rfl) (by simpa [Cluster.modify] using hp p h)
      (by simpa [Cluster.modify] using hn) h]
  · simp only [seenSpread, Cluster.perform, List.foldl_cons, List.foldl_nil]
    rw [record_setRecord _ _ _ _ _ (by intro _; rfl) (hp p h) hn h]

/-- What the DC writes of a node, its history as it joins or that a result did not come, reaches the whole
part. -/
theorem spread_dc (s : Cluster) (n src : NodeId) (o : Order) (held : Option Done)
    (hs : src < s.members.length) (ho : o.node = src) (hp : ∀ p ∈ s.partOf n, p < s.members.length) :
    Design.designRecordSpread (seenSpread s n src (.gaveUp o) (some (o, some .lost))) ∧
      Design.designRecordSpread (seenSpread s n src (.replaced src held)
        (held.map fun d => (d.order, some d.outcome))) := by
  subst ho
  constructor <;> intro p (h : p ∈ s.partOf n)
  · simp only [seenSpread, Cluster.perform, List.foldl_cons, List.foldl_nil]
    split <;> rw [record_setRecord _ _ _ _ _ (by intro _; rfl)
      (by simpa [Cluster.modify, length_needsFencing] using hp p h)
      (by simpa [Cluster.modify, length_needsFencing] using hs) h]
  · simp only [seenSpread, Cluster.perform, List.foldl_cons, List.foldl_nil]
    rw [record_setRecord _ _ _ _ _ (by intro _; rfl) (by simpa [Cluster.modify] using hp p h)
      (by simpa [Cluster.modify] using hs) h]

/-- What the DC `d`, which is in a part of the cluster, makes of the confirmation of the node `src`. -/
theorem design_history (s : Cluster) (d src : NodeId) (m : Node) (e : Engine)
    (hd : d < s.members.length) (hp : src < s.members.length) (hi : d ∈ s.partOf d)
    (hs : (s.member d).ctl.self = d)
    (he : (s.member d).ctl.te = some e) (hf : (s.member d).ctl.phase src = .finalized)
    (ht : (m.updateDc d).2 = true) (hm : m.dc = true ∨ d ≠ m.self) :
    Design.designHistory (seenHistory s d src m) := by
  have hr : confirmed (doAnswerVerdict d (s.member d).ctl.joinId true { n := m }).out =
      m.te.bind (·.held) := by
    have h1 : (!m.dc && d == m.self) = false := by rcases hm with h | h <;> simp [h]
    have h2 : (m.updateDc d).1.te.bind (·.held) = m.te.bind (·.held) := by
      unfold Node.updateDc; split
      · rfl
      · simp
    unfold doAnswerVerdict
    simp only [h1, ht, h2, Bool.not_true, Bool.false_eq_true, ite_false, ite_true]
    split <;> simp [confirmed]
  have ho : ∀ held, (doTakeConfirmation src (s.member d).ctl.joinId held
      { n := (s.member d).ctl }).out =
        [.record src, .replaced src (if src = d then e.held else held)] := by
    intro held
    simp [doTakeConfirmation, hf, Node.setPhase, Node.setPeer, he, hs]
  unfold Design.designHistory seenHistory
  simp only [hr, ho]
  simp only [Cluster.perform, List.foldl_cons, List.foldl_nil]
  rw [record_setRecord _ _ _ _ _ (by intro _; rfl) (by simpa [Cluster.modify] using hd)
    (by simpa [Cluster.modify] using hp) hi]
  by_cases h : src = d <;> simp only [h, he, decide_true, decide_false] <;>
    cases hh : e.held <;> cases hm : m.te.bind (·.held) <;> simp [lastEnded, hh]

/-! ## What can happen

Node 0 is the DC of two nodes, in its first term, and goes on with its transition number 3: it ordered a
check on node 1, after which the resource is to be started there. -/

/-- An order of the controller named `controller`, which is in its first term. -/
def orderOf (controller graph action : Nat) (task : Task) (node : NodeId) : Order :=
  ⟨task, node, ⟨controller, graph, action⟩, ⟨controller, 1⟩⟩

def leading : Node :=
  { finalizing with
    state := .transitionEngine, graph := .running, haveCib := true,
    peers := finalizing.peers.map ({ · with join := .confirmed }),
    te := some { uuid := 1, takes := 1, graph := 3, cached := true, actions :=
      [{ order := orderOf 1 3 0 .other 1, ordered := true },
       { order := orderOf 1 3 1 .start 1, inputs := [0] }] } }

/-- Node 1, a member, which has another controller. -/
def serving : Node := { member with self := 1, dcName := some 0, te := some { uuid := 2 } }

/-- Whether a step orders the action number `i` of `leading`'s transition. -/
def orders (i : Nat) (s : Step) : Bool :=
  s.out.any fun | .ordered o => o.name.action = i | _ => false

/-- A DC that has called for an election goes on with its transition: it orders the start as the check
ends. -/
theorem can_order_in_election :
    let n := { leading with state := .election }
    orders 1 (drive {} 9 (sees {} ⟨orderOf 1 3 0 .other 1, .stopped⟩ n)) = true := by
  decide +kernel

/-- An abort leaves an action under way that was ordered, and the transition goes on until its result
comes. Then it is over, and the start was not ordered. -/
theorem can_wait_for_ordered :
    let n := leading.abort
    let s := drive {} 9 (sees {} ⟨orderOf 1 3 0 .other 1, .stopped⟩ n)
    (drive {} 9 { n }).n.graph = .running ∧ s.n.graph = .done ∧ orders 1 s = false := by
  decide +kernel

/-- The DC begins the transition of an answer that is outdated. -/
theorem can_begin_outdated :
    let n := { leading with state := .policyEngine, graph := .done }
    let m := begins false 4 [{ task := .stop, node := 1 }] n
    m.graph = .running ∧ m.queue.map (·.input) = [.calculate] := by decide +kernel

/-- A start that one DC ordered begins after the node has joined another, as the agent answers only
then: the node takes node 2 for the DC by now. -/
theorem can_begin_for_earlier_dc :
    let o := orderOf 1 3 1 .start 1
    let n := (takeOrder o { n := serving }).n
    let m := { n with dcName := some 2 }
    (metadataComes {} 0 m).out = [.begin o] := by decide +kernel

/-- A stop overtakes a start that was ordered before it. -/
theorem can_overtake :
    let s := takeOrder (orderOf 1 4 0 .stop 1) (takeOrder (orderOf 1 3 1 .start 1) { n := serving })
    s.out = [.begin (orderOf 1 4 0 .stop 1)] ∧
      s.n.te.map (·.asking) = some [orderOf 1 3 1 .start 1] := by decide +kernel

/-- A node refuses an order as it is about to begin, in a state in which it had not refused it as the
order came. -/
theorem can_refuse_later :
    let o := orderOf 1 3 1 .start 1
    let n := (takeOrder o { n := serving }).n
    serving.refuses o = false ∧
      (metadataComes {} 0 { n with state := .pending }).out = [.send none (.result ⟨o, .refused⟩)] := by
  decide +kernel

/-- The result of an operation that ends while the node is joining reaches the CIB of the DC. -/
theorem can_write_joining :
    let d : Done := ⟨orderOf 1 3 0 .other 1, .stopped⟩
    let joining := { serving with state := .pending }
    let ms : List Member := [{ ctl := leading }, { ctl := joining }]
    let s : Cluster := { members := ms, parts := [[0, 1]], rings := [1], budget := {} }
    (recordOf ((s.perform 1 (reportEnd d { n := joining }).out).1.member 0).records 1).last =
      some (d.order, some .stopped) := by
  decide +kernel

/-- A controller that knows of no operation, as one that was started again, learns how one ended that the
executor had, and writes that to the CIB of the DC. (`tests/lean/ControldClusterCheck.lean` replays such a
start.) -/
theorem can_tell_successor :
    let o := orderOf 1 3 0 .other 1
    let ms : List Member := [{ ctl := leading },
      { ctl := { member with self := 1, te := some { uuid := 5 } }, exec := { queue := [o] } }]
    let s : Cluster := { members := ms, parts := [[0, 1]], rings := [1], resource := true, budget := {} }
    (gen s (.operationEnds 1)).map (fun (_, t) => ((t.member 1).ctl.te.bind (·.held),
      (recordOf (t.member 0).records 1).last)) =
        [(some ⟨o, .stopped⟩, some (o, some .stopped))] := by
  decide +kernel

/-- The result of another operation, on another node, ends an action that has the same name. -/
theorem can_take_other_result :
    let d : Done := ⟨orderOf 1 3 0 .stop 0, .stopped⟩
    (matchResult d { n := leading }).out = [.counted d (orderOf 1 3 0 .other 1)] := by
  decide +kernel

/-- A result comes for an action that the DC had given up as the node was lost: it ends the action, and
is a failure though it is the one expected. -/
theorem can_take_after_loss :
    let n := leading.loseActions 1
    let s := matchResult ⟨orderOf 1 3 0 .other 1, .stopped⟩ { n }
    (s.n.te.bind (·.actions[0]?)).map (fun a => (a.givenUp, a.confirmed, a.failed)) =
      some (true, true, true) := by decide +kernel

/-- As the scheduler begins to number again, a transition gets the name of an earlier one of the same
controller. -/
theorem can_repeat_names :
    let e : Engine := { uuid := 1, takes := 2 }
    let earlier := { e with takes := 1 }
    (e.unpack (0 + 1) [{ task := .stop, node := 0 }]).map (·.order.name) =
      (earlier.unpack 1 [{ task := .start, node := 1 }]).map (·.order.name) := by
  decide +kernel

/-- An order whose time is up begins on the node all the same. -/
theorem can_begin_timed_out :
    let o := orderOf 1 3 0 .other 1
    (giveUp 0 { n := leading }).out = [.gaveUp o] ∧
      (beginOrder o { n := serving }).out = [.begin o] := by decide +kernel

/-- A DC that gives up its role leaves its order to the node, which begins it, and tells nobody. -/
theorem can_leave_orders :
    let s := doReleased { n := leading }
    s.out = [] ∧ s.n.graph = .gone ∧ (leading.te.map (·.underway)) = some 1 := by decide +kernel

end PcmkVerif.Proofs.Controld
