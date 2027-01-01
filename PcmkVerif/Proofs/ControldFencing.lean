-- SPDX-License-Identifier: GPL-2.0-or-later
import PcmkVerif.Proofs.ControldTransition

/-!
# The model of the controllers and the fencing of nodes

The design properties of fencing (`PcmkVerif.Model.Controld.Design`), shown of the functions of
`PcmkVerif.Model.Controld.Transition` and `PcmkVerif.Model.Controld.Node` that take the answer to a request for a
fencing, the news of one, and the loss of a node. As in `PcmkVerif.Proofs.ControldDesign`, a `seen*` definition says
what such a function shows in the words of a property, and the theorems are about the function, not about the whole
step of the state machine that it is part of.

Each controller knows every node (`FenceNews.known`): a node that it never saw is in its cache without a state. The
transient attributes, the answer that there is no device, and a lost connection to the fencer are not in the model.
-/

namespace PcmkVerif.Proofs.Controld

open PcmkVerif.Model
open PcmkVerif.Model.Controld
open PcmkVerif.Model.Controld.Design (State Action Phase)
open PcmkVerif.Model.Election (NodeId Reading)

/-- What a controller has for the fencing of nodes, or what one that was just started has. -/
def fencingOf (n : Node) : FenceState := (n.te.bind (·.fencing)).getD {}

/-! ## What the steps leave alone -/

theorem fencing_abort (n : Node) (k : Nat) (r : Bool) : fencingOf (n.abort k r) = fencingOf n := by
  unfold Node.abort; repeat' split
  all_goals simp_all [fencingOf, Node.push]

theorem fencing_setPhase (n : Node) (p : NodeId) (ph : Phase) :
    fencingOf (n.setPhase p ph) = fencingOf n := rfl

theorem fencing_on (n : Node) (e : Engine) (f : FenceState) (g : FenceState → FenceState)
    (he : n.te = some e) (hf : e.fencing = some f) : fencingOf (n.onFencing g) = g f := by
  simp [fencingOf, Node.onFencing, he, hf]

/-- The controller has `f` for the fencing of nodes. -/
def Has (n : Node) (f : FenceState) : Prop := ∃ e, n.te = some e ∧ e.fencing = some f

theorem Has.fencing {n : Node} {f : FenceState} (h : Has n f) : fencingOf n = f := by
  obtain ⟨e, he, hf⟩ := h; simp [fencingOf, he, hf]

theorem Has.on {n : Node} {f : FenceState} (h : Has n f) (g : FenceState → FenceState) :
    Has (n.onFencing g) (g f) := by
  obtain ⟨e, he, hf⟩ := h; exact ⟨{ e with fencing := e.fencing.map g }, by simp [Node.onFencing, he], by simp [hf]⟩

theorem Has.abort {n : Node} {f : FenceState} (h : Has n f) (k : Nat) (r : Bool) : Has (n.abort k r) f := by
  obtain ⟨e, he, hf⟩ := h
  unfold Node.abort
  repeat' split
  all_goals first
    | exact ⟨e, he, hf⟩
    | simp_all [Has]

theorem Has.peerDown {n : Node} {f : FenceState} (h : Has n f) (p : NodeId) :
    Has (n.peerDown p) { f with expected := f.expected.set p .down } :=
  Has.on (n := (n.setPeer p ({ · with known := true })).setPhase p .none) h _

/-- What is written of the node `p` as it is recorded that it was fenced. -/
def fencedWrite (n : Node) (p : NodeId) : StateWrite :=
  let w : StateWrite := { node := p, joined := some false, expected := some .down }
  if (n.peers[p]?.map Peer.known).getD false then w else { w with member := some false }

theorem Has.recordFenced {s : Step} {f : FenceState} (h : Has s.n f) (p : NodeId) :
    Has (Controld.recordFenced p s).n
      { f with expected := f.expected.set p .down, writes := f.writes ++ [fencedWrite s.n p] } :=
  (h.peerDown p).on fun f => { f with writes := f.writes ++ [fencedWrite s.n p] }

theorem recordFenced_map (s : Step) (p : NodeId) (g : Node → Node) :
    (Controld.recordFenced p (s.map g)).n = (Controld.recordFenced p { n := g s.n }).n := rfl

theorem recordFenced_out (s : Step) (p : NodeId) : (recordFenced p s).out = s.out ++ [.fenced p] := by
  unfold recordFenced; rfl

/-! ## The answer to a request -/

/-- What a controller shows as it takes the answer to its request `o`, for the action `a` that has the number of
that in its graph. -/
def seenFenceAnswered (n : Node) (e : Engine) (a : GraphAction) (o : Order) (ok : Bool) : Design.FenceAnswered :=
  let s := takeAnswer o ok { n }
  let b := s.n.te.bind (·.actions[o.name.action]?)
  { isDc := n.dc, running := n.graph = .running, named := (e.named o.name).isSome, succeeded := ok,
    done := a.confirmed, confirms := !a.confirmed && b.any fun b => b.confirmed && !b.failed,
    fails := b.any (·.failed), writes := s.out.any (· matches .fenced _) }

theorem design_fenceAnswered (n : Node) (e : Engine) (a : GraphAction) (o : Order) (ok : Bool)
    (he : n.te = some e) (ha : e.actions[o.name.action]? = some a) (hf : a.failed = false) :
    Design.designFenceAnswered (seenFenceAnswered n e a o ok) := by
  have hab (m : Node) (k : Nat) (r : Bool) :
      ((m.abort k r).te.bind (·.actions[o.name.action]?)) = m.te.bind (·.actions[o.name.action]?) := by
    unfold Node.abort; repeat' split
    all_goals simp_all [Node.push]
  unfold Design.designFenceAnswered seenFenceAnswered takeAnswer
  by_cases hn : o.name.controller = e.uuid ∧ o.name.graph = e.graph
  · cases hd : n.dc <;> cases hg : n.graph <;> cases ok <;> cases hc : a.confirmed <;>
      simp [he, ha, hf, hn, hc, Engine.named, recordFenced, Node.countFencing, Node.onFencing, Node.peerDown,
        Node.writeStates, Node.expect, Node.setPhase, Node.setPeer, Node.onEngine, Engine.setAction, hab]
  · cases hd : n.dc <;> cases hg : n.graph <;> cases ok <;> cases hc : a.confirmed <;>
      simp [he, ha, hf, hn, hc, Engine.named]

/-! ## The news of a fencing -/

/-- What a controller shows as it gets the news of a fencing of `p`. -/
def seenFenceNews (n : Node) (p : NodeId) (ok own executed : Bool) : Design.FenceNews :=
  let s := takeNews p ok own executed { n }
  { succeeded := ok, self := p = n.self, known := true, isDc := n.dc, own, dcTarget := n.dcName = some p,
    noDc := n.dcName.isNone, executed, exits := s.n.exited && s.n.staysDown,
    forgets := s.n.phase p = .none && s.n.expected p = .down,
    writes := s.out.any (· matches .fenced _), remembers := (fencingOf s.n).cleanup.contains p,
    aborts := abortedNow n s.n }

/-- The phase of a node after the controller took it for one that is down. -/
theorem peerDown_phase (n : Node) (p : NodeId) (h : p < n.peers.length) : (n.peerDown p).phase p = .none := by
  simp [Node.peerDown, Node.expect, Node.setPhase, Node.setPeer, Node.phase, Node.onFencing, h, nextPhase,
    phaseNumber]

/-- What the controller has of the engine after it took the node `p` for one that is down. -/
theorem peerDown_te (n : Node) (e : Engine) (f : FenceState) (p : NodeId) (he : n.te = some e)
    (hf : e.fencing = some f) :
    (n.peerDown p).te = some { e with fencing := some { f with expected := f.expected.set p .down } } := by
  simp [Node.peerDown, Node.expect, Node.setPhase, Node.setPeer, Node.onFencing, he, hf]

/-- Of a controller that runs, whose transition goes on if it is the DC, and that has nothing remembered of a node
that it does not take for one that is down and has not joined. (Only a DC has nodes in a phase of the join, so this
leaves a follower to be one that does not expect the node to be down.) -/
theorem design_fenceNews (n : Node) (e : Engine) (f : FenceState) (p : NodeId) (ok own executed : Bool)
    (he : n.te = some e) (hf : e.fencing = some f) (ha : e.aborted = 0) (hx : n.exited = false)
    (hs : n.dc = true → n.state.leavesGraph = false)
    (hg : n.dc = true → n.graph ≠ .gone) (hp : p < n.peers.length)
    (hl : p < f.expected.length) (hj : ¬(n.phase p = .none ∧ n.expected p = .down)) (hc : p ∉ f.cleanup) :
    Design.designFenceNews (seenFenceNews n p ok own executed) := by
  unfold Design.designFenceNews seenFenceNews takeNews
  by_cases hself : p = n.self
  · cases ok <;> cases hd : n.dc <;>
      simp [hself, he, hf, ha, hx, fencingOf, abortedNow, Node.countFencing, Node.onFencing, Node.phase] <;>
      simp_all [Node.phase, Node.expected]
  · rcases hn : n.dcName with _ | d
    all_goals
      try by_cases hd' : d = p
      all_goals
        cases ok <;> cases hd : n.dc <;> cases own <;> cases executed <;> cases hg' : n.graph <;>
        simp_all [fencingOf, abortedNow, Node.countFencing, Node.onFencing, Node.phase, recordFenced, Node.peerDown,
          Node.expect, Node.writeStates, Node.setPhase, Node.setPeer, Node.expected, nextPhase, phaseNumber,
          Node.abort, Node.push, topPriority]

/-! ## What is recorded of a node that was fenced -/

/-- What a controller shows as it records that the node `p` was fenced. That it has the transient attributes
deleted is not in the model. -/
def seenFencedWritten (n : Node) (p : NodeId) : Design.FencedWritten :=
  let s := recordFenced p { n }
  let w := (fencingOf s.n).writes.getLast?
  { back := n.active p || n.phase p ≠ .none, seen := (n.peers[p]?.map Peer.known).getD false,
    phaseNone := s.n.phase p = .none && w.any fun w => w.node = p && w.joined = some false,
    expectedDown := s.n.expected p = .down && w.any (·.expected = some .down),
    membership := w.any (·.member.isSome), history := s.out = [.fenced p], attributes := true,
    offers := s.out.any (· matches .send ..) || s.n.phase p = .welcomed || s.n.joinId ≠ n.joinId }

theorem design_fencedWritten (n : Node) (e : Engine) (f : FenceState) (p : NodeId)
    (he : n.te = some e) (hf : e.fencing = some f) (hp : p < n.peers.length) (hl : p < f.expected.length) :
    Design.designFencedWritten (seenFencedWritten n p) := by
  have h := Has.recordFenced (s := { n }) ⟨e, he, hf⟩ p
  have hph : (recordFenced p { n }).n.phase p = .none := peerDown_phase n p hp
  have hex : (recordFenced p { n }).n.expected p = .down := by
    obtain ⟨e', he', hf'⟩ := h
    simp [Node.expected, he', hf', hl]
  have hj : (recordFenced p { n }).n.joinId = n.joinId := by unfold recordFenced; rfl
  have ho : (recordFenced p { n }).out = [.fenced p] := recordFenced_out _ p
  unfold Design.designFencedWritten seenFencedWritten
  simp only [h.fencing, hph, hex, hj, ho]
  cases hk : (n.peers[p]?.map Peer.known).getD false <;> simp [fencedWrite, hk]

/-! ## The nodes that a controller remembers as fenced -/

/-- What a controller shows of its list as it goes from `n` to `m` with the effects `out`, by the event `x`. That
something is recorded counts as from the list only where the controller becomes the DC; in the other events nothing is
said of what it records. -/
def seenCleanup (x : Design.CleanupEvent NodeId) (n m : Node) (out : List Effect) : Design.Cleanup NodeId :=
  { event := x, before := (· ∈ (fencingOf n).cleanup), after := (· ∈ (fencingOf m).cleanup),
    written := fun q => x = .takesOver ∧ Effect.fenced q ∈ out }

/-- The news of a fencing of `p`, for a controller that remembers them: one that is not the DC, and takes `p` or
no node for it. What it records at once, if its own fencer did it, is not for the list. -/
theorem design_cleanup_news (n : Node) (e : Engine) (f : FenceState) (p : NodeId) (own executed : Bool)
    (he : n.te = some e) (hf : e.fencing = some f) (hd : n.dc = false) (hs : p ≠ n.self)
    (hn : n.dcName = none ∨ n.dcName = some p) :
    let s := takeNews p true own executed { n }
    Design.designCleanup (seenCleanup (.news p) n s.n s.out) := by
  intro s q
  have h : Has n f := ⟨e, he, hf⟩
  have : (fencingOf s.n).cleanup = f.cleanup ++ [p] := by
    rcases hn with hn | hn <;> cases executed <;>
      simp only [s, takeNews, hs, hd, hn, Node.countFencing, map_n, Bool.true_and, decide_false, Bool.false_eq_true,
        ite_false, Option.all_none, Option.all_some, decide_true, ite_true, Bool.not_true, onFencing_dc,
        onFencing_dcName, recordFenced_map]
    · rw [((((h.on _).on _)).peerDown p).fencing]
    · rw [((((Has.recordFenced (s := { n := n.onFencing _ }) (h.on _) p).on _)).peerDown p).fencing]
    · rw [((((h.on _).on _)).peerDown p).fencing]
    · rw [((((Has.recordFenced (s := { n := n.onFencing _ }) (h.on _) p).on _)).peerDown p).fencing]
  simp [seenCleanup, this, h.fencing]

/-- The node `p` becomes a member. -/
theorem design_cleanup_member (n : Node) (e : Engine) (f : FenceState) (p : NodeId) (q : Peer)
    (he : n.te = some e) (hf : e.fencing = some f) (hq : n.peers[p]? = some q) (hm : q.member = false)
    (hd : n.dc = false) :
    Design.designCleanup (seenCleanup (.member p) n (n.memberChanged p true) []) := by
  intro r
  have : (fencingOf (n.memberChanged p true)).cleanup = f.cleanup.filter (· ≠ p) := by
    simp [Node.memberChanged, hq, hm, fencingOf, Node.dcSees, Node.stateSeen, Node.wake, Node.writeStates,
      Node.onFencing, Node.setPeer, Node.say, hd, he, hf]
  simp [seenCleanup, this, Has.fencing ⟨e, he, hf⟩]

/-- The controller enters the state `notDc`. -/
theorem design_cleanup_follows (n : Node) (last : State) (h : n.state = .notDc) (hl : last ≠ .finalizeJoin) :
    Design.designCleanup (seenCleanup .follows n (n.enter last) []) := by
  intro q
  have : (fencingOf (n.enter last)).cleanup = [] := by
    cases he : n.te with
    | none => by_cases hr : last = .releaseDc <;>
        simp [Node.enter, h, hl, hr, fencingOf, Node.want, Node.unwant, Node.onFencing, Node.say, he]
    | some e => cases hf : e.fencing <;> by_cases hr : last = .releaseDc <;>
        simp [Node.enter, h, hl, hr, fencingOf, Node.want, Node.unwant, Node.onFencing, Node.say, he, hf]
  simp [seenCleanup, this]

/-- The controller becomes the DC. -/
theorem design_cleanup_takesOver (n : Node) :
    let s := cleanUp { n }
    Design.designCleanup (seenCleanup .takesOver n s.n s.out) := by
  intro s q
  have fold (ps : List NodeId) (s : Step) :
      (ps.foldl (fun s p => recordFenced p s) s).out = s.out ++ ps.map .fenced := by
    induction ps generalizing s with
    | nil => simp
    | cons p ps ih => simp [ih, recordFenced_out]
  have hc : ((n.te.bind (·.fencing)).map (·.cleanup)).getD [] = (fencingOf n).cleanup := by
    unfold fencingOf; cases n.te.bind (·.fencing) <;> rfl
  have ho : s.out = (fencingOf n).cleanup.map .fenced := by
    simp only [s, cleanUp, map_out, fold, hc]; simp
  have ha : (fencingOf s.n).cleanup = [] := by
    have empty (m : Node) : (fencingOf (m.onFencing ({ · with cleanup := [] }))).cleanup = [] := by
      cases he : m.te with
      | none => simp [fencingOf, Node.onFencing, he]
      | some e => cases hf : e.fencing <;> simp [fencingOf, Node.onFencing, he, hf]
    exact empty _
  simp [seenCleanup, ha, ho]

/-! ## How often a node could not be fenced -/

/-- How often the node `p` could not be fenced, as the controller counts. -/
def failuresOf (n : Node) (p : NodeId) : Nat := (fencingOf n).failures.getD p 0

/-- By the answer to a request `o` of its transition, a controller that is the DC. -/
theorem design_fenceCounted_answer (n : Node) (e : Engine) (f : FenceState) (a : GraphAction) (o : Order) (ok : Bool)
    (he : n.te = some e) (hf : e.fencing = some f) (ha : e.named o.name = some a) (hd : n.dc = true)
    (hg : n.graph = .running) (hl : o.node < f.failures.length) :
    Design.designFenceCounted
      { isDc := n.dc, answer := true, succeeded := ok, before := failuresOf n o.node,
        after := failuresOf (takeAnswer o ok { n }).n o.node } := by
  have h : Has n f := ⟨e, he, hf⟩
  have hact (g : GraphAction → GraphAction) : Has (n.onEngine (·.setAction o.name.action g)) f :=
    ⟨e.setAction o.name.action g, by simp [Node.onEngine, he], hf⟩
  unfold Design.designFenceCounted failuresOf takeAnswer
  simp only [hd, hg, he, ha, h.fencing, Option.bind_some, Bool.true_and, decide_true, ite_true, bne_self_eq_false,
    Bool.false_eq_true, ite_false]
  cases ok
  · simp only [Bool.false_eq_true, ite_false, map_n, fencing_abort, Node.countFencing]
    rw [((hact _).on _).fencing]; simp [hl]
  · simp only [ite_true, map_n, Node.countFencing]
    split
    · rw [(h.on _).fencing]; simp [hl]
    · refine (congrArg (·.failures.getD o.node 0)
        ((Has.recordFenced (s := { n := n.onEngine _ }) (hact _) o.node).on _).fencing).trans ?_
      simp [hl]

/-- By the news of a fencing of another node. -/
theorem design_fenceCounted_news (n : Node) (e : Engine) (f : FenceState) (p : NodeId) (ok own executed : Bool)
    (he : n.te = some e) (hf : e.fencing = some f) (hs : p ≠ n.self) (hl : p < f.failures.length) :
    Design.designFenceCounted
      { isDc := n.dc, answer := false, succeeded := ok, before := failuresOf n p,
        after := failuresOf (takeNews p ok own executed { n }).n p } := by
  have h : Has n f := ⟨e, he, hf⟩
  have hc (k : Nat → Nat) := h.on fun f => { f with failures := f.failures.modify p k }
  unfold Design.designFenceCounted failuresOf takeNews
  simp only [hs, h.fencing, decide_false, Bool.and_false, Bool.false_eq_true, ite_false, Node.countFencing]
  cases hd : n.dc <;> cases ok <;> simp only [map_n, hd, onFencing_dc, onFencing_dcName, Bool.not_true, Bool.not_false,
    Bool.false_eq_true, ite_false, ite_true]
  · rw [(hc _).fencing]; simp [hl]
  · split
    · cases executed
      · simp only [Bool.false_eq_true, ite_false, map_n]
        rw [(((hc _).on _).peerDown p).fencing]; simp [hl]
      · simp only [ite_true, map_n]
        refine (congrArg (·.failures.getD p 0)
          (((Has.recordFenced (s := { n := n.onFencing _ }) (hc _) p).on _).peerDown p).fencing).trans ?_
        simp [hl]
    · refine (congrArg (·.failures.getD p 0) ((hc _).peerDown p).fencing).trans ?_
      simp [hl]
  · rw [h.fencing]; simp
  · cases own
    · simp only [Bool.false_eq_true, ite_false, map_n]
      rw [((Has.recordFenced (s := { n }) h p).abort _ _ |>.peerDown p).fencing]; simp
    · simp only [ite_true]
      rw [((Has.recordFenced (s := { n }) h p).peerDown p).fencing]; simp

/-! ## What follows a fencing that failed -/

/-- What a DC shows as it gets the answer that its request `o` failed: whether its transition, which goes on and had
no abort before, ends with a new one. -/
def seenFenceFailed (n : Node) (o : Order) : Design.FenceFailed :=
  let m := (takeAnswer o false { n }).n
  { lost := false, noDevice := false, failures := failuresOf m o.node, max := (fencingOf n).max,
    again := m.te.any (·.restart) }

theorem design_fenceFailed (n : Node) (e : Engine) (f : FenceState) (a : GraphAction) (o : Order)
    (he : n.te = some e) (hf : e.fencing = some f) (ha : e.named o.name = some a) (hd : n.dc = true)
    (hg : n.graph = .running) (hs : n.state.leavesGraph = false) (h0 : e.aborted = 0) (hr : e.restart = false) :
    Design.designFenceFailed (seenFenceFailed n o) := by
  unfold Design.designFenceFailed seenFenceFailed failuresOf takeAnswer
  simp [hd, hg, he, ha, fencing_abort]
  simp [fencingOf, Node.onEngine, Node.countFencing, Node.onFencing, Node.tooManyFailures, Engine.setAction,
    Node.abort, he, hf, hg, hs, h0, hr, topPriority]

/-! ## A node that goes down -/

/-- What a DC shows, whose transition goes on without an abort before, as the node `p` leaves (`left`), or its
operations are deleted from the CIB. -/
def seenDown (n : Node) (p : NodeId) (left : Bool) : Design.DownSeen :=
  let m := if left then n.dcSees p false else (lookUnlessDown p { n }).n
  { left, fencing := n.expectedDown.contains p, aborts := abortedNow n m, forgets := m.phase p ≠ n.phase p }

/-- A transition that runs is aborted. -/
theorem aborted_abort (n : Node) (e : Engine) (he : n.te = some e) (hs : n.state.leavesGraph = false)
    (hg : n.graph = .running) : (n.abort.te.any fun e => e.aborted ≠ 0) = true := by
  have h : 0 < topPriority := by decide
  unfold Node.abort
  generalize topPriority = t at h
  simp only [he, hs, hg, Bool.false_eq_true, ite_false, Option.any_some, decide_eq_true_eq]
  omega

theorem aborted_keeps (n : Node) (k : Nat) (r : Bool) (h : (n.te.any fun e => e.aborted ≠ 0) = true) :
    ((n.abort k r).te.any fun e => e.aborted ≠ 0) = true := by
  cases he : n.te with
  | none => simp [he] at h
  | some e =>
    simp only [he, Option.any_some, decide_eq_true_eq] at h
    cases hs : n.state.leavesGraph <;> cases hg : n.graph <;> simp [Node.abort, Node.push, he, hs, hg, h]

/-- What was aborted stays so as actions are given up. -/
theorem aborted_loseActions (n : Node) (p : NodeId) (h : (n.te.any fun e => e.aborted ≠ 0) = true) :
    ((n.loseActions p).te.any fun e => e.aborted ≠ 0) = true := by
  cases he : n.te with
  | none => simp [he] at h
  | some e =>
    simp only [Node.loseActions, he]
    split
    · exact aborted_keeps _ _ _ (by simpa [he, Engine.lose] using h)
    · exact h

theorem design_downExpected (n : Node) (e : Engine) (p : NodeId) (left : Bool) (he : n.te = some e)
    (h0 : e.aborted = 0) (hd : n.dc = true) (hg : n.graph = .running) (hs : n.state = .transitionEngine)
    (hp : p < n.peers.length) (hj : n.phase p ≠ .none) :
    Design.designDownExpected (seenDown n p left) := by
  cases left
  · by_cases hc : p ∈ n.expectedDown <;>
      simp_all [Design.designDownExpected, seenDown, lookUnlessDown, lookAnew, Node.watches, abortedNow, Node.abort,
        State.leavesGraph, topPriority, Node.phase]
  · by_cases hc : p ∈ n.expectedDown
    · simp [Design.designDownExpected, seenDown, Node.dcSees, hd, hc, abortedNow, he, h0]
    · have hph : (n.dcSees p false).phase p = .none := by
        simp [Node.dcSees, hd, hc, loseActions_phase, abort_phase, checkJoin_phase, setPhase_phase, hp, nextPhase,
          phaseNumber]
      have hab : ((n.dcSees p false).te.any fun e => e.aborted ≠ 0) = true := by
        have ht : ((n.setPhase p .none).checkJoin n.state).1.te = some e := by
          simp only [Node.checkJoin, hs]; repeat' split
          all_goals simp_all [Node.setPhase, Node.setPeer, Node.say, Node.raiseFirst]
        have hr : ((n.setPhase p .none).checkJoin n.state).1.graph = .running := by
          simp only [Node.checkJoin, hs]; repeat' split
          all_goals simp_all [Node.setPhase, Node.setPeer, Node.say, Node.raiseFirst]
        have hq : ((n.setPhase p .none).checkJoin n.state).1.state = .transitionEngine := by
          simp only [Node.checkJoin, hs]; repeat' split
          all_goals simp_all [Node.setPhase, Node.setPeer, Node.say, Node.raiseFirst]
        have hst : (n.setPhase p .none).state = n.state := rfl
        simp only [Node.dcSees, hd, hc, hst, List.contains_eq_mem, decide_false, Bool.not_true, Bool.false_eq_true,
          ite_false]
        exact aborted_loseActions _ p (aborted_abort _ e ht (by rw [hq]; rfl) hr)
      simp only [Design.designDownExpected, seenDown, ite_true, abortedNow, hab, hph, Bool.or_true]
      simp [hc, Ne.symm hj]

/-! ## What can happen

Node 0 is the DC of two nodes, and has node 1 fenced by its transition number 3, or is another node that follows
that DC. -/

def fencer : Node :=
  { leading with
    expectedDown := [1],
    te := some { uuid := 1, takes := 1, graph := 3, cached := true, fencing := some (.fresh 2 10), actions :=
      [{ order := orderOf 1 3 0 .other 1, ordered := true, fence := true },
       { order := orderOf 1 3 1 .start 0, inputs := [0] }] } }

/-- Node 0, which follows node `d`, or nobody. -/
def follower (d : Option NodeId) (nodes : Nat := 2) : Node :=
  { fencer with
    dc := false, state := .notDc, graph := .done, dcName := d, expectedDown := [],
    peers := List.replicate nodes { known := true, member := true, online := true },
    te := some { uuid := 1, fencing := some (.fresh nodes 10) } }

/-- `design_fenceNews` is about a controller, too, that follows a node that is fenced, as it hears of that. -/
example (own executed : Bool) :
    Design.designFenceNews (seenFenceNews (follower (some 1)) 1 true own executed) :=
  design_fenceNews _ _ _ _ _ _ _ rfl rfl rfl rfl (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)

/-- The answer to a request of an earlier transition changes nothing, though the node was fenced. -/
theorem can_drop_answer : takeAnswer (orderOf 1 2 0 .other 1) true { n := fencer } = { n := fencer } := by
  decide +kernel

/-- The DC gets the news of a fencing that somebody else asked for after the node has booted and joined again. It
takes the node for down, and has its new history deleted. -/
theorem can_forget_rejoined :
    let n := { fencer with graph := .done, expectedDown := [] }
    let s := takeNews 1 true false true { n }
    n.active 1 = true ∧ n.phase 1 = .confirmed ∧ s.n.active 1 = true ∧ s.n.phase 1 = .none ∧
      s.n.expected 1 = .down ∧ s.out = [.fenced 1] ∧ s.n.queue.map (·.input) = [.calculate] := by
  decide +kernel

/-- Nobody records the fencing of a third node, of which a controller hears that takes a node for the DC that has
just died. -/
theorem can_leave_unrecorded :
    let s := takeNews 2 true false true { n := follower (some 1) 3 }
    s.out = [] ∧ (fencingOf s.n).cleanup = [] ∧ s.n.expected 2 = .down := by decide +kernel

/-- A controller without a DC remembers a node as fenced that is back already, and has its history deleted as it
becomes the DC. -/
theorem can_remember_returned :
    let s := takeNews 1 true false false { n := follower none }
    s.n.active 1 = true ∧ s.out = [] ∧ (fencingOf s.n).cleanup = [1] ∧ (cleanUp { n := s.n }).out = [.fenced 1] := by
  decide +kernel

/-- A controller that is not the DC counts a failure, which the DC does not count if somebody else asked. -/
theorem can_count_differently :
    failuresOf (takeNews 1 false false false { n := follower (some 0) }).n 1 = 1 ∧
      failuresOf (takeNews 1 false false false { n := fencer }).n 1 = 0 := by decide +kernel

/-- After as many failures as are allowed the transition ends, and no new one follows. Before that, one does. -/
theorem can_give_up :
    let limited (k : Nat) := { fencer with te := fencer.te.map ({ · with fencing := some (.fresh 2 k) }) }
    let after (k : Nat) := (takeAnswer (orderOf 1 3 0 .other 1) false { n := limited k }).n.te.map (·.restart)
    after 1 = some false ∧ after 2 = some true := by decide +kernel

/-- The node that is being fenced leaves, which changes nothing, and comes up again, and the DC has it join though
the fencing has not ended. -/
theorem can_join_while_fenced :
    fencer.dcSees 1 false = fencer ∧
      (fencer.dcSees 1 true).queue.map (·.input) = [.input .nodeJoin] ∧ fencer.graph = .running := by decide +kernel

end PcmkVerif.Proofs.Controld
