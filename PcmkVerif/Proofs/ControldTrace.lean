-- SPDX-License-Identifier: GPL-2.0-or-later
import PcmkVerif.Proofs.Validate
import PcmkVerif.Model.Controld.Trace

/-!
# The search tries every kind of event that a trace of the controllers allows

The search for a run that explains a trace of the controllers tries, in each configuration, every kind
of event of a loose run (`looseKinds`), but a fault only where the driver's next observation is one of
its kind (`worth`), and what the environment gives a node only where that node's next observation says
it (`Config.givenNext`). `guide_complete` says that no other kind has an event that the monitor
(`validatorWith`) allows. So when the search rejects a trace, the model has no loose run that the
monitor accepts (`search_rejected`).
-/

namespace PcmkVerif.Proofs.Controld

open PcmkVerif.Model PcmkVerif.Model.Validate PcmkVerif.Model.Controld PcmkVerif.Proofs.Validate

/-! The comparisons (`==`) of the states, the configurations and the kinds, which the search uses, are
equality. -/

deriving instance ReflBEq, LawfulBEq for Election.Standing, Election.State, Election.Msg
deriving instance ReflBEq, LawfulBEq for Design.Task, Design.ActionName, Term, Order, Controld.Outcome, Done,
  Record, GraphAction, Expected, NodeState, StateWrite, FenceState, Engine, Exec, Watch
deriving instance ReflBEq, LawfulBEq for Controld.Msg, Act, Queued, Entry, Arg, Note, Peer, Node,
  SyncEnd, Budget, View, Delivery, Member, Removal, Fencing, Cluster, Given, Kind, Config

/-- The transitions that the validator of a trace replays are those of the kinds of a loose run, and
of what the trace says that the environment gives the nodes. -/
theorem validator_next (tr : Trace) (s : Cluster) :
    (validator tr).next s = (looseKinds s ++ tr.givens).flatMap (gen s) := rfl

/-- A trace of the controllers that the replay accepts with a witness is made by a loose run of the
model from every node down: each move is a transition (`validator_next`) whose observations the
monitor consumed in order, and at the end the whole trace is consumed. -/
theorem checkWitness_accepts (tr : Trace) (w : List (Validate.Move Kind))
    (h : checkWitness (validator tr) tr.start.1 tr.start.2 w = true) :
    Accepted (validator tr) tr.start.1 tr.start.2 :=
  checkWitness_sound (validator tr) (fun _ _ => List.contains_iff_mem.mp) w _ _ h

/-- Of a step of which the monitor consumes something, the first observation is the next one of its
sequence. -/
theorem fitting_head {tr : Indexed} {c : Config} {j : Nat} {m : Note} {ms : List Note} {o : Timed}
    {os : List Timed} (hr : c.rest tr.rests j = o :: os) (h : c.fitting tr j (m :: ms) ≠ 0) :
    o.obs = m := by
  by_cases he : o.obs = m
  · exact he
  · refine absurd ?_ h
    unfold Config.fitting
    by_cases hs : o.obs = { kind := "start" }
    · have hm : ({ kind := "start" } : Note) ≠ m := hs ▸ he
      simp [hr, hs, hm]
    · simp [hr, he, hs]

/-- When the monitor allows a step with observations, the first is the next one of its sequence. -/
theorem consumeStep_head {tr : Indexed} {c c' : Config} {e : Event} {j : Nat} {m : Note}
    {ms : List Note} (hp : project tr.nodes e = (j, m :: ms)) (h : c.consumeStep tr e = some c') :
    ∃ o, c.head tr.rests j = some o ∧ o.obs = m := by
  unfold Config.consumeStep at h
  simp only [hp] at h
  unfold Positions.head
  cases hr : c.rest tr.rests j with
  | nil => simp [hr] at h
  | cons o os =>
    simp only [hr, List.length_cons, List.take_succ_cons] at h
    split at h
    · rename_i hc
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
      exact ⟨o, rfl, fitting_head hr hc.1⟩
    · simp at h

/-- When the monitor allows that the environment gives a node something, the next observation of the node
says it. -/
theorem consumeGiven_head {tr : Indexed} {c c' : Config} {n : Election.NodeId} {g : Given}
    (h : c.consumeGiven tr n g = some c') : ∃ o, c.head tr.rests n = some o ∧ g ∈ o.obs.givens := by
  unfold Config.consumeGiven at h
  obtain ⟨o, ho, h⟩ := Option.bind_eq_some_iff.mp h
  split at h
  · rename_i hc
    simp only [Bool.and_eq_true] at hc
    exact ⟨o, ho, List.contains_iff_mem.mp hc.1⟩
  · simp at h

/-- The guide of the controllers' validator names every kind of event that the monitor allows. -/
theorem guide_complete (tr : Trace) :
    GuideComplete (validatorWith tr.index) (fun _ _ => True) := by
  intro s c k e t c' _ hk hg hc
  simp only [validatorWith, List.mem_append] at hk hg hc ⊢
  rcases hk with hk | hk
  · refine .inl (List.mem_filter.mpr ⟨hk, ?_⟩)
    have key {kind : String} {args : List Arg}
        (hs : c.consume tr.index e = c.consumeStep tr.index e)
        (hp : project tr.index.nodes e = (tr.index.nodes, [{ kind, args }])) :
        (c.head tr.index.rests tr.index.nodes).any (·.obs.kind == kind) = true := by
      obtain ⟨o, ho, hm⟩ := consumeStep_head hp (hs ▸ hc)
      simp [ho, hm]
    have of {m : Controld.Move} (ha : e.action = m) :
        project tr.index.nodes e = project tr.index.nodes { e with action := m } := by rw [← ha]
    cases k with
    | boot | kill | merge | reform =>
      have ha := congrArg (·.1.action) (List.mem_singleton.mp hg)
      exact key (by unfold Config.consume; rw [ha]) ((of ha).trans rfl)
    | crash =>
      obtain ⟨x, -, hx⟩ := List.mem_map.mp hg
      have ha := (congrArg (·.1.action) hx).symm
      exact key (by unfold Config.consume; rw [ha]) ((of ha).trans rfl)
    | partition =>
      obtain ⟨_, -, hx⟩ := List.mem_flatMap.mp hg
      obtain ⟨x, -, hx⟩ := List.mem_map.mp hx
      have ha := (congrArg (·.1.action) hx).symm
      exact key (by unfold Config.consume; rw [ha]) ((of ha).trans rfl)
    | _ => rfl
  · right
    simp only [Trace.givens, List.mem_flatMap, List.mem_range, List.mem_map] at hk
    obtain ⟨n, hn, o, -, g, -, rfl⟩ := hk
    simp only [gen, List.mem_singleton, Prod.mk.injEq] at hg
    obtain ⟨rfl, -⟩ := hg
    obtain ⟨o, ho, hm⟩ := consumeGiven_head hc
    simp only [Config.givenNext, List.mem_flatMap, List.mem_range]
    exact ⟨n, hn, by simp [ho, hm]⟩

/-- When the search for a run that explains a trace of the controllers rejects, the model has no loose
run from every node down that the monitor accepts. `tests/lean/ControldTraceCheck.lean` has traces
that the search rejects. -/
theorem search_rejected (tr : Trace) {max : Nat} {f : Cluster × Config} {n : Nat}
    (h : search (validator tr) tr.start.1 tr.start.2 max = .rejected f n) :
    ¬Accepted (validator tr) tr.start.1 tr.start.2 :=
  Validate.search_rejected (validator tr) (guide_complete tr)
    ⟨fun _ _ _ => trivial, fun _ _ => trivial⟩ trivial h

end PcmkVerif.Proofs.Controld
