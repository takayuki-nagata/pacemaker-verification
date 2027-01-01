-- SPDX-License-Identifier: GPL-2.0-or-later
import PcmkVerif.Model.Controld.Properties
import PcmkVerif.Model.Controld.Expect
import PcmkVerif.Spec.Controld

/-!
# The controllers: what the decided properties establish

`PcmkVerif.Model.Controld.Properties` decides, on the states of the model of a cluster of controllers,
the statements of `PcmkVerif.Spec.Controld` and expected properties of
`PcmkVerif.Model.Controld.Expect`. Here, that each decision establishes the statement about a part of
that state (`snapshot`, `expectPart`), with the model's notion of a settled part. That this notion
is that of the statements is read, not proved, but for `settled_kinds`: a settled part leaves its own
nodes nothing to do.

`settlesB_sound` establishes less than `expectSettles` says: that there are runs of the model that
settle, not that every fair run does; so does `transitionEndsB_sound`, for `expectTransitionEnds`.

That a property holds in every state is a matter of the explorations: nothing here proves it.

One theorem is on a design property instead, `design_inTurn`, as the executor is part of the model of the cluster.
-/

namespace PcmkVerif.Proofs.Controld

open PcmkVerif.Model PcmkVerif.Model.Controld
open PcmkVerif.Model.Election (NodeId)

/-- A part of a state as the specification sees it. -/
def snapshot (s : Cluster) (part : List NodeId) : Spec.Controld.Snapshot NodeId where
  members := part.filter s.running
  isDc n := s.isDc n = true
  recordedDc n := (s.member n).dcUuid
  started n := (s.member n).rank
  settled := s.settled part = true

/-- A part of a state as the expected properties see it. -/
def expectPart (s : Cluster) (part : List NodeId) : Expect.Part NodeId where
  members := part
  settled := s.settled part = true
  isDc n := s.isDc n = true
  namesDc := s.namesDc
  counted n := s.counted part n = true

/-- In a settled part, no node of it has a step left to do and no timer of it runs. -/
theorem settled_kinds (s : Cluster) (part : List NodeId) (h : s.settled part = true)
    (n : NodeId) (hn : n ∈ part) :
    (s.member n).busy = false ∧ (s.member n).timers = [] := by
  simp only [Cluster.settled, Cluster.quiet, Bool.and_eq_true, List.all_eq_true] at h
  exact ⟨by simpa using h.1.1 n hn, by simpa using h.2 n hn⟩

/-- Where `oneDcB` holds of a part, `OneDc` does. -/
theorem oneDcB_sound (s : Cluster) (part : List NodeId) (h : oneDcB s part = true) :
    Spec.Controld.OneDc (snapshot s part) := by
  intro hs hne
  simp only [snapshot] at hs hne ⊢
  simp only [oneDcB, hs, Bool.not_true, Bool.false_or, Bool.or_eq_true, List.isEmpty_iff, hne,
    false_or, List.any_eq_true, List.all_eq_true] at h
  obtain ⟨d, hd, h⟩ := h
  exact ⟨d, hd, fun n hn => by have := h n hn; simp only [beq_iff_eq] at this; simp [this]⟩

/-- Where `dcRecordedB` holds of a part, `DcRecorded` does. -/
theorem dcRecordedB_sound (s : Cluster) (part : List NodeId) (h : dcRecordedB s part = true) :
    Spec.Controld.DcRecorded (snapshot s part) := by
  intro hs d hd hdc n hn
  simp only [snapshot] at hs hd hdc hn ⊢
  simp only [dcRecordedB, hs, Bool.not_true, Bool.false_or, List.all_eq_true] at h
  have := h d hd
  simp only [hdc, Bool.not_true, Bool.false_or, List.all_eq_true, beq_iff_eq] at this
  exact this n hn

/-- Where `longestRunningB` holds of a part, `LongestRunning` does. -/
theorem longestRunningB_sound (s : Cluster) (part : List NodeId)
    (h : longestRunningB s part = true) : Spec.Controld.LongestRunning (snapshot s part) := by
  intro hs d hd hdc n hn
  simp only [snapshot] at hs hd hdc hn ⊢
  simp only [longestRunningB, hs, Bool.not_true, Bool.false_or, List.all_eq_true] at h
  have := h d hd
  simp only [hdc, Bool.not_true, Bool.false_or, List.all_eq_true, decide_eq_true_eq] at this
  exact this n hn

/-- Where `expectOneDcB` holds of a part, `expectOneDc` does. -/
theorem expectOneDcB_sound (s : Cluster) (part : List NodeId) (h : expectOneDcB s part = true) :
    Expect.expectOneDc (expectPart s part) := by
  intro hs hne
  simp only [expectPart] at hs hne ⊢
  simp only [expectOneDcB, hs, Bool.not_true, Bool.false_or, Bool.or_eq_true, List.isEmpty_iff,
    hne, false_or, List.any_eq_true, List.all_eq_true, Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨d, hd, h⟩ := h
  exact ⟨d, hd, fun n hn => ⟨by simp [(h n hn).1], (h n hn).2⟩⟩

/-- What a DC counts is one of its nodes. -/
theorem counted_lt (s : Cluster) (part : List NodeId) (n : NodeId) (h : s.counted part n = true) :
    ∃ d ∈ part, n < (s.member d).ctl.peers.length := by
  simp only [Cluster.counted, List.any_eq_true, Bool.and_eq_true] at h
  obtain ⟨d, hd, ⟨_, ha⟩, _⟩ := h
  refine ⟨d, hd, ?_⟩
  unfold Node.active at ha
  by_cases hl : n < (s.member d).ctl.peers.length
  · exact hl
  · simp [List.getElem?_eq_none (Nat.le_of_not_lt hl)] at ha

/-- Where `allCountedB` holds of a part, `expectAllCounted` does. -/
theorem allCountedB_sound (s : Cluster) (part : List NodeId) (h : allCountedB s part = true) :
    Expect.expectAllCounted (expectPart s part) := by
  intro hs hne n
  simp only [expectPart] at hs hne ⊢
  simp only [allCountedB, hs, Bool.not_true, Bool.false_or, Bool.or_eq_true, List.isEmpty_iff,
    hne, false_or, List.all_eq_true, List.mem_append, List.mem_flatMap, List.mem_range,
    beq_iff_eq] at h
  constructor
  · intro hc
    have := h n (.inr (counted_lt s part n hc))
    rw [hc] at this
    simpa using this.symm
  · intro hn
    have := h n (.inl hn)
    rw [this]; simpa using hn

/-- A run of the model: each state follows from the one before by an enabled kind of event. -/
inductive Runs : Cluster → Cluster → Prop
  | refl (s : Cluster) : Runs s s
  | step {s t u : Cluster} (e : Event) : (e, t) ∈ next s → Runs t u → Runs s u

/-- A node of a part at rest has nothing to send. -/
theorem quiet_outbox {s : Cluster} {p : List NodeId} (h : s.quiet p = true) {n : NodeId}
    (hn : n ∈ p) (ht : (s.member n).timers ≠ []) : (s.member n).outbox.isEmpty = true := by
  simp only [Cluster.quiet, Bool.and_eq_true, List.all_eq_true] at h
  have hb := h.1 n hn
  unfold Member.timers at ht
  unfold Member.busy at hb
  split at ht
  · simp at ht
  · rename_i he
    simp only [he, Bool.false_eq_true, ↓reduceIte] at hb
    revert hb
    cases (s.member n).outbox.isEmpty <;> simp

/-- A step of a fair run is one of the model. -/
theorem fairStep_next (a late : Bool) (s t : Cluster) (h : fairStep a s late = some t) :
    ∃ e, (e, t) ∈ next s := by
  simp only [fairStep, Option.map_eq_some_iff] at h
  obtain ⟨⟨e, u⟩, h, rfl⟩ := h
  obtain ⟨k, hk, hg⟩ := List.exists_of_findSome?_eq_some h
  have hg : (e, u) ∈ gen s k := by
    cases late
    · exact List.mem_of_mem_head? hg
    · exact List.mem_of_mem_getLast? hg
  refine ⟨e, List.mem_map.2 ⟨(e, u), List.mem_flatMap.2 ⟨k, ?_, hg⟩, rfl⟩⟩
  have hw : ∃ W : List Kind, (∀ k ∈ W, k ∈ kinds s) ∧ (W = [] → s.urgent = []) ∧
      (if !s.urgent.isEmpty then s.urgent else
        (s.parts.flatten.flatMap fun n => (s.member n).work n) ++ s.fenceWork) = W := by
    refine ⟨_, ?_, ?_, rfl⟩
    · intro k hk
      by_cases hu : s.urgent = []
      · simp only [hu, List.isEmpty_nil, Bool.not_true, Bool.false_eq_true, ite_false,
          List.mem_append] at hk
        simp only [kinds, hu, List.isEmpty_nil, Bool.not_true, Bool.false_eq_true, ite_false,
          List.mem_append]
        rcases hk with hk | hk <;> simp [hk]
      · simpa [kinds, hu] using hk
    · intro h
      by_cases hu : s.urgent = [] <;> simp_all
  obtain ⟨W, hwork, hurgent, hW⟩ := hw
  rw [hW] at hk
  have hall : ∀ k, k ∈ (if a then W.filter Kind.isAnswer ++ W else W) → k ∈ kinds s := by
    intro k hk
    cases a
    · exact hwork k hk
    · rcases List.mem_append.1 hk with hk | hk
      · exact hwork k (List.mem_filter.1 hk).1
      · exact hwork k hk
  have hnone : (if a then W.filter Kind.isAnswer ++ W else W) = [] → s.urgent = [] := by
    intro h
    refine hurgent ?_
    cases a
    · exact h
    · exact (List.append_eq_nil_iff.1 h).2
  revert hk hall hnone
  generalize (if a then W.filter Kind.isAnswer ++ W else W) = work
  intro hk hall hnone
  split at hk
  · -- a timer
    rename_i he
    have hu := hnone (List.isEmpty_iff.1 he)
    simp only [List.mem_flatMap, List.mem_map, List.mem_filter, List.mem_flatten] at hk
    obtain ⟨_, _, _, ⟨⟨n, ⟨p, ⟨hp, hq⟩, hn⟩, tm, ht, rfl⟩, _⟩, rfl⟩ := hk
    have ho := quiet_outbox hq hn (List.ne_nil_of_mem ht)
    have : Kind.timer n tm false ∈ s.parts.flatMap (fun p =>
        let early := !s.quiet p
        if early && s.budget.earlyTimers = 0 then [] else
          (p.filter fun n => (s.member n).outbox.isEmpty).flatMap fun n =>
            (s.member n).timers.map (.timer n · early)) := by
      refine List.mem_flatMap.2 ⟨p, hp, ?_⟩
      simp only [hq, Bool.not_true, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
      exact List.mem_flatMap.2 ⟨n, List.mem_filter.2 ⟨hn, ho⟩, List.mem_map.2 ⟨tm, ht, rfl⟩⟩
    simp only [kinds, hu, List.isEmpty_nil, Bool.not_true, Bool.false_eq_true, ite_false,
      List.mem_append]
    simp only [this, or_true, true_or]
  · exact hall k hk

/-- A fair run is a run of the model. -/
theorem fairRun_runs (a : Bool) : ∀ (fuel : Nat) (s : Cluster), Runs s (fairRun a fuel s)
  | 0, s => .refl s
  | fuel + 1, s => by
    unfold fairRun
    split
    · rename_i t h
      obtain ⟨e, he⟩ := fairStep_next a _ s t h
      exact .step e he (fairRun_runs a fuel t)
    · exact .refl s

/-- Where `settlesB` holds of a state, a run of the model leads from it to one in which every part
has settled. -/
theorem settlesB_sound (s : Cluster) (h : settlesB s = true) :
    ∃ t, Runs s t ∧ ∀ p ∈ t.parts, t.settled p = true := by
  simp only [settlesB, List.all_eq_true] at h
  exact ⟨_, fairRun_runs false _ s, h false (by simp)⟩

/-! ## The resource

Each view below takes from a state or a step of the model what a statement is about. Whether the
model's fields are what the statement means (`Exec.apart`, `Exec.unchanged`, `Exec.probed`,
`Exec.stopFailed`) is read, not proved. -/

/-- An operation that begins in a step from `s`, on a node that DCs took in since it booted, in the terms
`joined`, the latest first: the state has only the latest, also after the node's controller has died. -/
def begunView (s : Cluster) (o : Order) (joined : List Term) : Expect.Begun Term × Prop :=
  ({ orderedIn := o.term, joined }, joined.head? = (s.member o.node).exec.joined)

/-- Where `ordersCurrentB` holds of a step, `expectOrdersCurrent` does of each operation that begins. -/
theorem ordersCurrentB_sound (s : Cluster) (e : Event) (h : ordersCurrentB s e = true) (o : Order)
    (ho : o ∈ e.began) (joined : List Term) (hj : (begunView s o joined).2) :
    Expect.expectOrdersCurrent (begunView s o joined).1 := by
  intro t earlier ht _
  simp only [begunView] at hj ht ⊢
  simp only [ordersCurrentB, List.all_eq_true] at h
  have := h o ho
  rw [← hj, ht] at this
  exact (by simpa using this : t = o.term).symm

/-- Where the resource is active, and which nodes are connected, by the bookkeeping of `Exec.apart`. -/
def placement (s : Cluster) : Expect.Placement NodeId Unit where
  single _ := True
  connected _ n m := s.connected n m = true
  active _ n := (s.member n).exec.active = true

/-- What is not a node of the cluster has nothing active. -/
theorem resource_active_lt (s : Cluster) (n : NodeId) (h : (s.member n).exec.active = true) :
    n < s.members.length := by
  by_cases hl : n < s.members.length
  · exact hl
  · simp [Cluster.member, List.getD_eq_getElem?_getD, List.getElem?_eq_none (Nat.le_of_not_lt hl),
      Member.idle] at h

/-- Where `notActiveTwiceB` holds of a state, `expectNotActiveTwice` does. -/
theorem notActiveTwiceB_sound (s : Cluster) (h : notActiveTwiceB s = true) :
    Expect.expectNotActiveTwice (placement s) := by
  intro _ n m _ hc hn hm
  simp only [placement] at hc hn hm
  simp only [notActiveTwiceB, List.all_eq_true, List.mem_filter, List.mem_range, Bool.or_eq_true,
    Bool.not_eq_true', beq_iff_eq] at h
  have := h n ⟨resource_active_lt s n hn, hn⟩ m ⟨resource_active_lt s m hm, hm⟩
  simpa [hc] using this

/-- A result that the DC takes for that of the order `o`. The order has ended with it only if it is its own. -/
def awaited (d : Done) (o : Order) : Expect.Awaited Outcome where
  ended := if d.order = o then some d.outcome else none
  counted := some d.outcome

/-- Where `resultOwnB` holds of a step, `expectResultOwn` does of each result that a DC takes in it. -/
theorem resultOwnB_sound (e : Event) (h : resultOwnB e = true) (d : Done) (o : Order)
    (hd : (d, o) ∈ e.counted) : Expect.expectResultOwn (awaited d o) := by
  simp only [resultOwnB, List.all_eq_true] at h
  have : d.order = o := by simpa using h _ hd
  intro v hv
  simpa [awaited, this] using hv

/-- The records of the nodes of a part in the CIB of its DC `d`. While a stop that failed has a node wait to be
fenced, the part has not settled. -/
def records (s : Cluster) (part : List NodeId) (d : NodeId) : Expect.Records NodeId Unit Done where
  members := part
  settled := s.settled part = true ∧ s.resource = true ∧
    ∀ n ∈ part, (recordOf (s.member d).records n).status ≠ .stuck
  last n _ := (s.member n).exec.last
  recorded n _ := (recordOf (s.member d).records n).newest
  erased n _ := (s.member n).exec.cleared = true
  givenUp n _ := (recordOf (s.member d).records n).waitsFor (s.member n).exec.last = true

/-- Where `recordCurrentB` holds of a part, `expectRecordCurrent` does of the CIB of each DC of it. -/
theorem recordCurrentB_sound (s : Cluster) (part : List NodeId) (h : recordCurrentB s part = true)
    (d : NodeId) (hd : d ∈ s.dcs part) : Expect.expectRecordCurrent (records s part d) := by
  intro ⟨hs, hr, hf⟩ n hn _ hc hg
  simp only [records] at hn hc hg ⊢
  simp only [recordCurrentB, hs, hr, Bool.not_true, Bool.false_or, List.all_eq_true] at h
  have := h d hd n hn
  simpa [hf n hn, hc, hg] using this

/-- What the CIB of the DC `d` has of the node `n` of a settled part: its last entry, if an operation that ended
made it. Of what was executed there since the history was erased, the model has the last. -/
def history (s : Cluster) (d n : NodeId) : Spec.Controld.History Order where
  executed := if (s.member n).exec.cleared then [] else ((s.member n).exec.last.map (·.order)).toList
  recorded := match (recordOf (s.member d).records n).last with
    | some (o, some y) => if y = .lost then [] else [(o, 1)]
    | _ => []

/-- Where `historyTellsLastB` holds of a part that has settled, `HistoryTellsLast` does of each of its nodes
in the CIB of each DC of it. -/
theorem historyTellsLastB_sound (s : Cluster) (part : List NodeId)
    (h : historyTellsLastB s part = true) (hs : s.settled part = true) (hr : s.resource = true)
    (d n : NodeId) (hd : d ∈ s.dcs part) (hn : n ∈ part) :
    Spec.Controld.HistoryTellsLast (history s d n) := by
  intro a ha
  simp only [historyTellsLastB, hs, hr, Bool.not_true, Bool.false_or, List.all_eq_true] at h
  have := h d hd n hn
  simp only [history] at ha ⊢
  have hc : (s.member n).exec.cleared = false := by
    cases hc : (s.member n).exec.cleared <;> simp [hc] at ha ⊢
  simp only [hc, Bool.false_eq_true, ite_false, Bool.false_or] at ha this ⊢
  cases hx : (s.member n).exec.last with
  | none => simp [hx] at ha
  | some x =>
    simp only [hx, Option.map_some, Option.toList_some, List.head?_cons, Option.some.injEq] at ha
    simp only [hx, Option.all_some] at this
    split at this
    · rename_i o y hl
      simp only [Bool.and_eq_true, decide_eq_true_eq, ne_eq] at this
      refine ⟨1, ?_⟩
      simp only [hl, this.2, ite_false, this.1, ha]
      simp
    · simp at this

/-- What the DC `d` has of a node `n` that reported to it, as the scheduler answers, and what is so. The only
state in which the resource is active is that it runs. -/
def admission (s : Cluster) (d n : NodeId) : Expect.Admission Unit Unit where
  actual _ := if (s.member n).exec.active then some () else none
  recorded _ := if (recordOf (s.member d).records n).status.tellsActive then some () else none
  changed _ := (s.member n).exec.unchanged = false ∨ (recordOf (s.member d).records n).gaveUp ≠ none

/-- Where `recordMatchesB` holds as the scheduler has the DC `d` start or stop something,
`expectRecordMatches` does of each node that has joined and of which the record tells something. -/
theorem recordMatchesB_sound (s : Cluster) (e : Event) (h : recordMatchesB s e = true) (d n : NodeId)
    (he : e.decides d = true) (hd : d < s.members.length) (hn : n < s.members.length)
    (ha : (s.member d).ctl.active n = true) (hj : (s.member d).ctl.phase n = .confirmed)
    (hk : (recordOf (s.member d).records n).status ≠ .unknown) :
    Expect.expectRecordMatches (admission s d n) := by
  intro _ hc
  simp only [admission, not_or, Bool.not_eq_false, Decidable.not_not] at hc ⊢
  simp only [recordMatchesB, List.all_eq_true, List.mem_range] at h
  have := h d hd
  simp only [he, Bool.not_true, Bool.false_or, List.all_eq_true, List.mem_range] at this
  have := this n hn
  simp only [Cluster.reported, ha, hj, hc.1, hc.2] at this
  simp [hk] at this
  rw [this]

/-- The action number `i` of the DC `n` after the step in which its time is up. -/
def required (t : Cluster) (n : NodeId) (i timeout clusterDelay waited : Nat) (answered : Prop) :
    Spec.Controld.Required where
  timeout := timeout
  clusterDelay := clusterDelay
  waited := waited
  answered := answered
  failed := ((t.member n).ctl.te.bind (·.actions[i]?)).any (·.failed) = true

/-- Where `silenceFailsB` holds of the step in which the time for an action is up, and the DC still is the DC
and the transition still runs, `SilenceFails` does of the action. -/
theorem silenceFailsB_sound (e : Event) (t : Cluster) (h : silenceFailsB e t = true) (n : NodeId)
    (i : Nat) (early : Bool) (he : e.action = .timer n (.action i) early)
    (hd : (t.member n).ctl.dc = true) (hg : (t.member n).ctl.graph = .running)
    (timeout clusterDelay waited : Nat) (answered : Prop) :
    Spec.Controld.SilenceFails (required t n i timeout clusterDelay waited answered) := by
  intro _ _
  simp only [silenceFailsB, he, hd, hg, decide_true, Bool.and_self, Bool.not_true, Bool.false_or] at h
  simp only [required]
  cases hx : (t.member n).ctl.te <;> simp_all

/-- What was done with the resource on the node of `o`, up to where `o` begins in the step `e` from `s`: a probe
(`none`) if one has ended, and `o`. -/
def sinceStart (s : Cluster) (e : Event) (o : Order) : Spec.Controld.SinceStart (Option Order) where
  discovery := True
  steps := (if probedBefore s e o.node then [none] else []) ++ [some o]
  probe x := x.all (·.task = .other) = true
  done x _ := x = none

/-- Where `probedFirstB` holds of a step, `ProbedFirst` does up to each operation that begins in it. -/
theorem probedFirstB_sound (s : Cluster) (e : Event) (h : probedFirstB s e = true) (o : Order)
    (ho : o ∈ e.began) : Spec.Controld.ProbedFirst (sinceStart s e o) := by
  intro _ x hx hp
  simp only [probedFirstB, List.all_eq_true] at h
  have := h o ho
  have hxo : x = some o := by
    simp only [sinceStart, List.mem_append, List.mem_singleton] at hx
    rcases hx with hx | hx
    · split at hx
      · simp only [List.mem_singleton] at hx
        subst hx; simp [sinceStart] at hp
      · simp at hx
    · exact hx
  subst hxo
  have ht : o.task ≠ .other := by simpa [sinceStart] using hp
  refine ⟨none, ?_, by simp [sinceStart], rfl⟩
  have hc : probedBefore s e o.node = true := by simpa [ht] using this
  simp [sinceStart, hc]

/-- A start that is ordered while a stop on the node `n` may have failed: with the defaults, with no node
fenced and fencing enabled. A node that crashed after the failure counts as one where the resource stopped. -/
def afterFailedStop (t : Cluster) (n : NodeId) : Spec.Controld.StartAfterFailedStop where
  asDefault := True
  fenced := False
  stopped := (t.member n).exec.stopFailed = false
  lost := False

/-- Where `failedStopHoldsB` holds of a step to `t`, `FailedStopHolds` does of each start ordered in it and each
other node. -/
theorem failedStopHoldsB_sound (e : Event) (t : Cluster) (h : failedStopHoldsB e t = true) (o : Order)
    (ho : o ∈ e.ordered) (hs : o.task = .start) (n : NodeId) (hn : n < t.members.length)
    (hne : n ≠ o.node) : Spec.Controld.FailedStopHolds (afterFailedStop t n) := by
  intro _
  simp only [failedStopHoldsB, List.all_eq_true] at h
  have := h o ho
  simp only [hs, ne_eq, not_true, decide_false, Bool.false_or, List.all_eq_true, List.mem_range] at this
  have := this n hn
  simp only [Bool.or_eq_true, beq_iff_eq, hne, false_or, Bool.not_eq_true'] at this
  exact .inr (.inl this)

/-- A start that the DC `d` with the engine `x` orders in a step to `t`. The model takes a node off the list of
those that were erased as the scheduler ran (`Engine.unsure`) as soon as an operation has ended there that began
after that, so none that is left has been checked. -/
def afterErase (t : Cluster) (d : NodeId) (x : Engine) : Expect.StartAfterErase NodeId where
  erased n := n ∈ x.unsure
  checked _ := False
  gone n := n ∉ t.partOf d

/-- Where `checkedAfterEraseB` holds of a step to `t`, `expectCheckedAfterErase` does of each start that a DC
orders in it. -/
theorem checkedAfterEraseB_sound (e : Event) (t : Cluster) (h : checkedAfterEraseB e t = true) (o : Order)
    (ho : o ∈ e.ordered) (hs : o.task = .start) (d : NodeId) (hd : d < t.members.length)
    (hdc : t.isDc d = true) (x : Engine) (hx : (t.member d).ctl.te = some x)
    (hu : x.uuid = o.name.controller) : Expect.expectCheckedAfterErase (afterErase t d x) := by
  intro n hn
  simp only [checkedAfterEraseB, List.all_eq_true] at h
  have := h o ho
  simp only [hs, ne_eq, not_true, decide_false, Bool.false_or, List.all_eq_true, List.mem_range] at this
  have := this d hd
  simp only [hdc, hx, hu, Bool.not_true, Bool.false_or, Option.all_some, not_true, decide_false,
    List.all_eq_true] at this
  exact .inr (by simpa [afterErase] using this n hn)

/-- What was done on a node `n` since its history was erased, in the CIB of the DC `d` of a part: `able` ends as
the node is parted from another, or its controller dies. A node on which a stop failed is to be fenced. -/
def rechecked (s : Cluster) (part : List NodeId) (d n : NodeId) : Spec.Controld.Rechecked where
  settled := s.settled part = true ∧ s.resource = true
  able := (s.member n).exec.able = true ∧ (recordOf (s.member d).records n).status ≠ .stuck
  rechecked := (s.member n).exec.unchecked = [] ∧
    (recordOf (s.member d).records n).last.any (·.2.isSome) = true

/-- Where `erasedRecheckedB` holds of a part, `ErasedRechecked` does of each of its nodes and each DC of it. -/
theorem erasedRecheckedB_sound (s : Cluster) (part : List NodeId) (h : erasedRecheckedB s part = true)
    (d n : NodeId) (hd : d ∈ s.dcs part) (hn : n ∈ part) :
    Spec.Controld.ErasedRechecked (rechecked s part d n) := by
  intro ⟨hs, hr⟩ ⟨ha, hk⟩
  simp only [erasedRecheckedB, hs, hr, Bool.not_true, Bool.false_or, List.all_eq_true] at h
  have := h d hd n hn
  simpa [rechecked, ha, hk] using this

/-- An operation `o` that begins in the step `e` from `s`, on a node whose history was erased. That the resource
ran well is `Cluster.runsWell`, looked at as the client asked. -/
def erasure (s : Cluster) (e : Event) (o : Order) : Expect.Erasure where
  healthy := (s.member o.node).exec.calm = true
  stopped := o.task = .stop
  otherCause := e.action.disturbs = true

/-- Where `eraseHarmlessB` holds of a step, `expectEraseHarmless` does of each operation that begins in it. -/
theorem eraseHarmlessB_sound (s : Cluster) (e : Event) (h : eraseHarmlessB s e = true) (o : Order)
    (ho : o ∈ e.began) : Expect.expectEraseHarmless (erasure s e o) := by
  intro hh hs
  simp only [erasure] at hh hs ⊢
  simp only [eraseHarmlessB, Bool.or_eq_true, List.all_eq_true] at h
  rcases h with h | h
  · exact h
  · have := h o ho
    simp [hs, hh] at this

/-- The failures that were erased, and those that the CIB of the DC `d` tells: that a DC gave up waiting. -/
def erasedFailures (s : Cluster) (part : List NodeId) (d : NodeId) : Expect.ErasedFailures NodeId Order where
  members := part
  settled := s.settled part = true ∧ s.resource = true
  erased n f := (s.member n).exec.forgiven = some f
  tells n f := (recordOf (s.member d).records n).gaveUp = some f

/-- Where `failureErasedB` holds of a part, `expectFailureErased` does of the CIB of each DC of it. -/
theorem failureErasedB_sound (s : Cluster) (part : List NodeId) (h : failureErasedB s part = true)
    (d : NodeId) (hd : d ∈ s.dcs part) : Expect.expectFailureErased (erasedFailures s part d) := by
  intro ⟨hs, hr⟩ n hn f hf
  simp only [erasedFailures] at hn hf ⊢
  simp only [failureErasedB, hs, hr, Bool.not_true, Bool.false_or, List.all_eq_true] at h
  have := h d hd n hn
  simpa [hf] using this

/-- What the DC `d` of a part knows of a node `n`: whether it is in standby, and the resource. The model has no
resource that is unmanaged or that waits for another one. A node on which a stop failed is to be fenced. -/
def inStandby (s : Cluster) (part : List NodeId) (d n : NodeId) : Spec.Controld.InStandby Unit where
  standby := n ∈ (s.member d).standby
  settled := s.settled part = true ∧ s.resource = true
  mustFence := (recordOf (s.member d).records n).status = .stuck
  active _ := (recordOf (s.member d).records n).status.tellsActive = true
  unmanaged _ := False
  stopFailed _ := False
  held _ := False

/-- Where `standbyEmptyB` holds of a part, `StandbyEmpty` does of each of its nodes and each DC of it. -/
theorem standbyEmptyB_sound (s : Cluster) (part : List NodeId) (h : standbyEmptyB s part = true)
    (d n : NodeId) (hd : d ∈ s.dcs part) (hn : n ∈ part) :
    Spec.Controld.StandbyEmpty (inStandby s part d n) := by
  intro hb ⟨hs, hr⟩ hf _ ha
  simp only [inStandby] at hb hf ha
  simp only [standbyEmptyB, hs, hr, Bool.not_true, Bool.false_or, List.all_eq_true] at h
  have := h d hd n hn
  simp [hb, hf, ha] at this

/-- The nodes of a part that a client had put in standby (`Cluster.asked`), and the resource on them. -/
def standby (s : Cluster) (part : List NodeId) : Expect.Standby NodeId Unit where
  members := part
  settled := s.settled part = true ∧ s.resource = true
  standby n := n ∈ s.asked
  active _ n := (s.member n).exec.active = true
  kept _ n := (s.member n).exec.stopFailed = true

/-- Where `standbyAskedB` holds of a part, `expectStandbyEmpty` does. -/
theorem standbyAskedB_sound (s : Cluster) (part : List NodeId) (h : standbyAskedB s part = true) :
    Expect.expectStandbyEmpty (standby s part) := by
  intro ⟨hs, hr⟩ n hn hb _ ha
  simp only [standby] at hn hb ha ⊢
  simp only [standbyAskedB, hs, hr, Bool.not_true, Bool.false_or, List.all_eq_true] at h
  simpa [hb, ha] using h n hn

/-- A start of a DC with the engine `x`. That the DC knew of the request is not a condition here, as a request that
counts reaches the CIBs of all nodes. For the same reason no run of the model can violate the property. -/
def startOrdered (x : Engine) (o : Order) : Expect.StartOrdered NodeId where
  node := o.node
  standby n := n ∈ x.standby

/-- Where `noStartInStandbyB` holds of a step to `t`, `expectNoStartInStandby` does of each start that a DC
orders in it. -/
theorem noStartInStandbyB_sound (e : Event) (t : Cluster) (h : noStartInStandbyB e t = true) (o : Order)
    (ho : o ∈ e.ordered) (hs : o.task = .start) (d : NodeId) (hd : d < t.members.length)
    (hdc : t.isDc d = true) (x : Engine) (hx : (t.member d).ctl.te = some x)
    (hu : x.uuid = o.name.controller) : Expect.expectNoStartInStandby (startOrdered x o) := by
  intro hn
  simp only [noStartInStandbyB, List.all_eq_true] at h
  have := h o ho
  simp only [hs, ne_eq, not_true, decide_false, Bool.false_or, List.all_eq_true, List.mem_range] at this
  have := this d hd
  simp only [startOrdered] at hn
  simp [hdc, hx, hu, hn] at this

/-! ## Fencing

What the model keeps for these (`Watch`, `Engine.unfenced`) stands for the words of the statements; how it is kept is
part of the model of the cluster, not shown here. -/

/-- A start of the DC `d` with the engine `x`. A node that failed is one that it had to have fenced as the scheduler
made the transition; that a node was never seen is counted under that too. That it was told of the fencing is that the
node has been taken off the list since. -/
def startWithFencing (x : Engine) : Spec.Controld.StartWithFencing NodeId where
  quorumCounts := True
  quorate := True
  failed n := n ∈ x.unfenced
  unknown _ := False
  fenced _ := False

/-- Where `fencedFirstB` holds of a step to `t`, `FencedFirst` does of each start that a DC orders in it, but for what
it says of quorum. -/
theorem fencedFirstB_sound (e : Event) (t : Cluster) (h : fencedFirstB e t = true) (o : Order)
    (ho : o ∈ e.ordered) (d : NodeId) (hd : d < t.members.length) (x : Engine)
    (hx : (t.member d).ctl.te = some x) (hs : t.startOf d o = true) :
    Spec.Controld.FencedFirst (startWithFencing x) := by
  simp only [fencedFirstB, List.all_eq_true, List.mem_range] at h
  have := h o ho d hd
  simp only [hs, hx, Bool.not_true, Bool.false_or, Option.all_some, List.isEmpty_iff] at this
  simp [Spec.Controld.FencedFirst, startWithFencing, this]

/-- A start on a node that the DC `d` orders in a step to `t`, in which the resource may run on other nodes. What was
fenced, or known to have stopped, does not count as one where it may run. -/
def startElsewhere (t : Cluster) (d : NodeId) (o : Order) : Expect.StartElsewhere NodeId where
  asDefault := t.fences.isSome = true
  node := o.node
  mayRun n := n < t.members.length ∧ t.mayRun d n = true
  fenced _ := False
  stopped _ := False

/-- Where `fencedBeforeStartB` holds of a step to `t`, `expectFencedBeforeStart` does of each start that a DC orders in
it. -/
theorem fencedBeforeStartB_sound (e : Event) (t : Cluster) (h : fencedBeforeStartB e t = true) (o : Order)
    (ho : o ∈ e.ordered) (d : NodeId) (hd : d < t.members.length) (hs : t.startOf d o = true) :
    Expect.expectFencedBeforeStart (startElsewhere t d o) := by
  intro hf n hne ⟨hn, hm⟩
  have hf : t.fences.isNone = false := by simpa [startElsewhere, Option.isNone_eq_false_iff] using hf
  simp only [fencedBeforeStartB, hf, Bool.false_or, List.all_eq_true, List.mem_range] at h
  have := h o ho d hd
  simp only [hs, Bool.not_true, Bool.false_or, List.all_eq_true, List.mem_range] at this
  simp [startElsewhere] at hne
  simpa [hne, hm] using this n hn

/-- The DC `d` records in a step from `s` that `p` was fenced, at the moment 1. There is a reason from the moment 0
on. That the node was off since is that it is not on the list of those that were not. The fence device of the model is
honest. -/
def countedFenced (s : Cluster) (d p : NodeId) : Expect.CountedFenced where
  honest := True
  needed := 0
  off t := t = 0 ∧ p ∉ (s.member d).watch.alive
  counted := 1

/-- Where `fencingRealB` holds of a step, `expectFencingReal` does of each node that a DC records as fenced in it. -/
theorem fencingRealB_sound (s : Cluster) (e : Event) (t : Cluster) (h : fencingRealB s e t = true) (d p : NodeId)
    (hp : (d, p) ∈ e.fenced) (hd : t.isDc d = true) : Expect.expectFencingReal (countedFenced s d p) := by
  intro _
  simp only [fencingRealB, List.all_eq_true] at h
  have := h _ hp
  exact ⟨0, Nat.le_refl _, Nat.zero_le _, rfl, by simpa [hd] using this⟩

/-- The fence device turns off the node `p`, of the request number `i`, in a step from `s`. -/
def turnedOff (s : Cluster) (i : Nat) (p : NodeId) : Expect.TurnedOff where
  well := ∃ d ∈ s.withFencer i, s.isWell d p = true
  wanted := (s.requestsOf i p).any (·.order.isNone) = true

/-- Where `fencedForCauseB` holds of a step in which a node is turned off, `expectFencedForCause` does of that. -/
theorem fencedForCauseB_sound (s : Cluster) (e : Event) (h : fencedForCauseB s e = true) (i : Nat) (p : NodeId)
    (late : Bool) (he : e.action = .fenceOff i p late) : Expect.expectFencedForCause (turnedOff s i p) := by
  intro ⟨d, hd, hw⟩
  simp only [fencedForCauseB, he, Bool.or_eq_true, List.all_eq_true] at h
  rcases h with h | h
  · exact h
  · simpa [hw] using h d hd

/-- The node `p` is turned off again in a step from `s`, for the request number `i`: it booted at the moment 1, and the
latest reason arose after that, unless none is known to have. -/
def fencedTwice (s : Cluster) (i : Nat) (p : NodeId) : Expect.FencedTwice where
  told := ∃ f ∈ s.requestsOf i p, f.knew = true
  booted := 1
  arose := if (s.member p).watch.rested && !(s.requestsOf i p).any (·.order.isNone) then 0 else 1

/-- Where `fencedOnceB` holds of a step in which a node is turned off, `expectFencedOnce` does of that. -/
theorem fencedOnceB_sound (s : Cluster) (e : Event) (h : fencedOnceB s e = true) (i : Nat) (p : NodeId)
    (late : Bool) (he : e.action = .fenceOff i p late) : Expect.expectFencedOnce (fencedTwice s i p) := by
  intro ⟨f, hf, hk⟩
  simp only [fencedOnceB, he, Bool.or_eq_true, Bool.not_eq_true', List.all_eq_true] at h
  rcases h with (h | h) | h
  · simp [fencedTwice, h]
  · simp only [fencedTwice, h, Bool.not_true, Bool.and_false, Bool.false_eq_true, ite_false, Nat.le_refl]
  · simp [h f hf] at hk

/-- The DC `d` records in a step from `s` to `t` that `p` was fenced. The places are what the DC itself knows (`true`)
and its CIB (`false`). That nothing else changed, and that the node did not leave meanwhile, is so as it is one step. -/
def fencedNews (s t : Cluster) (d p : NodeId) : Expect.FencedNews Bool Unit Record where
  back := s.isBack d p = true
  left := False
  joinedBefore k := if k then (s.member d).ctl.phase p = .confirmed else
    ((s.member d).states[p]?.join.any (·.joined)) = true
  joinedAfter k := if k then (t.member d).ctl.phase p = .confirmed else
    ((t.member d).states[p]?.join.any (·.joined)) = true
  before _ := recordOf (s.member d).records p
  after _ := recordOf (t.member d).records p
  changed _ := False

/-- Where `lateNewsHarmlessB` holds of a step, `expectLateNewsHarmless` does of each node that a DC records as fenced in
it. -/
theorem lateNewsHarmlessB_sound (s : Cluster) (e : Event) (t : Cluster) (h : lateNewsHarmlessB s e t = true)
    (d p : NodeId) (hp : (d, p) ∈ e.fenced) (hd : t.isDc d = true) :
    Expect.expectLateNewsHarmless (fencedNews s t d p) := by
  intro hb _
  simp only [lateNewsHarmlessB, List.all_eq_true] at h
  have := h _ hp
  simp only [fencedNews] at hb
  simp only [hd, hb, Bool.not_true, Bool.false_or, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at this
  obtain ⟨⟨h1, h2⟩, h3⟩ := this
  refine ⟨fun k hk => ?_, fun _ _ => by simpa [fencedNews] using h3⟩
  cases k <;> simp_all [fencedNews]

/-- What is seen of the removal as the client on node `n` is told that it succeeded (`purge`), which leads to `t`. That
the node was stopped and out of Corosync's configuration holds in every state of the model that has a removal. -/
def toldRemoved (t : Cluster) (n : NodeId) (r : Removal) : Spec.Controld.NodeRemoved where
  due := r.told = true
  configured := r.node ∈ (t.member n).nodes
  cached := False

/-- Where `removedConfiguredB` holds of a step in which the client is told, `RemovedGone` does of the CIB. -/
theorem removedConfiguredB_sound (e : Event) (t : Cluster) (n : NodeId) (ok : Bool) (r : Removal)
    (h : removedConfiguredB e t = true) (he : e.action = .purge n ok) (hr : t.removal = some r) :
    Spec.Controld.RemovedGone (toldRemoved t n r) := by
  intro _
  simpa [removedConfiguredB, he, hr, toldRemoved] using h

/-- What is seen of the removal once no message about it is left, by the controllers `r.reach`: those of the part in
which the client asked, but for nodes that were parted from it or went down since. -/
def handledRemoved (s : Cluster) (r : Removal) : Spec.Controld.NodeRemoved where
  due := r.told = true ∧ s.forgetting = false
  configured := False
  cached := ∃ n ∈ r.reach, s.knows n r.node = true

/-- Where `removedCachedB` holds of a state, `RemovedGone` does of what the controllers know. -/
theorem removedCachedB_sound (s : Cluster) (r : Removal) (h : removedCachedB s = true)
    (hr : s.removal = some r) : Spec.Controld.RemovedGone (handledRemoved s r) := by
  intro ⟨ht, hf⟩
  simp only [removedCachedB, hr, Option.all_some, ht, hf, Bool.not_true, Bool.false_or, List.all_eq_true] at h
  refine ⟨id, fun ⟨n, hn, hk⟩ => ?_⟩
  have := h n hn
  simp [hk] at this

/-- The nodes of a part and the node that a client removed. The part counts as settled only when no nodes are parted. -/
def removed (s : Cluster) (part : List NodeId) : Expect.Removed NodeId where
  members := part
  settled := s.settled part = true ∧ s.parts.length = 1
  removed p := ∃ r, s.removal = some r ∧ r.told = true ∧ p = r.node
  takes n p := s.knows n p = true
  recorded n p := p ∈ (s.member n).nodes

/-- Where `removedOutB` holds of a part, `expectRemovedStaysOut` does. -/
theorem removedOutB_sound (s : Cluster) (part : List NodeId) (h : removedOutB s part = true) :
    Expect.expectRemovedStaysOut (removed s part) := by
  intro ⟨hs, hl⟩ p ⟨r, hr, ht, hp⟩ n hn
  subst hp
  simp only [removed] at hn ⊢
  simp only [removedOutB, hs, hl, hr, ne_eq, not_true, decide_false, Option.all_some, ht, Bool.not_true, Bool.false_or, List.all_eq_true] at h
  simpa using h n hn

/-- A fair run that is followed until no transition runs is a run of the model. -/
theorem fairUntilOver_runs (a : Bool) : ∀ (fuel : Nat) (s : Cluster), Runs s (fairUntilOver a fuel s)
  | 0, s => .refl s
  | fuel + 1, s => by
    unfold fairUntilOver
    split
    · exact .refl s
    · split
      · rename_i t h
        obtain ⟨e, he⟩ := fairStep_next a _ s t h
        exact .step e he (fairUntilOver_runs a fuel t)
      · exact .refl s

/-- Where `transitionEndsB` holds of a state, a run of the model leads from it to one in which no transition
runs. -/
theorem transitionEndsB_sound (s : Cluster) (h : transitionEndsB s = true) :
    ∃ t, Runs s t ∧ t.inTransition = false := by
  simp only [transitionEndsB, List.all_eq_true] at h
  exact ⟨_, fairUntilOver_runs false _ s, by simpa using h false (by simp)⟩

/-! ## The executor -/

/-- The operation that is carried out ends, whether its resource was dropped (`Kind.looseEnds`) or not
(`Kind.operationEnds`). -/
def endFirst (e : Exec) : Exec × Option Done × List Order := if e.loose.isEmpty then e.pop else e.popLoose

/-- What the executor `e` shows as it gets the operation `new`, or, without one, as one ends. -/
def seenInTurn (e : Exec) (new : Option Order) : Design.InTurn Order :=
  { held := e.held, given := new, mayEnd := (endFirst e).2.1.toList.map (·.order),
    begins := match new with
      | some o => (e.push o).2
      | none => (endFirst e).2.2,
    left := match new with
      | some o => (e.push o).1.held
      | none => (endFirst e).1.held }

theorem design_inTurn (e : Exec) (new : Option Order) : Design.designInTurn (seenInTurn e new) := by
  obtain ⟨queue, loose⟩ := e
  refine ⟨?_, ?_, ?_⟩
  · rcases loose with _ | ⟨a, l⟩ <;> rcases queue with _ | ⟨c, q⟩ <;> rfl
  · cases new with
    | some o => rcases loose with _ | ⟨a, l⟩ <;> rcases queue with _ | ⟨c, q⟩ <;> rfl
    | none => rcases loose with _ | ⟨a, _ | ⟨b, l⟩⟩ <;> rcases queue with _ | ⟨c, _ | ⟨d, q⟩⟩ <;> rfl
  · cases new with
    | some o =>
      rcases loose with _ | ⟨a, l⟩ <;> rcases queue with _ | ⟨c, q⟩ <;>
        simp [seenInTurn, Exec.held, Exec.push, Exec.beginNext]
    | none => rcases loose with _ | ⟨a, _ | ⟨b, l⟩⟩ <;> rcases queue with _ | ⟨c, _ | ⟨d, q⟩⟩ <;> rfl

/-- A stop that is ordered after the history was erased waits for the start that was under way, and begins as
that ends; if the history is erased once more meanwhile, it still does. -/
theorem can_wait_after_erase :
    let start : Order := ⟨.start, 1, ⟨1, 1, 0⟩, ⟨1, 1⟩⟩
    let stop : Order := ⟨.stop, 1, ⟨1, 2, 0⟩, ⟨1, 1⟩⟩
    let (e, first) := ({} : Exec).push start
    let (e, then_) := e.unregister.push stop
    first = [start] ∧ then_ = [] ∧ (endFirst e).2.2 = [stop] ∧ (endFirst e.unregister).2.2 = [stop] := by
  decide +kernel

end PcmkVerif.Proofs.Controld
