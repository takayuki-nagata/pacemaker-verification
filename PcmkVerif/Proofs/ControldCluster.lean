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
settle, not that every fair run does.

That a property holds in every state is a matter of the explorations: nothing here proves it.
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
  exact ⟨by simpa using h.1 n hn, by simpa using h.2 n hn⟩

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
  simp only [Cluster.quiet, List.all_eq_true] at h
  have hb := h n hn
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
  have hwork : ∀ k, k ∈ s.parts.flatten.flatMap (fun n => (s.member n).work n) → k ∈ kinds s := by
    intro k hk
    simp only [kinds, List.mem_append]
    simp [hk]
  have hall : ∀ k, k ∈ (if a then
      (s.parts.flatten.flatMap fun n => (s.member n).work n).filter Kind.isAnswer ++
        s.parts.flatten.flatMap fun n => (s.member n).work n
      else s.parts.flatten.flatMap fun n => (s.member n).work n) → k ∈ kinds s := by
    intro k hk
    cases a
    · exact hwork k hk
    · rcases List.mem_append.1 hk with hk | hk
      · exact hwork k (List.mem_filter.1 hk).1
      · exact hwork k hk
  revert hk hall
  generalize (if a then
      (s.parts.flatten.flatMap fun n => (s.member n).work n).filter Kind.isAnswer ++
        s.parts.flatten.flatMap fun n => (s.member n).work n
      else s.parts.flatten.flatMap fun n => (s.member n).work n) = work
  intro hk hall
  split at hk
  · -- a timer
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
    simp only [kinds, List.mem_append]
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

end PcmkVerif.Proofs.Controld
