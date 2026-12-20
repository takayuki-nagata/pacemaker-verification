-- SPDX-License-Identifier: GPL-2.0-or-later
import PcmkVerif.Model.Validate
import PcmkVerif.Model.Attrd.Trace
import PcmkVerif.Model.Cib.Trace

/-!
# The replay of a witness is sound

`checkWitness` accepts a witness only if the system has a run from the start that the
monitor accepts (`Accepted`): every transition is one of the system's (`Validator.next`),
the monitor allows it, and the monitor is done at the end. For the attribute manager, the
system is the cluster within the trace's bounds (`Attrd.next`), so an accepted trace is one
that a run of the model makes, as the monitor (`Attrd.validator`) reads the trace; likewise
for the CIB managers (`Cib.next`, `Cib.validator`).
-/

namespace PcmkVerif.Proofs.Validate

open PcmkVerif.Model.Validate

/-- The system has a run from state `s` with configuration `c` that the monitor accepts:
each move is a transition of the system that the monitor allows, or a skip it offers, and
the monitor is done at the end. -/
inductive Accepted {S K E C : Type} (v : Validator S K E C) : S → C → Prop
  | done {s c} : v.done c s = true → Accepted v s c
  | step {s c e t c'} : (e, t) ∈ v.next s → v.step c s e t = some c' → Accepted v t c' →
      Accepted v s c
  | skip {s c c'} : c' ∈ v.skip c s → Accepted v s c' → Accepted v s c

/-- A witness that the replay accepts is a run that the monitor accepts, if what `enabled`
accepts are kinds of the system. -/
theorem checkWitness_sound {S K E C : Type} (v : Validator S K E C)
    (he : ∀ s k, v.enabled s k = true → k ∈ v.kinds s) :
    ∀ (w : List (Move K)) (s : S) (c : C), checkWitness v s c w = true → Accepted v s c
  | [], s, c, h => .done (by simpa [checkWitness] using h)
  | .step k i :: w, s, c, h => by
    simp only [checkWitness] at h
    split at h
    · rename_i hk
      split at h
      · rename_i e t hi
        split at h
        · rename_i c' hc
          refine .step ?_ hc (checkWitness_sound v he w t c' h)
          exact List.mem_flatMap.mpr ⟨k, he s k hk, List.mem_of_getElem? hi⟩
        · exact absurd h (by simp)
      · exact absurd h (by simp)
    · exact absurd h (by simp)
  | .skip i :: w, s, c, h => by
    simp only [checkWitness] at h
    split at h
    · rename_i c' hi
      exact .skip (List.mem_of_getElem? hi) (checkWitness_sound v he w s c' h)
    · exact absurd h (by simp)

end PcmkVerif.Proofs.Validate

namespace PcmkVerif.Proofs.Attrd

open PcmkVerif.Model.Validate PcmkVerif.Model.Attrd PcmkVerif.Proofs.Validate

/-- The transitions the validator of a trace replays are those of the cluster within the
trace's bounds. -/
theorem validator_next (tr : Trace) (s : State) : (validator tr).next s = next tr.bounds s := by
  simp [Validator.next, validator, validatorWith, next, nextRaw, List.map_flatMap]

/-- Every kind that `enabled` accepts is one of the cluster's. -/
theorem enabled_mem (b : Bounds) (s : State) (k : Kind) (h : enabled b s k = true) :
    k ∈ kinds b s := by
  have client : k ∈ clientKinds b s → k ∈ kinds b s := by
    intro hc
    simp only [kinds, kindsWith, List.mem_append]
    simp [hc]
  have other : k ∈ kindsWith [] b s → k ∈ kinds b s := by
    simp only [kinds, kindsWith, List.mem_append, List.not_mem_nil, or_false]
    intro h
    simp only [or_assoc] at h ⊢
    rcases h with h | h | h
    · exact .inl h
    · exact .inr (.inl h)
    · exact .inr (.inr (.inr h))
  have wait (w : Option SyncPoint) : w ∈ [none, some .local, some .cluster] := by
    rcases w with _ | _ | _ <;> simp
  have attr (a n : Nat) (h1 : 1 ≤ a) (h2 : a ≤ n) : ∃ x, x < n ∧ x + 1 = a :=
    ⟨a - 1, by omega, by omega⟩
  cases k with
  | update n a o v w =>
    simp only [enabled, clientTarget, Bool.and_eq_true, bne_iff_ne, ne_eq, decide_eq_true_eq,
      List.contains_iff_mem] at h
    obtain ⟨⟨hb, ⟨⟨⟨hn, hr⟩, h1⟩, h2⟩, hh⟩, hv⟩ := h
    obtain ⟨x, hx, rfl⟩ := attr a b.attrs h1 h2
    refine client (List.mem_append_left _ (List.mem_append_left _ ?_))
    simp only [hb, ite_false, List.mem_flatMap, List.mem_map, List.mem_filter, List.mem_range]
    exact ⟨n, ⟨hn, hr⟩, x, hx, o, hh, v, hv, w, wait w, rfl⟩
  | updateBoth n a o v d w =>
    simp only [enabled, clientTarget, Bool.and_eq_true, bne_iff_ne, ne_eq, decide_eq_true_eq,
      List.contains_iff_mem] at h
    obtain ⟨⟨⟨hb, ⟨⟨⟨hn, hr⟩, h1⟩, h2⟩, hh⟩, hv⟩, hd⟩ := h
    obtain ⟨x, hx, rfl⟩ := attr a b.attrs h1 h2
    refine client (List.mem_append_left _ (List.mem_append_right _ ?_))
    simp only [hb, ite_false, List.mem_flatMap, List.mem_map, List.mem_filter, List.mem_range]
    exact ⟨n, ⟨hn, hr⟩, x, hx, o, hh, v, hv, d, hd, w, wait w, rfl⟩
  | updateDelay n a o d w =>
    simp only [enabled, clientTarget, Bool.and_eq_true, bne_iff_ne, ne_eq, decide_eq_true_eq,
      List.contains_iff_mem] at h
    obtain ⟨⟨hb, ⟨⟨⟨hn, hr⟩, h1⟩, h2⟩, hh⟩, hd⟩ := h
    obtain ⟨x, hx, rfl⟩ := attr a b.attrs h1 h2
    refine client (List.mem_append_right _ ?_)
    simp only [hb, ite_false, List.mem_flatMap, List.mem_map, List.mem_filter, List.mem_range]
    exact ⟨n, ⟨hn, hr⟩, x, hx, o, hh, d, hd, w, wait w, rfl⟩
  | _ => exact other (of_decide_eq_true h)

/-- A trace the replay accepts with a witness is made by a run of the model from every node
down, within the trace's bounds: each move is a transition of `next tr.bounds` (by
`validator_next`) whose observations the monitor consumed in order, or a query it checked,
and at the end the whole trace is consumed. -/
theorem checkWitness_accepts (tr : Trace) (w : List (Move Kind))
    (h : checkWitness (validator tr) tr.start.1 tr.start.2 w = true) :
    Accepted (validator tr) tr.start.1 tr.start.2 :=
  checkWitness_sound (validator tr) (enabled_mem tr.bounds) w _ _ h

end PcmkVerif.Proofs.Attrd

namespace PcmkVerif.Proofs.Cib

open PcmkVerif.Model.Validate PcmkVerif.Model.Cib PcmkVerif.Proofs.Validate

/-- The transitions the validator of a trace of the CIB managers replays are those of the
cluster within the trace's bounds. -/
theorem validator_next (tr : Trace) (s : State) : (validator tr).next s = next tr.bounds s := rfl

/-- Every kind that `enabled` accepts is one of the cluster's. -/
theorem enabled_mem (b : Bounds) (s : State) (k : Kind) (h : enabled b s k = true) :
    k ∈ kinds b s := of_decide_eq_true h

/-- A trace of the CIB managers that the replay accepts with a witness is made by a run of the
model from every node down with an empty CIB, within the trace's bounds: each move is a
transition of `next tr.bounds` (by `validator_next`) whose observations the monitor consumed
in order, and at the end the whole trace is consumed. -/
theorem checkWitness_accepts (tr : Trace) (w : List (Move Kind))
    (h : checkWitness (validator tr) tr.start.1 tr.start.2 w = true) :
    Accepted (validator tr) tr.start.1 tr.start.2 :=
  checkWitness_sound (validator tr) (enabled_mem tr.bounds) w _ _ h

end PcmkVerif.Proofs.Cib
