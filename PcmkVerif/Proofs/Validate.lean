-- SPDX-License-Identifier: GPL-2.0-or-later
import PcmkVerif.Model.Validate
import PcmkVerif.Model.Attrd.Trace

/-!
# The replay of a witness is sound

`checkWitness` accepts a witness only if the system has a run from the start that the
monitor accepts (`Accepted`): every transition is one of the system's (`Validator.next`),
the monitor allows it, and the monitor is done at the end. For the attribute manager, the
system is the cluster within the trace's bounds (`Attrd.next`), so an accepted trace is one
that a run of the model makes, as the monitor (`Attrd.validator`) reads the trace.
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

/-- A witness that the replay accepts is a run that the monitor accepts. -/
theorem checkWitness_sound {S K E C : Type} [DecidableEq K] (v : Validator S K E C) :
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
          refine .step ?_ hc (checkWitness_sound v w t c' h)
          exact List.mem_flatMap.mpr ⟨k, hk, List.mem_of_getElem? hi⟩
        · exact absurd h (by simp)
      · exact absurd h (by simp)
    · exact absurd h (by simp)
  | .skip i :: w, s, c, h => by
    simp only [checkWitness] at h
    split at h
    · rename_i c' hi
      exact .skip (List.mem_of_getElem? hi) (checkWitness_sound v w s c' h)
    · exact absurd h (by simp)

end PcmkVerif.Proofs.Validate

namespace PcmkVerif.Proofs.Attrd

open PcmkVerif.Model.Validate PcmkVerif.Model.Attrd PcmkVerif.Proofs.Validate

/-- The transitions the validator of a trace replays are those of the cluster within the
trace's bounds. -/
theorem validator_next (tr : Trace) (s : State) : (validator tr).next s = next tr.bounds s := by
  simp [Validator.next, validator, validatorWith, next, nextRaw, List.map_flatMap]

/-- A trace the replay accepts with a witness is made by a run of the model from every node
down, within the trace's bounds: each move is a transition of `next tr.bounds` (by
`validator_next`) whose observations the monitor consumed in order, or a query it checked,
and at the end the whole trace is consumed. -/
theorem checkWitness_accepts (tr : Trace) (w : List (Move Kind))
    (h : checkWitness (validator tr) tr.start.1 tr.start.2 w = true) :
    Accepted (validator tr) tr.start.1 tr.start.2 :=
  checkWitness_sound (validator tr) w _ _ h

end PcmkVerif.Proofs.Attrd
