-- SPDX-License-Identifier: GPL-2.0-or-later
import PcmkVerif.Model.Validate
import PcmkVerif.Model.Attrd.Trace
import PcmkVerif.Model.Cib.Trace
import PcmkVerif.Proofs.Cib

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

/-- What is left of a sequence at a position is the sequence without what comes before it. -/
theorem suffixes_eq_drop {O : Type} : ∀ (l : List O) (p : Nat), (suffixes l)[p]?.getD [] = l.drop p
  | [], 0 => rfl
  | [], _ + 1 => by simp [suffixes]
  | _ :: _, 0 => rfl
  | _ :: os, p + 1 => by simpa [suffixes] using suffixes_eq_drop os p

/-- What the monitors look up of a trace is what is left of its sequences. -/
theorem rest_eq_drop {O : Type} (seqs : List (List O)) (j p : Nat) :
    rest (allSuffixes seqs) j p = (seqs.getD j []).drop p := by
  cases h : seqs[j]? with
  | none => simp [rest, allSuffixes, h]
  | some l => simp [rest, allSuffixes, h, suffixes_eq_drop]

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

/-- The enabled requests of the daemons are those that `daemonEnabled` accepts. -/
theorem mem_daemonKinds (b : Bounds) (s : State) (k : Kind) :
    k ∈ daemonKinds b s ↔ ∃ n i, k = .daemon n i ∧ daemonEnabled b s n i = true := by
  simp only [daemonKinds, nodeIds, List.mem_flatMap, List.mem_filter, List.mem_range, List.mem_map,
    List.mem_filterMap, List.mem_zipIdx_iff_getElem?, Option.map_eq_some_iff, Prod.exists,
    daemonEnabled, Bool.and_eq_true, decide_eq_true_eq]
  constructor
  · rintro ⟨n, ⟨hn, hr⟩, i, ⟨r, j, hj, x, rfl, rfl⟩, rfl⟩
    exact ⟨n, j, rfl, ⟨hn, hr⟩, by simp [hj]⟩
  · rintro ⟨n, i, rfl, ⟨hn, hr⟩, hi⟩
    cases h : s.budget.daemon[i]? with
    | none => simp [h] at hi
    | some r =>
      cases r with
      | none => simp [h] at hi
      | some x => exact ⟨n, ⟨hn, hr⟩, i, ⟨some x, i, h, x, rfl, rfl⟩, rfl⟩

/-- `enabled` accepts exactly the kinds of the cluster. -/
theorem enabled_iff (b : Bounds) (s : State) (k : Kind) :
    enabled b s k = true ↔ k ∈ kinds b s := by
  rw [kinds, mem_kindsWith, mem_daemonKinds]
  cases k with
  | daemon n i =>
    have : Kind.daemon n i ∉ kindsWith [] b s := by
      have hi : ∀ (c : Prop) [Decidable c] (l m : List Kind),
          (Kind.daemon n i ∈ if c then l else m) ↔
            if c then Kind.daemon n i ∈ l else Kind.daemon n i ∈ m := by
        intro c _ l m; split <;> rfl
      simp only [kindsWith, List.mem_append, List.mem_flatMap, List.mem_map, List.mem_filter, hi,
        List.mem_cons, List.not_mem_nil, reduceCtorEq, and_false, exists_false, or_false, ite_self,
        false_or, not_exists, not_and]
      intro x _
      split
      · split <;> simp
      · simp
    simp only [this, or_false]
    exact ⟨fun h => ⟨n, i, rfl, h⟩, fun ⟨_, _, e, h⟩ => by cases e; exact h⟩
  | _ => simp [enabled]

/-- An observation that the comparison takes for the forwarding of a request is one. -/
theorem eq_forwarded {i : Nat} : ∀ {o : Obs Nat}, (o == .forwarded i) = true → o = .forwarded i
  | .forwarded _, h => congrArg Obs.forwarded (of_decide_eq_true h)
  | .applied .., h | .failed .., h | .replaced .., h | .notApplied .., h | .setDc _, h
  | .answered _, h | .offered .., h | .finalized .., h | .wrote _, h | .demoted, h
  | .syncFailed _, h | .digested .., h | .differs .., h | .partition _, h | .merge _, h
  | .crash _, h | .boot _, h => (Bool.false_ne_true h).elim

/-- The search tries exactly the kinds of the cluster that `worth` lets pass, though it does not list
the daemons' requests to find them. (That the monitor refuses every other kind is not proved here.) -/
theorem mem_guide (tr : Trace) (c : Config) (s : State) (k : Kind) :
    k ∈ (validator tr).guide c s ↔
      k ∈ kinds tr.bounds s ∧ worth (c.heads tr) tr.nodes s k = true := by
  simp only [validator, validatorWith, List.mem_filter, kinds]
  rw [mem_kindsWith, mem_kindsWith (daemonKinds _ _), mem_daemonKinds]
  refine and_congr_left fun hw => or_congr_left ?_
  simp only [daemonsNext, nodeIds, List.mem_filterMap, List.mem_range]
  constructor
  · rintro ⟨n, _, h⟩
    split at h
    · split at h
      · rename_i i _ he
        exact ⟨n, i, by simpa using h.symm, he⟩
      · simp at h
    · simp at h
  · rintro ⟨n, i, rfl, he⟩
    have hn : n < tr.bounds.nodes := by
      simp only [daemonEnabled, Bool.and_eq_true, decide_eq_true_eq] at he
      exact he.1.1
    refine ⟨n, hn, ?_⟩
    simp only [worth, Option.any_eq_true] at hw
    obtain ⟨o, ho, hf⟩ := hw
    have := eq_forwarded hf
    rw [ho]
    simp [this, he]

/-- A trace of the CIB managers that the replay accepts with a witness is made by a run of the
model from every node down with an empty CIB, within the trace's bounds: each move is a
transition of `next tr.bounds` (by `validator_next`) whose observations the monitor consumed
in order, and at the end the whole trace is consumed. -/
theorem checkWitness_accepts (tr : Trace) (w : List (Move Kind))
    (h : checkWitness (validator tr) tr.start.1 tr.start.2 w = true) :
    Accepted (validator tr) tr.start.1 tr.start.2 :=
  checkWitness_sound (validator tr) (fun s k => (enabled_iff tr.bounds s k).mp) w _ _ h

end PcmkVerif.Proofs.Cib
