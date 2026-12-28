-- SPDX-License-Identifier: GPL-2.0-or-later
import PcmkVerif.Model.Validate
import PcmkVerif.Model.Attrd.Trace
import PcmkVerif.Model.Cib.Trace
import PcmkVerif.Proofs.Cib

/-!
# The replay of a witness is sound, and so is a rejection if the guide is complete

`checkWitness` accepts a witness only if the system has a run from the start that the
monitor accepts (`Accepted`): every transition is one of the system's (`Validator.next`),
the monitor allows it, and the monitor is done at the end. For the attribute manager, the
system is the cluster within the trace's bounds (`Attrd.next`), so an accepted trace is one
that a run of the model makes, as the monitor (`Attrd.validator`) reads the trace; likewise
for the CIB managers (`Cib.next`, `Cib.validator`).

`search` rejects only when there is no such run (`search_rejected`), if the validator's guide names
every kind of event that the monitor allows (`GuideComplete`). For the attribute manager,
`PcmkVerif.Proofs.AttrdTrace` proves that; for the CIB it is only tested.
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

/-- What is left of sequence `j`, without the index. -/
theorem positions_rest {O : Type} (seqs : List (List O)) (c : Positions) (j : Nat) :
    c.rest (allSuffixes seqs) j = (seqs.getD j []).drop (c.pos.getD j 0) := rest_eq_drop _ _ _

/-- A move of the monitor on sequence `j` leaves less there and as much elsewhere. -/
theorem rest_modify {O : Type} {seqs : List (List O)} {c c' : Positions} {j k : Nat}
    (h : c'.pos = c.pos.modify j (· + k)) (i : Nat) :
    ∃ d, c'.rest (allSuffixes seqs) i = (c.rest (allSuffixes seqs) i).drop d ∧
      (i = j → j < c.pos.length → d = k) := by
  simp only [positions_rest, List.drop_drop, h, List.getD_eq_getElem?_getD, List.getElem?_modify]
  by_cases hi : j = i
  · subst hi
    by_cases hl : j < c.pos.length
    · exact ⟨k, by simp [hl], fun _ _ => rfl⟩
    · exact ⟨0, by simp [hl], fun _ h => absurd h hl⟩
  · exact ⟨0, by simp [hi], fun h => absurd h.symm hi⟩

/-- What the monitor sees next is in the trace. -/
theorem head_mem {O : Type} {seqs : List (List O)} {c : Positions} {j : Nat} {o : O}
    (h : c.head (allSuffixes seqs) j = some o) : o ∈ seqs.flatten := by
  have h := List.mem_of_head? h
  rw [positions_rest] at h
  have h := List.mem_of_mem_drop h
  simp only [List.getD_eq_getElem?_getD] at h
  cases hs : seqs[j]? with
  | none => simp [hs] at h
  | some l => exact List.mem_flatten.mpr ⟨l, List.mem_of_getElem? hs, by simpa [hs] using h⟩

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

/-!
## A rejection

When the search rejects, no run of the system is one that the monitor accepts (`search_rejected`), if
the guide names every kind of event that the monitor allows. That the search saw every configuration
it can reach needs that the sets it keeps tell configurations apart as equality does, whatever the
hash leaves out: the instances at the end of this file say so of the two models.
-/

/-- Inserting an element keeps the others. -/
theorem mem_insertBy {X : Type} (key : X → Nat) (x z : X) :
    ∀ l : List X, z ∈ insertBy key x l ↔ z = x ∨ z ∈ l
  | [] => by simp [insertBy]
  | y :: ys => by
    simp only [insertBy]
    split
    · simp
    · simp only [List.mem_cons, mem_insertBy key x z ys, or_left_comm]

/-- Inserting an element keeps the others. -/
theorem mem_insertByPair {X : Type} (key : X → Nat × Nat) (x z : X) :
    ∀ l : List X, z ∈ insertByPair key x l ↔ z = x ∨ z ∈ l
  | [] => by simp [insertByPair]
  | y :: ys => by
    simp only [insertByPair]
    split
    · simp
    · simp only [List.mem_cons, mem_insertByPair key x z ys, or_left_comm]

/-- Inserting one by one keeps the elements. -/
theorem mem_foldl_insert {X : Type} (ins : X → List X → List X)
    (h : ∀ x z l, z ∈ ins x l ↔ z = x ∨ z ∈ l) (z : X) :
    ∀ ms acc : List X, z ∈ ms.foldl (fun acc m => ins m acc) acc ↔ z ∈ ms ∨ z ∈ acc
  | [], acc => by simp
  | m :: ms, acc => by
    simp only [List.foldl_cons, mem_foldl_insert ins h z ms, h, List.mem_cons, or_assoc, or_left_comm]

/-- The search tries every move, whatever the order. -/
theorem mem_orderedSuccessors {S K E C : Type} (v : Validator S K E C) (x : S × C)
    (z : Move K × (S × C) × Nat × Nat) : z ∈ orderedSuccessors v x ↔ z ∈ rankedSuccessors v x := by
  simp only [orderedSuccessors, List.mem_reverse]
  rw [mem_foldl_insert _ (fun x z l => mem_insertBy _ x z l),
    mem_foldl_insert _ (fun x z l => mem_insertByPair _ x z l)]
  simp

/-- One configuration leads to another by a transition of a kind that the guide names, or a skip. -/
def Leads {S K E C : Type} (v : Validator S K E C) (x y : S × C) : Prop :=
  ∃ z ∈ rankedSuccessors v x, z.2.1 = y

/-- A skip that the monitor offers is one that the search tries. -/
theorem leads_skip {S K E C : Type} {v : Validator S K E C} {s : S} {c c' : C}
    (h : c' ∈ v.skip c s) : Leads v (s, c) (s, c') := by
  obtain ⟨i, hi, hget⟩ := List.getElem_of_mem h
  refine ⟨(.skip i, (s, c'), 1, 0), ?_, rfl⟩
  simp only [rankedSuccessors, List.mem_append, List.mem_map]
  exact .inl ⟨(c', i), List.mem_zipIdx_iff_getElem?.mpr (by simp [hi, hget]), rfl⟩

/-- A transition that the monitor allows, of a kind that the guide names, is one that the search tries. -/
theorem leads_step {S K E C : Type} {v : Validator S K E C} {s t : S} {c c' : C} {k : K} {e : E}
    (hk : k ∈ v.guide c s) (hg : (e, t) ∈ v.gen s k) (hc : v.step c s e t = some c') :
    Leads v (s, c) (t, c') := by
  obtain ⟨i, hi, hget⟩ := List.getElem_of_mem hg
  refine ⟨(.step k i, (t, c'), v.turn c s e t, v.rank c s e t), ?_, rfl⟩
  simp only [rankedSuccessors, List.mem_append, List.mem_flatMap, List.mem_filterMap]
  exact .inr ⟨k, hk, ((e, t), i), List.mem_zipIdx_iff_getElem?.mpr (by simp [hi, hget]), by simp [hc]⟩

section
variable {S K E C : Type} [BEq S] [Hashable S] [BEq C] [Hashable C] [LawfulBEq S] [LawfulBEq C]

omit [LawfulBEq S] [LawfulBEq C] in
/-- The search does not reject while it adds what the moves of a configuration lead to. -/
theorem addMoves_error (v : Validator S K E C) (max : Nat) (x : S × C) (f : S × C) (n : Nat) :
    ∀ (ms : List (Move K × (S × C) × Nat × Nat)) (parent : Parents S K C) (furthest : S × C)
      (fresh : List (S × C)), addMoves v max x ms parent furthest fresh ≠ .error (.rejected f n)
  | [], _, _, _ => by simp [addMoves]
  | (m, y, r) :: ms, parent, furthest, fresh => by
    simp only [addMoves]
    split
    · exact addMoves_error v max x f n ms _ _ _
    · split
      · simp
      · split
        · simp
        · exact addMoves_error v max x f n ms _ _ _

/-- When the search goes on after the moves `ms`, it has seen what they lead to besides what it had
seen before; the new ones are those it still has to expand, and the monitor is done at none. -/
theorem addMoves_ok (v : Validator S K E C) (max : Nat) (x : S × C) :
    ∀ (ms : List (Move K × (S × C) × Nat × Nat)) (parent : Parents S K C) (furthest : S × C)
      (fresh : List (S × C)) {parent' furthest' fresh'},
      addMoves v max x ms parent furthest fresh = .ok (parent', furthest', fresh') →
      (∀ y, y ∈ parent' ↔ y ∈ parent ∨ ∃ z ∈ ms, z.2.1 = y) ∧
      (∀ y, y ∈ fresh' ↔ y ∈ fresh ∨ (y ∉ parent ∧ ∃ z ∈ ms, z.2.1 = y)) ∧
      (∀ y, y ∈ parent' → y ∉ parent → v.done y.2 y.1 = false) := by
  have cons (z : Move K × (S × C) × Nat × Nat) (zs) (y : S × C) :
      (∃ w ∈ z :: zs, w.2.1 = y) ↔ z.2.1 = y ∨ ∃ w ∈ zs, w.2.1 = y := by simp
  intro ms
  induction ms with
  | nil =>
    intro parent furthest fresh _ _ _ h
    simp only [addMoves, Except.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, _, rfl⟩ := h
    refine ⟨by simp, by simp, fun _ h h' => absurd h h'⟩
  | cons z ms ih =>
    obtain ⟨m, y, r⟩ := z
    intro parent furthest fresh _ _ _ h
    simp only [addMoves] at h
    split at h
    · rename_i hy
      have hy : y ∈ parent := hy
      obtain ⟨h1, h2, h3⟩ := ih _ _ _ h
      refine ⟨fun z => ?_, fun z => ?_, h3⟩ <;> simp only [h1, h2, cons] <;>
        (by_cases e : y = z
         · subst e; simp [hy]
         · simp [e])
    · rename_i hy
      have hy : y ∉ parent := hy
      split at h
      · simp at h
      · split at h
        · simp at h
        · obtain ⟨h1, h2, h3⟩ := ih _ _ _ h
          simp only [Std.HashMap.mem_insert, beq_iff_eq] at h1 h2 h3
          refine ⟨fun z => ?_, fun z => ?_, fun z => ?_⟩ <;> simp only [h1, h2, List.mem_cons] <;>
            by_cases e : y = z
          · simp [e]
          · simp [e]
          · subst e; simp [hy]
          · simp [e, Ne.symm e]
          · subst e; intro _ _; simpa using ‹¬v.done y.2 y.1 = true›
          · intro hz hn; exact h3 z ((h1 z).mpr (by simpa [e] using hz)) (by simp [e, hn])

/-- What a search has seen when it ends in a rejection: a set of configurations with what it had seen
before, closed under the moves the search tries, where the monitor is nowhere done. -/
theorem searchFrom_rejected (v : Validator S K E C) (max : Nat) :
    ∀ (fuel : Nat) (parent : Parents S K C) (furthest : S × C) (stack : Array (S × C)) {f n},
      (∀ x ∈ parent, v.done x.2 x.1 = false) → (∀ x ∈ stack, x ∈ parent) →
      (∀ x ∈ parent, x ∈ stack ∨ ∀ y, Leads v x y → y ∈ parent) →
      searchFrom v max fuel parent furthest stack = .rejected f n →
      ∃ P : S × C → Prop, (∀ x ∈ parent, P x) ∧ (∀ x, P x → v.done x.2 x.1 = false) ∧
        ∀ x y, P x → Leads v x y → P y := by
  intro fuel
  induction fuel with
  | zero => intro _ _ _ _ _ _ _ _ h; simp [searchFrom] at h
  | succ fuel ih =>
    intro parent furthest stack f n hdone hstack hclosed h
    simp only [searchFrom] at h
    split at h
    · rename_i hb
      have : stack = #[] := by simpa using hb
      subst this
      exact ⟨(· ∈ parent), fun _ h => h, hdone, fun x y hx hl => by
        rcases hclosed x hx with h | h
        · simp at h
        · exact h y hl⟩
    · rename_i x hb
      obtain ⟨rest, rfl⟩ : ∃ rest : Array (S × C), stack = rest.push x := by
        exact Array.back?_eq_some_iff.mp hb
      split at h
      · rename_i o ho
        subst h
        exact absurd ho (addMoves_error v max x f n _ _ _ _)
      · rename_i parent' furthest' fresh ho
        obtain ⟨h1, h2, h3⟩ := addMoves_ok v max x _ _ _ _ ho
        have d : ∀ y ∈ parent', v.done y.2 y.1 = false := by
          intro y hy
          by_cases hp : y ∈ parent
          · exact hdone y hp
          · exact h3 y hy hp
        have st : ∀ y ∈ (rest.push x).pop ++ fresh.toArray, y ∈ parent' := by
          intro y hy
          simp only [Array.pop_push, Array.mem_append, List.mem_toArray] at hy
          rw [h1]
          rcases hy with hy | hy
          · exact .inl (hstack y (Array.mem_push_of_mem _ hy))
          · have := (h2 y).mp hy
            exact .inr (by simpa using (this.resolve_left (by simp)).2)
        have cl : ∀ y ∈ parent', y ∈ (rest.push x).pop ++ fresh.toArray ∨
            ∀ w, Leads v y w → w ∈ parent' := by
          intro y hy
          simp only [Array.pop_push, Array.mem_append, List.mem_toArray]
          by_cases hp : y ∈ parent
          · rcases hclosed y hp with hs | hs
            · rcases Array.mem_push.mp hs with hs | rfl
              · exact .inl (.inl hs)
              · refine .inr fun w ⟨z, hz, e⟩ => (h1 w).mpr (.inr ?_)
                exact ⟨z, (mem_orderedSuccessors v _ z).mpr hz, e⟩
            · exact .inr fun w hw => (h1 w).mpr (.inl (hs w hw))
          · exact .inl (.inr ((h2 y).mpr (.inr ⟨hp, ((h1 y).mp hy).resolve_left hp⟩)))
        obtain ⟨P, hP, hd, hc⟩ := ih _ _ _ d st cl h
        exact ⟨P, fun y hy => hP y ((h1 y).mpr (.inl hy)), hd, hc⟩
end

/-- The guide names every kind of event that the monitor allows, wherever `Inv` holds: a kind of the
system with a transition that the monitor allows is one of those that the search tries. -/
def GuideComplete {S K E C : Type} (v : Validator S K E C) (Inv : S → C → Prop) : Prop :=
  ∀ {s c k e t c'}, Inv s c → k ∈ v.kinds s → (e, t) ∈ v.gen s k → v.step c s e t = some c' →
    k ∈ v.guide c s

/-- `Inv` holds after every transition that the monitor allows and every skip, if it held before. -/
structure Kept {S K E C : Type} (v : Validator S K E C) (Inv : S → C → Prop) : Prop where
  step : ∀ {s c e t c'}, Inv s c → (e, t) ∈ v.next s → v.step c s e t = some c' → Inv t c'
  skip : ∀ {s c c'}, Inv s c → c' ∈ v.skip c s → Inv s c'

/-- A run that the monitor accepts does not start in a set of configurations that is closed under the
moves the search tries and where the monitor is nowhere done, if the guide names every kind that the
monitor allows. -/
theorem not_accepted_of_closed {S K E C : Type} {v : Validator S K E C} {Inv : S → C → Prop}
    (hg : GuideComplete v Inv) (hk : Kept v Inv) {P : S × C → Prop}
    (hdone : ∀ x, P x → v.done x.2 x.1 = false) (hclosed : ∀ x y, P x → Leads v x y → P y)
    {s : S} {c : C} (h : Accepted v s c) : Inv s c → ¬P (s, c) := by
  induction h with
  | done h => intro _ hp; simp [hdone _ hp] at h
  | step hn hc _ ih =>
    intro hi hp
    obtain ⟨k, hk', he⟩ := List.mem_flatMap.mp hn
    exact ih (hk.step hi hn hc) (hclosed _ _ hp (leads_step (hg hi hk' he hc) he hc))
  | skip hc _ ih => intro hi hp; exact ih (hk.skip hi hc) (hclosed _ _ hp (leads_skip hc))

/-- When the search rejects, no run of the system from the start is one that the monitor accepts, if
the guide names every kind of event that the monitor allows (`GuideComplete`; where `Inv` holds, which
does at the start and stays so). It says nothing of runs that the system or the monitor leave out. -/
theorem search_rejected {S K E C : Type} [BEq S] [Hashable S] [BEq C] [Hashable C] [LawfulBEq S]
    [LawfulBEq C] (v : Validator S K E C) {Inv : S → C → Prop} (hg : GuideComplete v Inv)
    (hk : Kept v Inv) {s : S} {c : C} (hi : Inv s c) {max : Nat} {f : S × C} {n : Nat}
    (h : search v s c max = .rejected f n) : ¬Accepted v s c := by
  intro ha
  unfold search at h
  split at h
  · simp at h
  · rename_i hd
    obtain ⟨P, hP, hdone, hclosed⟩ := searchFrom_rejected v max _ _ _ _ (f := f) (n := n)
      (by simpa using hd) (by simp) (by simp) h
    exact not_accepted_of_closed hg hk hdone hclosed ha hi (hP _ (by simp))

/-- A validator whose guide leaves out a kind that its monitor refuses, and that is nowhere done. -/
def stuck : Validator Nat Nat Nat Nat where
  kinds _ := [0, 1]
  enabled _ k := k < 2
  gen s k := [(k, s)]
  guide _ _ := [0]
  step c _ e _ := if e = 0 then some c else none
  skip _ _ := []
  done _ _ := false
  progress c := c

/-- The hypotheses of `search_rejected` can hold. -/
example : ¬Accepted stuck 0 0 := by
  have hg : GuideComplete stuck (fun _ _ => True) := by
    intro s c k e t c' _ hk hg hs
    simp [stuck] at *
    rcases hk with rfl | rfl <;> simp_all
  exact search_rejected stuck hg ⟨fun _ _ _ => trivial, fun _ _ => trivial⟩ trivial
    (max := 1) (f := (0, 0)) (n := 1)
    (by simp [search, searchFrom, orderedSuccessors, rankedSuccessors, addMoves, stuck, insertBy,
      insertByPair, Std.HashMap.size_insert])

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

/-! ## Equality

The comparisons (`==`) of the states and configurations of both models, which the searches use, are
equality. -/

namespace PcmkVerif.Proofs.Validate
open PcmkVerif.Model.Validate
deriving instance ReflBEq, LawfulBEq for Positions
end PcmkVerif.Proofs.Validate

namespace PcmkVerif.Proofs.Attrd
open PcmkVerif.Model.Attrd
deriving instance ReflBEq, LawfulBEq for Value, Entry, SyncPoint, Election, ValueXml, Body, Msg,
  Delivery, Waiting, Expected, Status, Node, Request, Bounds, State, Config
end PcmkVerif.Proofs.Attrd

namespace PcmkVerif.Proofs.Cib
open PcmkVerif.Model.Cib
deriving instance ReflBEq, LawfulBEq for Key, Request, Msg, Delivery, Join, Status, Node, Bounds,
  State, Config
end PcmkVerif.Proofs.Cib
