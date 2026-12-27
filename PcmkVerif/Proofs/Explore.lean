-- SPDX-License-Identifier: GPL-2.0-or-later
import PcmkVerif.Model.Explore
import PcmkVerif.Proofs.Validate

/-!
# The explorer is sound

A complete exploration without violations means what an explored claim says (`explore_sound`): every
state that the system reaches within the depth satisfies the state properties, and every step from
a state that it reaches in fewer steps than the depth satisfies the step properties. When the
exploration is moreover `exhausted`, that holds at every depth (`explore_exhausted`).

Not proved: that a reported violation is one and that its run is a shortest one (a counterexample is
read by hand), and what the counts say (`states`, `applicable`).
-/

namespace PcmkVerif.Proofs.Explore

open PcmkVerif.Model.Explore

/-- The system goes from one state to another in so many steps. -/
inductive Run {S E : Type} (sys : System S E) : Nat → S → S → Prop
  | nil {s} : Run sys 0 s s
  | cons {n s e t u} : (e, t) ∈ sys.next s → Run sys n t u → Run sys (n + 1) s u

/-- The system reaches a state in so many steps from an initial state. -/
def Reaches {S E : Type} (sys : System S E) (n : Nat) (s : S) : Prop :=
  ∃ s₀ ∈ sys.init, Run sys n s₀ s

section
variable {S E : Type} [BEq S] [Hashable S]

/-- The search has neither found a violation nor stopped at the limit on states. -/
def Clean (st : Search S E) : Prop := st.truncated = false ∧ st.violations = 0

theorem count_same (st : Search S E) (name : String) :
    (st.count name).parent = st.parent ∧ (Clean (st.count name) ↔ Clean st) := ⟨rfl, .rfl⟩

theorem violate_dirty (st : Search S E) (name : String) (s : S) (tail : List E) (last : S) :
    (st.violate name s tail last).parent = st.parent ∧ ¬Clean (st.violate name s tail last) := by
  unfold Search.violate Clean
  dsimp only
  split <;> simp

/-- Checking a list of properties leaves the search clean only if each holds. -/
theorem checks_clean {P : Type} (applies holds : P → Bool) (name : P → String) (s : S)
    (tail : List E) (last : S) : ∀ (ps : List P) (st : Search S E),
    let st' := ps.foldl (init := st) fun st p =>
      let st := if applies p then st.count (name p) else st
      if holds p then st else st.violate (name p) s tail last
    st'.parent = st.parent ∧ (Clean st' → Clean st ∧ ∀ p ∈ ps, holds p = true)
  | [], st => by simp
  | p :: ps, st => by
    simp only [List.foldl_cons]
    generalize hs : (if applies p then st.count (name p) else st) = st₁
    have h₁ : st₁.parent = st.parent ∧ (Clean st₁ ↔ Clean st) := by
      subst hs; split
      · exact count_same ..
      · exact ⟨rfl, .rfl⟩
    by_cases hp : holds p = true
    · simp only [hp, ite_true]
      obtain ⟨h, h'⟩ := checks_clean applies holds name s tail last ps st₁
      refine ⟨h.trans h₁.1, fun hc => ⟨h₁.2.mp (h' hc).1, ?_⟩⟩
      simpa [hp] using (h' hc).2
    · simp only [hp, ite_false, Bool.false_eq_true]
      obtain ⟨h, h'⟩ := checks_clean applies holds name s tail last ps
        (st₁.violate (name p) s tail last)
      have hv := violate_dirty st₁ (name p) s tail last
      exact ⟨h.trans (hv.1.trans h₁.1), fun hc => absurd (h' hc).1 hv.2⟩

variable [LawfulBEq S]

/-- What adding a state does to a search that stays clean. -/
theorem add_clean (props : List (Property S E)) (max : Nat) (st : Search S E) (s : S)
    (from? : Option (S × E)) (hc : Clean (Search.add props max st s from?).1) :
    Clean st ∧ (∀ x, x ∈ (Search.add props max st s from?).1.parent ↔ x ∈ st.parent ∨ x = s) ∧
      ((Search.add props max st s from?).2 = true ↔ s ∉ st.parent) ∧
      (s ∉ st.parent → ∀ p ∈ props, p.state s = true) := by
  unfold Search.add at hc ⊢
  split
  · rename_i h
    simp only [h, ite_true] at hc
    have h : s ∈ st.parent := h
    refine ⟨hc, fun x => ⟨.inl, fun hx => hx.elim id (· ▸ h)⟩, by simp [h], fun h' => absurd h h'⟩
  · rename_i h
    simp only [h] at hc
    split
    · rename_i hm; simp [hm, Clean] at hc
    · rename_i hm
      simp only [hm, ite_false, Bool.false_eq_true] at hc
      have h : s ∉ st.parent := h
      obtain ⟨h₁, h₂⟩ := checks_clean (S := S) (E := E) (·.applies s) (·.state s) (·.name) s [] s props
        { st with parent := st.parent.insert s from? }
      obtain ⟨h₃, h₄⟩ := h₂ hc
      refine ⟨h₃, fun x => ?_, by simp [h], fun _ => h₄⟩
      unfold Search.checkState
      rw [h₁, Std.HashMap.mem_insert, beq_iff_eq, or_comm, eq_comm]

/-- What the steps from a state do to a search that stays clean: it has seen the states that they
lead to, `out` has gained the new ones, and every step satisfies the properties, as every new
state does. -/
theorem expand_clean (props : List (Property S E)) (max : Nat) (s : S) :
    ∀ (steps : List (E × S)) (st : Search S E) (out : Array S),
      Clean (Search.expand props max s steps st out).1 →
      Clean st ∧
      (∀ x, x ∈ (Search.expand props max s steps st out).1.parent ↔
        x ∈ st.parent ∨ ∃ e, (e, x) ∈ steps) ∧
      (∀ x, x ∈ (Search.expand props max s steps st out).2 ↔
        x ∈ out ∨ (x ∉ st.parent ∧ ∃ e, (e, x) ∈ steps)) ∧
      (∀ e t, (e, t) ∈ steps → ∀ p ∈ props, p.step s e t = true) ∧
      (∀ x e, (e, x) ∈ steps → x ∉ st.parent → ∀ p ∈ props, p.state x = true)
  | [], st, out, hc => by simpa [Search.expand] using hc
  | (e, t) :: steps, st, out, hc => by
    unfold Search.expand at hc ⊢
    split
    · rename_i h; simp only [h, ite_true] at hc; exact absurd hc.1 (by simp [h])
    · rename_i h
      simp only [h, ite_false, Bool.false_eq_true] at hc
      dsimp only at hc ⊢
      obtain ⟨i₁, i₂, i₃, i₄, i₅⟩ := expand_clean props max s steps _ _ hc
      obtain ⟨a₁, a₂, a₃, a₄⟩ := add_clean props max _ t _ i₁
      obtain ⟨c₁, c₂⟩ := checks_clean (S := S) (E := E) (·.stepApplies s e t) (·.step s e t) (·.name)
        s [e] t props st
      obtain ⟨c₃, c₄⟩ := c₂ a₁
      have c₁ : (st.checkStep props s e t).parent = st.parent := c₁
      rw [c₁] at a₂ a₃ a₄
      refine ⟨c₃, fun x => ?_, fun x => ?_, fun e' t' h' => ?_, fun x e' h' hx => ?_⟩
      · rw [i₂, a₂]; simp only [List.mem_cons, Prod.mk.injEq, exists_or, exists_and_right, exists_eq,
          true_and, or_assoc]
      · rw [i₃, a₂]
        by_cases ht : t ∈ st.parent
        · have : (Search.add props max (st.checkStep props s e t) t (some (s, e))).2 = false := by
            simpa [ht] using a₃
          simp only [this]
          by_cases hx : x = t
          · subst hx; simp [ht]
          · simp [hx]
        · have : (Search.add props max (st.checkStep props s e t) t (some (s, e))).2 = true := a₃.mpr ht
          simp only [this, ite_true, Array.mem_push]
          by_cases hx : x = t
          · subst hx; simp [ht]
          · simp [hx]
      · rcases List.mem_cons.mp h' with h' | h'
        · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h'; exact c₄
        · exact i₄ _ _ h'
      · by_cases ht : x = t
        · subst ht; exact a₄ hx
        · refine i₅ x e' ?_ (by rw [a₂]; simp [hx, ht])
          simpa [ht] using h'

/-- The states seen satisfy the state properties. -/
def Sound (props : List (Property S E)) (st : Search S E) : Prop :=
  ∀ x ∈ st.parent, ∀ p ∈ props, p.state x = true

/-- Every step from `x` satisfies the step properties and leads to a state that the search has seen. -/
def Done (sys : System S E) (props : List (Property S E)) (st : Search S E) (x : S) : Prop :=
  ∀ e t, (e, t) ∈ sys.next x → t ∈ st.parent ∧ ∀ p ∈ props, p.step x e t = true

/-- What a layer does to a search that stays clean, for the states of the frontier in a list. -/
theorem layer_clean (sys : System S E) (props : List (Property S E)) (max : Nat) :
    ∀ (frontier : List S) (st : Search S E) (out : Array S) {st' out'},
      frontier.foldl (init := (st, out)) (fun (st, out) s =>
        if st.truncated then (st, out) else Search.expand props max s (sys.next s) st out)
          = (st', out') →
      Clean st' →
      Clean st ∧ (∀ x ∈ st.parent, x ∈ st'.parent) ∧ (Sound props st → Sound props st') ∧
      (∀ x, x ∈ out' ↔ x ∈ out ∨ (x ∈ st'.parent ∧ x ∉ st.parent)) ∧
      (∀ x ∈ frontier, Done sys props st' x)
  | [], st, out, st', out', h, hc => by
    simp only [List.foldl_nil, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨hc, fun _ h => h, id, fun x => by simp, by simp⟩
  | s :: frontier, st, out, st', out', h, hc => by
    rw [List.foldl_cons] at h
    dsimp only at h
    split at h
    · rename_i ht
      have := (layer_clean sys props max frontier st out h hc).1.1
      simp [ht] at this
    · obtain ⟨l₁, l₂, l₃, l₄, l₅⟩ := layer_clean sys props max frontier _ _ h hc
      obtain ⟨e₁, e₂, e₃, e₄, e₅⟩ := expand_clean props max s _ _ _ l₁
      refine ⟨e₁, fun x hx => l₂ x ((e₂ x).mpr (.inl hx)), fun hs => l₃ fun x hx => ?_, fun x => ?_,
        fun x hx => ?_⟩
      · by_cases hp : x ∈ st.parent
        · exact hs x hp
        · obtain ⟨e, he⟩ := ((e₂ x).mp hx).resolve_left hp
          exact e₅ x e he hp
      · rw [l₄, e₃]
        have := l₂ x
        rw [e₂] at this ⊢
        by_cases hp : x ∈ st.parent
        · simp [hp]
        · by_cases hn : ∃ e, (e, x) ∈ sys.next s
          · simp [hp, hn, this (.inr hn)]
          · simp [hp, hn]
      · rcases List.mem_cons.mp hx with rfl | hx
        · exact fun e t ht => ⟨l₂ t ((e₂ t).mpr (.inr ⟨e, ht⟩)), e₄ e t ht⟩
        · exact l₅ x hx

/-- What holds between two layers: the states seen satisfy the properties, and those that are not in
the frontier are done with. -/
structure Between (sys : System S E) (props : List (Property S E)) (st : Search S E)
    (frontier : Array S) : Prop where
  sound : Sound props st
  done : ∀ x ∈ st.parent, x ∈ frontier ∨ Done sys props st x

omit [LawfulBEq S] in
/-- Runs stay among the states seen when all of these are done with. -/
theorem run_closed {sys : System S E} {props : List (Property S E)} {st : Search S E}
    (hd : ∀ x ∈ st.parent, Done sys props st x) {n : Nat} {x y : S} (hr : Run sys n x y) :
    x ∈ st.parent → y ∈ st.parent := by
  induction hr with
  | nil => exact id
  | cons he _ ih => exact fun hx => ih (hd _ hx _ _ he).1

/-- A search that is clean after some layers was clean before them. -/
theorem clean_of_run (sys : System S E) (props : List (Property S E)) (max : Nat) :
    ∀ (depth : Nat) (st : Search S E) (frontier : Array S),
      Clean (Search.run sys props max depth st frontier).1 → Clean st
  | 0, _, _, h => h
  | depth + 1, st, frontier, h => by
    unfold Search.run at h
    split at h
    · exact h
    · dsimp only at h
      generalize hl : Search.layer sys props max st frontier = l at h
      unfold Search.layer at hl
      rw [← Array.foldl_toList] at hl
      exact (layer_clean sys props max _ _ _ hl (clean_of_run sys props max depth _ _ h)).1

/-- When a search stays clean for `depth` layers, it has seen every state that so many steps lead to
from one it had seen before, and the steps that come before these satisfy the properties. -/
theorem run_clean (sys : System S E) (props : List (Property S E)) (max : Nat) :
    ∀ (depth : Nat) (st : Search S E) (frontier : Array S) {st' frontier'},
      Search.run sys props max depth st frontier = (st', frontier') → Clean st' →
      Between sys props st frontier →
      Clean st ∧ Between sys props st' frontier' ∧
      ∀ x ∈ st.parent, ∀ n y, Run sys n x y →
        (n ≤ depth → y ∈ st'.parent) ∧
        (n < depth → ∀ e t, (e, t) ∈ sys.next y → ∀ p ∈ props, p.step y e t = true)
  | 0, st, frontier, st', frontier', h, hc, hb => by
    simp only [Search.run, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    refine ⟨hc, hb, fun x hx n y hr => ⟨fun hn => ?_, fun hn => absurd hn (Nat.not_lt_zero _)⟩⟩
    obtain rfl := Nat.le_zero.mp hn
    cases hr; exact hx
  | depth + 1, st, frontier, st', frontier', h, hc, hb => by
    unfold Search.run at h
    split at h
    · rename_i hs
      simp only [Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      have he : frontier = #[] := by simpa [hc.1] using hs
      subst he
      have hd : ∀ x ∈ st.parent, Done sys props st x := fun x hx =>
        (hb.done x hx).resolve_left (by simp)
      refine ⟨hc, hb, fun x hx n y hr => ⟨fun _ => run_closed hd hr hx, fun _ e t he => ?_⟩⟩
      exact (hd y (run_closed hd hr hx) e t he).2
    · dsimp only at h
      generalize hl : Search.layer sys props max st frontier = l at h
      obtain ⟨st₁, frontier₁⟩ := l
      unfold Search.layer at hl
      rw [← Array.foldl_toList] at hl
      have hc₁ : Clean st₁ := clean_of_run sys props max depth st₁ frontier₁ (by rw [h]; exact hc)
      obtain ⟨l₁, l₂, l₃, l₄, l₅⟩ := layer_clean sys props max _ _ _ hl hc₁
      have done₁ : ∀ x ∈ st.parent, Done sys props st₁ x := fun x hx =>
        (hb.done x hx).elim (fun hf => l₅ x (by simpa using hf))
          fun hd e t he => ⟨l₂ _ (hd e t he).1, (hd e t he).2⟩
      have hb₁ : Between sys props st₁ frontier₁ := by
        refine ⟨l₃ hb.sound, fun x hx => ?_⟩
        by_cases hp : x ∈ st.parent
        · exact .inr (done₁ x hp)
        · exact .inl ((l₄ x).mpr (.inr ⟨hx, hp⟩))
      obtain ⟨_, r₂, r₃⟩ := run_clean sys props max depth _ _ h hc hb₁
      refine ⟨l₁, r₂, fun x hx n y hr => ?_⟩
      cases hr with
      | nil =>
        exact ⟨fun _ => (r₃ x (l₂ x hx) 0 x .nil).1 (Nat.zero_le _),
          fun _ e t he => (done₁ x hx e t he).2⟩
      | cons he hr =>
        obtain ⟨g₁, g₂⟩ := r₃ _ (done₁ x hx _ _ he).1 _ y hr
        exact ⟨fun hn => g₁ (Nat.le_of_succ_le_succ hn), fun hn => g₂ (Nat.lt_of_succ_lt_succ hn)⟩

/-- A search that is clean after adding the initial states was clean before. -/
theorem clean_of_init (props : List (Property S E)) (max : Nat) :
    ∀ (init : List S) (st : Search S E) (out : Array S) {st' out'},
      init.foldl (init := (st, out)) (fun (st, out) s =>
        let (st, added) := Search.add props max st s none
        (st, if added then out.push s else out)) = (st', out') → Clean st' → Clean st
  | [], st, out, st', out', h, hc => by
    simp only [List.foldl_nil, Prod.mk.injEq] at h
    exact h.1 ▸ hc
  | s :: init, st, out, st', out', h, hc => by
    rw [List.foldl_cons] at h
    exact (add_clean props max st s none (clean_of_init props max init _ _ h hc)).1

/-- What adding the initial states does to a search that stays clean. -/
theorem init_clean (props : List (Property S E)) (max : Nat) :
    ∀ (init : List S) (st : Search S E) (out : Array S) {st' out'},
      init.foldl (init := (st, out)) (fun (st, out) s =>
        let (st, added) := Search.add props max st s none
        (st, if added then out.push s else out)) = (st', out') →
      Clean st' → (∀ x ∈ st.parent, x ∈ out) → Sound props st →
      (∀ x ∈ st.parent, x ∈ st'.parent) ∧ (∀ x ∈ init, x ∈ st'.parent) ∧
        (∀ x ∈ st'.parent, x ∈ out') ∧ Sound props st'
  | [], st, out, st', out', h, hc, ho, hs => by
    simp only [List.foldl_nil, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨fun _ h => h, by simp, ho, hs⟩
  | s :: init, st, out, st', out', h, hc, ho, hs => by
    rw [List.foldl_cons] at h
    dsimp only at h
    have hc₁ : Clean (Search.add props max st s none).1 := clean_of_init props max init _ _ h hc
    obtain ⟨_, a₂, a₃, a₄⟩ := add_clean props max st s none hc₁
    obtain ⟨i₁, i₂, i₃, i₄⟩ := init_clean props max init _ _ h hc
      (fun x hx => by
        rcases (a₂ x).mp hx with hx | rfl
        · split
          · exact Array.mem_push_of_mem _ (ho x hx)
          · exact ho x hx
        · split
          · exact Array.mem_push_self
          · rename_i ha
            exact ho x (Classical.byContradiction fun hn => ha (a₃.mpr hn)))
      (fun x hx => by
        by_cases hp : x ∈ st.parent
        · exact hs x hp
        · obtain rfl := ((a₂ x).mp hx).resolve_left hp
          exact a₄ hp)
    refine ⟨fun x hx => i₁ x ((a₂ x).mpr (.inl hx)), fun x hx => ?_, i₃, i₄⟩
    rcases List.mem_cons.mp hx with rfl | hx
    · exact i₁ x ((a₂ x).mpr (.inr rfl))
    · exact i₂ x hx

/-- The search of a complete exploration without violations, at its end. -/
theorem explore_clean (sys : System S E) (props : List (Property S E)) (depth max : Nat)
    (hc : (explore sys props depth max).complete = true)
    (hv : (explore sys props depth max).violations = 0) :
    ∃ (st : Search S E) (frontier : Array S), Between sys props st frontier ∧
      ((explore sys props depth max).exhausted = true → ∀ x ∈ frontier, Done sys props st x) ∧
      ∀ n s, Reaches sys n s → (n ≤ depth → s ∈ st.parent) ∧
        (n < depth → ∀ e t, (e, t) ∈ sys.next s → ∀ p ∈ props, p.step s e t = true) := by
  unfold explore at hc hv ⊢
  dsimp only at hc hv ⊢
  generalize hi : List.foldl _ _ sys.init = i at hc hv ⊢
  obtain ⟨st₀, init⟩ := i
  dsimp only at hc hv ⊢
  generalize hr : Search.run sys props max depth st₀ init = r at hc hv ⊢
  obtain ⟨st, frontier⟩ := r
  dsimp only at hc hv ⊢
  have hcl : Clean st := ⟨by simpa using hc, hv⟩
  have hcl₀ : Clean st₀ := clean_of_run sys props max depth st₀ init (by rw [hr]; exact hcl)
  obtain ⟨_, i₂, i₃, i₄⟩ := init_clean props max sys.init _ _ hi hcl₀
    (fun x hx => by simp at hx) (fun x hx => by simp at hx)
  obtain ⟨_, r₂, r₃⟩ := run_clean sys props max depth _ _ hr hcl ⟨i₄, fun x hx => .inl (i₃ x hx)⟩
  refine ⟨st, frontier, r₂, fun he x hx e t ht => ?_, fun n s ⟨s₀, h₀, hn⟩ => r₃ s₀ (i₂ s₀ h₀) n s hn⟩
  simp only [Bool.and_eq_true, Array.all_eq_true_iff_forall_mem, List.all_eq_true] at he
  exact he.2 x hx (e, t) ht

/-- A complete exploration without violations: every state that the system reaches within the depth
satisfies every property of states, and every step from a state that it reaches in fewer steps
satisfies every property of steps. -/
theorem explore_sound (sys : System S E) (props : List (Property S E)) (depth max : Nat)
    (hc : (explore sys props depth max).complete = true)
    (hv : (explore sys props depth max).violations = 0) {p : Property S E} (hp : p ∈ props)
    {n : Nat} {s : S} (hs : Reaches sys n s) :
    (n ≤ depth → p.state s = true) ∧
      (n < depth → ∀ e t, (e, t) ∈ sys.next s → p.step s e t = true) := by
  obtain ⟨st, _, hb, _, h⟩ := explore_clean sys props depth max hc hv
  exact ⟨fun hn => hb.sound s ((h n s hs).1 hn) p hp, fun hn e t he => (h n s hs).2 hn e t he p hp⟩

/-- An exhausted exploration is complete. Without violations, `explore_sound` then holds of every state that the system reaches in any number of
steps, and of every step from one. -/
theorem explore_exhausted (sys : System S E) (props : List (Property S E)) (depth max : Nat)
    (hv : (explore sys props depth max).violations = 0)
    (hx : (explore sys props depth max).exhausted = true) {p : Property S E} (hp : p ∈ props)
    {n : Nat} {s : S} (hs : Reaches sys n s) :
    p.state s = true ∧ ∀ e t, (e, t) ∈ sys.next s → p.step s e t = true := by
  have hc : (explore sys props depth max).complete = true := by
    unfold explore at hx ⊢
    simp only [Bool.and_eq_true] at hx ⊢
    exact hx.1
  obtain ⟨st, frontier, hb, he, h⟩ := explore_clean sys props depth max hc hv
  have done : ∀ x ∈ st.parent, Done sys props st x := fun x hx' =>
    (hb.done x hx').elim (he hx x) id
  obtain ⟨s₀, h₀, hr⟩ := hs
  have hs : s ∈ st.parent := by
    have h₀ := (h 0 s₀ ⟨s₀, h₀, .nil⟩).1 (Nat.zero_le _)
    exact run_closed done hr h₀
  exact ⟨hb.sound s hs p hp, fun e t he => (done s hs e t he).2 p hp⟩
end

/-- A system of two states that alternate. -/
def toggle : System Bool Unit := { init := [false], next := fun s => [((), !s)] }

/-- Every step of `toggle` changes the state. -/
def changes : List (Property Bool Unit) := [{ name := "changes", step := fun s _ t => s != t }]

/-- The hypotheses of `explore_sound` and `explore_exhausted` can hold. -/
example : (explore toggle changes 2 2).complete = true ∧ (explore toggle changes 2 2).violations = 0 ∧
    (explore toggle changes 2 2).exhausted = true := by
  simp [explore, toggle, changes, Search.run, Search.layer, Search.expand, Search.add,
    Search.checkState, Search.checkStep, Search.count, Std.HashMap.size_insert]

/-- `explore_sound` for the attribute managers' model. -/
example (b : Model.Attrd.Bounds) (depth max : Nat)
    (hc : (explore (Model.Attrd.system b) Model.Attrd.properties depth max).complete = true)
    (hv : (explore (Model.Attrd.system b) Model.Attrd.properties depth max).violations = 0) {n s}
    (hs : Reaches (Model.Attrd.system b) n s) (hn : n ≤ depth) : Model.Attrd.agreementB s = true :=
  (explore_sound _ _ depth max hc hv (List.mem_cons_self ..) hs).1 hn

/-- `explore_sound` for the CIB managers' model, with any properties. -/
example (b : Model.Cib.Bounds) (ps : List (Property Model.Cib.State Model.Cib.Event)) (depth max : Nat)
    (hc : (explore (Model.Cib.system b) ps depth max).complete = true)
    (hv : (explore (Model.Cib.system b) ps depth max).violations = 0) {p} (hp : p ∈ ps) {n s}
    (hs : Reaches (Model.Cib.system b) n s) (hn : n ≤ depth) : p.state s = true :=
  (explore_sound _ _ depth max hc hv hp hs).1 hn

end PcmkVerif.Proofs.Explore
