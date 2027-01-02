-- SPDX-License-Identifier: GPL-2.0-or-later
import PcmkVerif.Model.Placement
import PcmkVerif.Proofs.Score

/-!
# Placement: what the model does, seen from one node

What the table of allowed nodes has for one node after each step of `PcmkVerif.Model.Placement`, as facts about that node alone; and
what the choice of a node gives. The theorems on the specification (`PcmkVerif.Proofs.PlacementSpec`), on the design properties
(`PcmkVerif.Proofs.PlacementDesign`) and on the expected ones (`PcmkVerif.Proofs.PlacementExpect`) rest on them.
-/

namespace PcmkVerif.Proofs.Placement

open PcmkVerif.Model PcmkVerif.Model.Placement

/-! ## Scores -/

theorem addScores_minus_right (x : Int) : addScores x (-scoreInfinity) = -scoreInfinity := by
  simp only [addScores, scoreInfinity]; repeat' (first | split | omega)

theorem addScores_minus_left (x : Int) : addScores (-scoreInfinity) x = -scoreInfinity := by
  simp only [addScores, scoreInfinity]; repeat' (first | split | omega)

theorem addScores_mono {x y : Int} (s : Int) (h : x ≤ y) : addScores x s ≤ addScores y s := by
  simp only [addScores, scoreInfinity] at *; repeat' (first | split | omega)

theorem le_addScores {x s : Int} (hx : x ≤ scoreInfinity) (hs : 0 ≤ s) : x ≤ addScores x s := by
  simp only [addScores, scoreInfinity] at *; repeat' (first | split | omega)

theorem addScores_zero {x : Int} (h₁ : -scoreInfinity ≤ x) (h₂ : x ≤ scoreInfinity) : addScores x 0 = x := by
  simp only [addScores, scoreInfinity] at *; repeat' (first | split | omega)

/-! ## The table -/

theorem lookup_filter_ne (t : Allowed) (m n : String) (h : n ≠ m) :
    (t.filter (·.1 ≠ m)).lookup n = t.lookup n := by
  induction t with
  | nil => rfl
  | cons p t ih =>
    obtain ⟨k, e⟩ := p
    by_cases hk : k = m
    · have hn : (n == k) = false := by simp [hk, h]
      simp only [List.filter_cons, hk, ne_eq, not_true_eq_false, decide_false, Bool.false_eq_true, ite_false]
      rw [← hk, List.lookup_cons, hn, hk]; exact ih
    · simp only [List.filter_cons, hk, ne_eq, not_false_eq_true, decide_true, ite_true, List.lookup_cons]
      rw [ih]

theorem lookup_put (t : Allowed) (m n : String) (e : Entry) :
    (t.put m e).lookup n = if n = m then some e else t.lookup n := by
  by_cases h : n = m
  · simp [Allowed.put, h]
  · have : (n == m) = false := by simp [h]
    simp only [Allowed.put, List.lookup_cons, this, ite_eq_right h]
    exact lookup_filter_ne t m n h

/-- What a node has after a score was given to it. -/
def given (own s : Int) (e : Option Entry) : Entry :=
  let e := e.getD { score := own }
  { e with score := addScores e.score s }

theorem lookup_give (t : Allowed) (m n : String) (own s : Int) :
    (t.give m own s).lookup n = if n = m then some (given own s (t.lookup m)) else t.lookup n := by
  simp only [Allowed.give, lookup_put, given]

/-- What a node has after a constraint of this discovery mode gave it a score. -/
def joined (d : Discovery) (s : Int) : Option Entry → Entry
  | none => { score := s, discovery := d }
  | some e => { score := addScores e.score s, discovery := if e.discovery.rank < d.rank then d else e.discovery }

theorem lookup_applyScore (d : Discovery) (t : Allowed) (m n : String) (s : Int) :
    (applyScore d t (m, s)).lookup n = if n = m then some (joined d s (t.lookup m)) else t.lookup n := by
  simp only [applyScore, lookup_put]
  split
  · congr 1
    cases h : t.lookup m with
    | none => cases d <;> rfl
    | some e => rfl
  · rfl

theorem lookup_eq_none_of_not_mem {l : List (String × Int)} {n : String} (h : n ∉ l.map (·.1)) : l.lookup n = none := by
  induction l with
  | nil => rfl
  | cons p l ih =>
    simp only [List.map_cons, List.mem_cons, not_or] at h
    have : (n == p.1) = false := by simp [h.1]
    rw [show p = (p.1, p.2) from rfl, List.lookup_cons, this]; exact ih h.2

theorem lookup_applyScores (d : Discovery) (n : String) :
    ∀ (l : List (String × Int)) (t : Allowed), (l.map (·.1)).Nodup →
      (l.foldl (applyScore d) t).lookup n =
        match l.lookup n with
        | none => t.lookup n
        | some s => some (joined d s (t.lookup n))
  | [], _, _ => rfl
  | (m, s) :: l, t, h => by
    simp only [List.map_cons, List.nodup_cons] at h
    rw [List.foldl_cons, lookup_applyScores d n l _ h.2, List.lookup_cons, lookup_applyScore]
    by_cases hn : n = m
    · subst hn
      rw [lookup_eq_none_of_not_mem h.1]
      simp
    · have : (n == m) = false := by simp [hn]
      simp only [this, ite_eq_right hn]

/-- What a constraint does to what there is for the node `n`. -/
def step (next : Option String) (n : String) (e : Option Entry) (c : Constraint) : Option Entry :=
  if c.role ≠ none ∧ c.role ≠ next then e
  else match c.scores.lookup n with
    | none => e
    | some s => some (joined c.discovery s e)

theorem lookup_applyConstraint (next : Option String) (t : Allowed) (c : Constraint) (n : String)
    (h : (c.scores.map (·.1)).Nodup) : (applyConstraint next t c).lookup n = step next n (t.lookup n) c := by
  simp only [applyConstraint, step]
  split
  · rfl
  · rw [lookup_applyScores _ _ _ _ h]

theorem lookup_applyConstraints (next : Option String) (n : String) :
    ∀ (cs : List Constraint) (t : Allowed), (∀ c ∈ cs, (c.scores.map (·.1)).Nodup) →
      (cs.foldl (applyConstraint next) t).lookup n = cs.foldl (step next n) (t.lookup n)
  | [], _, _ => rfl
  | c :: cs, t, h => by
    rw [List.foldl_cons, lookup_applyConstraints next n cs _ fun x hx => h x (by simp [hx]),
      lookup_applyConstraint _ _ _ _ (h c (by simp)), List.foldl_cons]

/-- Add a score to what there is, if anything. -/
def accumulate (o : Option Int) (s : Int) : Option Int := some (match o with | none => s | some x => addScores x s)

theorem steps_score (next : Option String) (n : String) :
    ∀ (cs : List Constraint) (e : Option Entry), (∀ c ∈ cs, c.role = none) →
      (cs.foldl (step next n) e).map (·.score) =
        (cs.filterMap (·.scores.lookup n)).foldl accumulate (e.map (·.score))
  | [], _, _ => rfl
  | c :: cs, e, h => by
    rw [List.foldl_cons, steps_score next n cs _ fun x hx => h x (by simp [hx])]
    have hr : c.role = none := h c (by simp)
    cases hs : c.scores.lookup n with
    | none => simp [step, hr, hs]
    | some s => cases e <;> simp [step, hr, hs, joined, accumulate]

theorem steps_exclusive (next : Option String) (n : String) :
    ∀ (cs : List Constraint) (e : Option Entry), (∀ c ∈ cs, c.role = none) →
      (cs.foldl (step next n) e).any (·.discovery = .exclusive) =
        (e.any (·.discovery = .exclusive) || cs.any fun c => c.discovery = .exclusive && (c.scores.lookup n).isSome)
  | [], e, _ => by simp
  | c :: cs, e, h => by
    rw [List.foldl_cons, steps_exclusive next n cs _ fun x hx => h x (by simp [hx]), List.any_cons, ← Bool.or_assoc]
    congr 1
    have hr : c.role = none := h c (by simp)
    cases hs : c.scores.lookup n with
    | none => simp [step, hr, hs]
    | some s =>
      rcases e with _ | ⟨x, d⟩
      · simp [step, hr, hs, joined]
      · simp only [step, hr, hs, joined, ne_eq, not_true_eq_false, false_and, ite_false, Option.any_some]
        cases d <;> cases c.discovery <;> rfl

theorem accumulate_some (x : Int) : ∀ l : List Int, l.foldl accumulate (some x) = some (l.foldl addScores x)
  | [] => rfl
  | s :: l => by rw [List.foldl_cons, List.foldl_cons]; exact accumulate_some _ l

theorem accumulate_none (l : List Int) (h : ∀ s ∈ l, -scoreInfinity ≤ s ∧ s ≤ scoreInfinity) :
    l.foldl accumulate none = if l = [] then none else some (l.foldl addScores 0) := by
  cases l with
  | nil => rfl
  | cons s l =>
    have := h s (by simp)
    rw [List.foldl_cons, ite_eq_right (by simp), List.foldl_cons, addScores_comm 0 s, addScores_zero this.1 this.2]
    exact accumulate_some _ l

theorem lookup_applyExclusive (marked : Bool) (t : Allowed) (n : String) :
    (applyExclusive marked t).lookup n =
      (t.lookup n).map fun e => if marked = true ∧ e.discovery ≠ .exclusive then { e with score := -scoreInfinity } else e := by
  cases marked with
  | false => simp [applyExclusive]
  | true =>
    simp only [applyExclusive, ite_true]
    induction t with
    | nil => rfl
    | cons p t ih =>
      obtain ⟨k, e⟩ := p
      simp only [List.map_cons, List.lookup_cons]
      cases n == k with
      | true => by_cases hd : e.discovery = .exclusive <;> simp [hd]
      | false => exact ih

theorem lookup_bans (p : NodeFacts → Bool) :
    ∀ (ns : List NodeFacts) (t : Allowed), (ns.map (·.name)).Nodup → ∀ n,
      (ns.foldl (fun t m => if p m then t.give m.name m.weight (-scoreInfinity) else t) t).lookup n =
        match ns.find? (·.name = n) with
        | some m => if p m then some (given m.weight (-scoreInfinity) (t.lookup n)) else t.lookup n
        | none => t.lookup n
  | [], _, _, _ => rfl
  | m :: ns, t, h, n => by
    simp only [List.map_cons, List.nodup_cons] at h
    rw [List.foldl_cons, lookup_bans p ns _ h.2]
    by_cases hn : m.name = n
    · have hf : ns.find? (·.name = n) = none := by
        rw [List.find?_eq_none]; intro x hx e
        exact h.1 (by rw [hn, ← of_decide_eq_true e]; exact List.mem_map_of_mem hx)
      rw [hf, List.find?_cons_of_pos (by simpa using hn)]
      subst hn
      cases hp : p m <;> simp [lookup_give, hp]
    · rw [List.find?_cons_of_neg (by simpa using hn)]
      have : (if p m = true then t.give m.name m.weight (-scoreInfinity) else t).lookup n = t.lookup n := by
        split
        · rw [lookup_give, ite_eq_right (fun e => hn e.symm)]
        · rfl
      rw [this]

/-! ## The choice -/

theorem best_mem (current : Option String) :
    ∀ (l : List Candidate) (c : Candidate), best current l = some c → c ∈ l
  | [], _, h => by cases h
  | x :: l, c, h => by
    simp only [best] at h
    cases hb : best current l with
    | none => rw [hb] at h; cases h; simp
    | some d =>
      rw [hb] at h
      by_cases hn : notAfter current x d = true
      · simp only [hn, ite_true, Option.some.injEq] at h; simp [h]
      · simp only [hn, Bool.false_eq_true, ite_false, Option.some.injEq] at h
        subst h; exact List.mem_cons_of_mem _ (best_mem current l _ hb)

theorem best_none (current : Option String) (l : List Candidate) (h : best current l = none) : l = [] := by
  cases l with
  | nil => rfl
  | cons x l =>
    simp only [best] at h
    cases hb : best current l with
    | none => rw [hb] at h; cases h
    | some d => rw [hb] at h; simp only at h; split at h <;> cases h

theorem nameLe_total (a b : String) : nameLe a b = true ∨ nameLe b a = true := by
  simp only [nameLe, Bool.not_eq_true', decide_eq_false_iff_not, List.not_lt]
  exact List.le_total _ _

theorem nameLe_trans {a b c : String} (h₁ : nameLe a b = true) (h₂ : nameLe b c = true) : nameLe a c = true := by
  simp only [nameLe, Bool.not_eq_true', decide_eq_false_iff_not, List.not_lt] at *
  exact List.le_trans h₁ h₂

theorem notAfter_total (current : Option String) (a b : Candidate) :
    notAfter current a b = true ∨ notAfter current b a = true := by
  simp only [notAfter]
  have := nameLe_total a.name b.name
  repeat' split
  all_goals simp_all
  all_goals omega

theorem notAfter_of_ne {current : Option String} {a b : Candidate} (h : a.compared ≠ b.compared) :
    notAfter current a b = decide (b.compared < a.compared) := by
  simp only [notAfter, h, ne_eq, not_false_eq_true, ite_true]

theorem notAfter_of_eq {current : Option String} {a b : Candidate} (h : a.compared = b.compared) :
    notAfter current a b = true ↔ current = some a.name ∨ (current ≠ some b.name ∧ nameLe a.name b.name = true) := by
  simp only [notAfter, h, ne_eq, not_true_eq_false, ite_false]
  repeat' split
  all_goals simp_all

theorem notAfter_trans {current : Option String} {a b c : Candidate} (h₁ : notAfter current a b = true)
    (h₂ : notAfter current b c = true) : notAfter current a c = true := by
  by_cases hab : a.compared = b.compared <;> by_cases hbc : b.compared = c.compared
  · rw [notAfter_of_eq hab] at h₁
    rw [notAfter_of_eq hbc] at h₂
    rw [notAfter_of_eq (hab.trans hbc)]
    rcases h₁ with h₁ | ⟨hb, h₁⟩
    · exact .inl h₁
    · rcases h₂ with h₂ | ⟨hc, h₂⟩
      · exact absurd h₂ hb
      · exact .inr ⟨hc, nameLe_trans h₁ h₂⟩
  · rw [notAfter_of_ne hbc, decide_eq_true_eq] at h₂
    rw [notAfter_of_ne (by omega), decide_eq_true_eq]; omega
  · rw [notAfter_of_ne hab, decide_eq_true_eq] at h₁
    rw [notAfter_of_ne (by omega), decide_eq_true_eq]; omega
  · rw [notAfter_of_ne hab, decide_eq_true_eq] at h₁
    rw [notAfter_of_ne hbc, decide_eq_true_eq] at h₂
    rw [notAfter_of_ne (by omega), decide_eq_true_eq]; omega

theorem notAfter_refl (current : Option String) (a : Candidate) : notAfter current a a = true := by
  rcases notAfter_total current a a with h | h <;> exact h

/-- The node that is best is not after any other. -/
theorem best_first (current : Option String) :
    ∀ (l : List Candidate) (c : Candidate), best current l = some c → ∀ d ∈ l, notAfter current c d = true
  | [], _, h => by cases h
  | x :: l, c, h => by
    intro d hd
    simp only [best] at h
    cases hb : best current l with
    | none =>
      rw [hb] at h; cases h
      rw [best_none current l hb] at hd
      rw [List.mem_singleton.mp hd]; exact notAfter_refl _ _
    | some b =>
      rw [hb] at h
      have ih := best_first current l b hb
      by_cases hn : notAfter current x b = true
      · simp only [hn, ite_true, Option.some.injEq] at h; subst h
        rcases List.mem_cons.mp hd with e | hd
        · rw [e]; exact notAfter_refl _ _
        · exact notAfter_trans hn (ih d hd)
      · simp only [hn, Bool.false_eq_true, ite_false, Option.some.injEq] at h; subst h
        rcases List.mem_cons.mp hd with e | hd
        · rw [e]; exact (notAfter_total current x b).resolve_left hn
        · exact ih d hd

theorem compared_le {current : Option String} {a b : Candidate} (h : notAfter current a b = true) :
    b.compared ≤ a.compared := by
  simp only [notAfter] at h
  split at h
  · have := of_decide_eq_true h; omega
  · omega

end PcmkVerif.Proofs.Placement
