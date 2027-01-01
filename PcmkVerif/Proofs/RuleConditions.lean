-- SPDX-License-Identifier: GPL-2.0-or-later
import PcmkVerif.Spec.RuleConditions
import PcmkVerif.Model.Rule
import PcmkVerif.Model.Rule.Expect
import PcmkVerif.Proofs.RuleDesign

/-!
# Rules: how conditions are combined, and resources and operations

The model combines conditions as documented (`isRuleEvaluator`) and evaluates resource and operation expressions so
(`isResourceEvaluator`, `isOperationEvaluator`).
-/

namespace PcmkVerif.Proofs.Rule

open PcmkVerif.Model PcmkVerif.Model.Date PcmkVerif.Model.Rule
open PcmkVerif.Proofs.Date

/-! ## Whether a condition passes does not depend on the time of the next change -/

mutual

/-- The outcome does not depend on the change that other conditions gave, and that one is replaced only by an
earlier one. -/
theorem evaluateCondition_offer (clock : Int) (input : RuleInput) (c : Condition) (next : Option Time) :
    (evaluateCondition clock input c next).map Prod.fst = (evaluateCondition clock input c none).map Prod.fst := by
  cases c with
  | rule op cs => simpa only [evaluateCondition] using evaluateConditions_offer clock input _ cs next
  | nodeAttribute e => simp only [evaluateCondition, Option.map_map]; rfl
  | date e => simp only [evaluateCondition]; rw [evaluate_offer]; rfl
  | resource e => rfl
  | operation e => rfl
  | other => rfl

theorem evaluateConditions_offer (clock : Int) (input : RuleInput) (any : Bool) (cs : List Condition)
    (next : Option Time) :
    (evaluateConditions clock input any cs next).map Prod.fst =
      (evaluateConditions clock input any cs none).map Prod.fst := by
  cases cs with
  | nil => rfl
  | cons c rest =>
    have h := evaluateCondition_offer clock input c next
    simp only [evaluateConditions]
    rcases h1 : evaluateCondition clock input c next with _ | ⟨p, t⟩ <;>
      rcases h2 : evaluateCondition clock input c none with _ | ⟨q, u⟩ <;> simp_all
    split
    · rfl
    · rw [evaluateConditions_offer clock input any rest t, evaluateConditions_offer clock input any rest u]

end

/-- Whether a condition passes, `none` if its evaluation never ends. -/
def conditionPasses (clock : Int) (input : RuleInput) (c : Condition) : Option Bool :=
  (evaluateCondition clock input c none).map Prod.fst

/-- Whether conditions pass together: any of them, or all. -/
def together (any : Bool) : List (Option Bool) → Option Bool
  | [] => some !any
  | none :: _ => none
  | some p :: rest => if p = any then some any else together any rest

theorem conditionPasses_rule (clock : Int) (input : RuleInput) (op : Attr) (cs : List Condition) :
    conditionPasses clock input (.rule op cs) =
      together (isNamed op "or") (cs.map (conditionPasses clock input)) := by
  simp only [conditionPasses, evaluateCondition]
  generalize isNamed op "or" = any
  induction cs with
  | nil => rfl
  | cons c rest ih =>
    simp only [evaluateConditions, List.map_cons]
    rcases h : evaluateCondition clock input c none with _ | ⟨p, t⟩
    · simp [conditionPasses, h, together]
    · simp only [conditionPasses, h, Option.map_some, together]
      split
      · rfl
      · rw [evaluateConditions_offer, ih]

theorem together_some (any : Bool) (l : List (Option Bool)) (h : none ∉ l) :
    together any l = some (if some any ∈ l then any else !any) := by
  induction l with
  | nil => simp [together]
  | cons p rest ih =>
    rcases p with _ | p
    · simp at h
    · simp only [List.mem_cons, not_or] at h
      simp only [together, ih h.2, List.mem_cons, Option.some.injEq]
      by_cases hp : p = any
      · simp [hp]
      · simp [hp, show ¬ any = p from fun h => hp h.symm]

/-! ## Combining conditions -/

/-- The attribute `boolean-op`. -/
def combineText : Option Spec.Rule.Combine → Attr
  | none => none
  | some .and => some "and".toList
  | some .or => some "or".toList

/-- A condition of the specification, whose expressions are any conditions of the model. -/
def conditionOf : Spec.Rule.Condition Condition → Condition
  | .expression e => e
  | .rule op cs => .rule (combineText op) (cs.map conditionOf)

/-- **The model combines conditions as documented.** -/
theorem isRuleEvaluator (clock : Int) (input : RuleInput) :
    Spec.Rule.IsRuleEvaluator (conditionPasses clock input) fun c => conditionPasses clock input (conditionOf c) := by
  intro c hv
  induction c using Spec.Rule.Condition.rec (motive_2 := fun cs => ∀ c ∈ cs, c.Valid (conditionPasses clock input) →
      ∃ b, conditionPasses clock input (conditionOf c) = some b ∧
        (b = true ↔ c.Satisfied fun e => conditionPasses clock input e = some true)) with
  | expression e =>
    simp only [Spec.Rule.Condition.Valid] at hv
    simp only [conditionOf, Spec.Rule.Condition.Satisfied]
    cases h : conditionPasses clock input e with
    | none => exact absurd h hv
    | some b => exact ⟨b, rfl, by simp⟩
  | nil => rename_i hc _; cases hc
  | cons c cs h1 h2 =>
    rename_i d hd hv
    rcases List.mem_cons.1 hd with h | h
    · subst h; exact h1 hv
    · exact h2 d h hv
  | rule op cs ih =>
    simp only [Spec.Rule.Condition.Valid] at hv
    have hends : none ∉ (cs.map conditionOf).map (conditionPasses clock input) := by
      simp only [List.map_map, List.mem_map, not_exists, not_and]
      intro d hd h
      obtain ⟨b, hb, _⟩ := ih d hd (hv.2 d hd)
      exact absurd (hb.symm.trans h) (by simp)
    have hmem : ∀ b : Bool, some b ∈ (cs.map conditionOf).map (conditionPasses clock input) ↔
        ∃ d, d ∈ cs ∧ (b = true ↔ d.Satisfied fun e => conditionPasses clock input e = some true) := by
      intro b
      simp only [List.map_map, List.mem_map, Function.comp]
      constructor
      · rintro ⟨d, hd, h⟩
        obtain ⟨b', hb, hs⟩ := ih d hd (hv.2 d hd)
        cases hb.symm.trans h
        exact ⟨d, hd, hs⟩
      · rintro ⟨d, hd, h⟩
        obtain ⟨b', hb, hs⟩ := ih d hd (hv.2 d hd)
        refine ⟨d, hd, ?_⟩
        rw [hb]; congr 1
        exact Bool.eq_iff_iff.2 (hs.trans h.symm)
    simp only [conditionOf, conditionPasses_rule, together_some _ _ hends]
    refine ⟨_, rfl, ?_⟩
    have all : ((if some false ∈ (cs.map conditionOf).map (conditionPasses clock input) then false else true) =
        true) ↔ ∀ d, d ∈ cs → d.Satisfied fun e => conditionPasses clock input e = some true := by
      rw [show ∀ p : Prop, [Decidable p] → ((if p then false else true) = true ↔ ¬ p) by
        intro p _; split <;> simp_all, hmem]
      simp
    rcases op with _ | _ | _
    · rw [show isNamed (combineText none) "or" = false by decide]
      simpa [Spec.Rule.Condition.Satisfied] using all
    · rw [show isNamed (combineText (some .and)) "or" = false by decide]
      simpa [Spec.Rule.Condition.Satisfied] using all
    · rw [show isNamed (combineText (some .or)) "or" = true by decide]
      rw [show ∀ p : Prop, [Decidable p] → ((if p then true else !true) = true ↔ p) by
        intro p _; split <;> simp_all, hmem]
      simp [Spec.Rule.Condition.Satisfied]

/-! ## What we expect of whole rules -/

theorem expect_orderIrrelevant (clock : Int) (input : RuleInput) :
    Expect.expectOrderIrrelevant fun c => conditionPasses clock input (conditionOf c) := by
  intro op cs ds hp hends
  have h1 : none ∉ (cs.map conditionOf).map (conditionPasses clock input) := by
    rw [List.map_map, List.mem_map]; rintro ⟨d, hd, h⟩; exact hends d hd h
  have hp' := (hp.map conditionOf).map (conditionPasses clock input)
  simp only [conditionOf, conditionPasses_rule]
  rw [together_some _ _ h1, together_some _ _ fun h => h1 (hp'.mem_iff.2 h)]
  simp only [hp'.mem_iff]

theorem expect_conditionNarrows (clock : Int) (input : RuleInput) :
    Expect.expectConditionNarrows fun c => conditionPasses clock input (conditionOf c) := by
  intro c cs _ hends
  have h1 : none ∉ ((c :: cs).map conditionOf).map (conditionPasses clock input) := by
    rw [List.map_map, List.mem_map]; rintro ⟨d, hd, h⟩; exact hends d hd h
  have h2 : none ∉ (cs.map conditionOf).map (conditionPasses clock input) :=
    fun h => h1 (by simp only [List.map_cons]; exact List.mem_cons_of_mem _ h)
  simp only [conditionOf, conditionPasses_rule]
  rw [together_some _ _ h1, together_some _ _ h2, together_some _ _ h1, together_some _ _ h2,
    show isNamed (combineText (some .and)) "or" = false by decide,
    show isNamed (combineText (some .or)) "or" = true by decide]
  simp only [List.map_cons, List.mem_cons]
  generalize conditionPasses clock input (conditionOf c) = x at *
  generalize (cs.map conditionOf).map (conditionPasses clock input) = l at *
  constructor
  · by_cases h : some false ∈ l <;> simp [h]
  · by_cases h : some true ∈ l <;> simp [h]

/-! ## Resources and operations -/

/-- A text of the configuration. -/
def text (s : Option String) : Attr := s.map String.toList

theorem text_eq (a b : Option String) : text a = text b ↔ a = b := by
  cases a <;> cases b <;> simp [text, String.toList_inj]

/-- **The model evaluates an `rsc_expression` as documented.** -/
theorem isResourceEvaluator (input : RuleInput) :
    Spec.Rule.IsResourceEvaluator fun e a => some (evaluateResource ⟨text e.standard, text e.provider, text e.type⟩
      { input with standard := text (some a.standard), provider := text a.provider, agent := text (some a.type) }) := by
  intro e a
  refine ⟨_, rfl, ?_⟩
  simp only [evaluateResource, text_eq, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq]
  rcases e with ⟨_ | s, _ | p, _ | t⟩ <;> simp [text, eq_comm, and_assoc]

theorem scan_spaces (k : Nat) (l : List Char) : scanLL (List.replicate k ' ' ++ l) = scanLL l ∧
    afterInteger (List.replicate k ' ' ++ l) = afterInteger l := by
  have : (List.replicate k ' ' ++ l).dropWhile isCSpace = l.dropWhile isCSpace := by
    induction k with
    | zero => simp
    | succ k ih => rw [List.replicate_succ, List.cons_append, List.dropWhile_cons_of_pos (by decide), ih]
  simp only [scanLL, afterInteger, this, and_self]

/-- **A timeout is read as documented.** -/
theorem readInterval_timeout (s : String) (ms : Nat) (h : Spec.Rule.IsTimeout s ms) :
    readInterval (some s.toList) = some (ms : Int) := by
  obtain ⟨before, after, n, unit, hu, rfl, hn, hms⟩ := h
  have hunit : ∃ us, unitMicroseconds unit.1.toList = some us ∧ us = unit.2 ∧ 1 ≤ unit.2 ∧
      unit.1.toList.head?.all (fun c => !(c.isDigit || c = '.' || isCSpace c)) = true := by
    simp only [Spec.Rule.units, List.mem_cons, List.not_mem_nil, or_false] at hu
    rcases hu with h | h | h | h | h | h | h | h | h | h | h <;> subst h <;> exact ⟨_, rfl, by decide, by decide, by decide⟩
  obtain ⟨us, h1, h2, h3, h4⟩ := hunit
  have hle : n ≤ ms * 1000 := by rw [← hn]; exact Nat.le_mul_of_pos_right _ h3
  have hlist : (String.ofList (List.replicate before ' ') ++ toString n ++ String.ofList (List.replicate after ' ')
      ++ unit.1).toList = List.replicate before ' ' ++ (Nat.toDigits 10 n ++ (List.replicate after ' ' ++ unit.1.toList)) := by
    simp [String.toList_append, Nat.repr, List.append_assoc]
  have hnd : NoDigit (List.replicate after ' ' ++ unit.1.toList) := by
    intro c hc
    cases after with
    | zero => simp only [List.replicate_zero, List.nil_append] at hc; rw [hc] at h4; simp_all
    | succ k => simp [List.replicate_succ] at hc; subst hc; decide
  have hdrop : ((List.replicate after ' ' ++ unit.1.toList).dropWhile fun c => c.isDigit || c = '.').dropWhile isCSpace =
      unit.1.toList := by
    have hend : unit.1.toList.dropWhile isCSpace = unit.1.toList := by
      cases hl : unit.1.toList with
      | nil => rfl
      | cons c l => rw [hl] at h4; exact List.dropWhile_cons_of_neg (by simp_all)
    cases after with
    | zero =>
      simp only [List.replicate_zero, List.nil_append]
      cases hl : unit.1.toList with
      | nil => rfl
      | cons c l =>
        rw [hl] at h4 hend
        rw [List.dropWhile_cons_of_neg (by simp_all), hend]
    | succ k =>
      rw [List.replicate_succ, List.cons_append, List.dropWhile_cons_of_neg (by decide), ← List.cons_append,
        ← List.replicate_succ]
      generalize k + 1 = m
      induction m with
      | zero => simpa using hend
      | succ k ih => rw [List.replicate_succ, List.cons_append, List.dropWhile_cons_of_pos (by decide), ih]
  obtain ⟨c, ds, hcons, hdig, _⟩ := digits_cons n
  have hP : (List.replicate before ' ' ++ (Nat.toDigits 10 n ++ (List.replicate after ' ' ++ unit.1.toList))).head? ≠
      some 'P' := by
    cases before with
    | zero => simp only [List.replicate_zero, List.nil_append, hcons]; intro h; simp at h; subst h; simp at hdig
    | succ k => simp [List.replicate_succ]
  have hs := scan_digits n (by omega) _ hnd
  rw [hlist]
  simp only [readInterval, hP, ↓reduceIte, readTimeout, timeoutUnit, scan_spaces, hs, hdrop, h1,
    show ¬ ((n : Int) < 0) by omega, Option.bind_some, Option.map_some, h2]
  have : (n : Int) * (unit.2 : Int) / 1000 = ms := by
    rw [← Int.natCast_mul, hn]; omega
  rw [this]
  simp only [uintMax, show ¬ ((ms : Int) < 0) by omega, ↓reduceIte]
  congr 1; omega

/-- **The model evaluates an `op_expression` as documented.** -/
theorem isOperationEvaluator (input : RuleInput) :
    Spec.Rule.IsOperationEvaluator fun e name interval =>
      some (evaluateOperation ⟨text (some e.name), text e.interval⟩
        { input with operationName := text (some name), interval := interval }) := by
  intro e name interval
  rcases e with ⟨ename, eint⟩
  refine ⟨fun h => ?_, fun h hi => ?_, fun h t ms hi ht => ?_⟩
  · simp only at h
    simp only [evaluateOperation]
    split
    · rfl
    · simp [text_eq, h]
  · simp only at h hi; subst h hi
    simp [evaluateOperation, text, readInterval]
  · simp only at h hi; subst h hi
    have := readInterval_timeout t ms ht
    simp only [evaluateOperation, text, Option.map_some, this]
    by_cases h : ms = interval
    · simp [h]
    · simp [h, show ¬ (ms : Int) = interval by omega]

end PcmkVerif.Proofs.Rule
