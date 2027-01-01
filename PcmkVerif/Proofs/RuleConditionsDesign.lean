-- SPDX-License-Identifier: GPL-2.0-or-later
import PcmkVerif.Proofs.RuleCompare
import PcmkVerif.Proofs.RuleConditions

/-!
# Rules: the model of whole rules has the design properties

The properties of `PcmkVerif.Model.Rule.Design` on combining conditions, and on node attributes, resources and
operations.
-/

namespace PcmkVerif.Proofs.Rule

open PcmkVerif.Model PcmkVerif.Model.Date PcmkVerif.Model.Rule PcmkVerif.Model.Rule.Design
open PcmkVerif.Proofs.Date

theorem isNamed_iff (a : Attr) (name : String) (h : name.toList.map Char.toLower = name.toList) :
    isNamed a name = true ↔ Named a name := by
  rcases a with _ | t <;> simp [isNamed, Named, strEqCasei, h]

/-! ## Combining conditions -/

/-- The times of the next change that are held before the first condition and after each that is evaluated. -/
def heldTimes (clock : Int) (input : RuleInput) (any : Bool) : List Condition → Option Time → List (Option Time)
  | [], next => [next]
  | c :: rest, next =>
    match evaluateCondition clock input c next with
    | none => [next]
    | some (passes, next') =>
      next :: if passes = any then [next'] else heldTimes clock input any rest next'

/-- **The model combines conditions as the code does**: for a rule each of whose conditions comes to an end. -/
theorem design_combined (clock : Int) (input : RuleInput) (op : Attr) (cs : List Condition) (next : Option Time)
    (passes : List Bool) (outcome : Bool) (after : Option Time)
    (hp : cs.map (conditionPasses clock input) = passes.map some)
    (h : evaluateCondition clock input (.rule op cs) next = some (outcome, after)) :
    let held := heldTimes clock input (isNamed op "or") cs next
    let c : Combined := ⟨op, passes, held.length - 1, held, outcome, after⟩
    held.head? = some next ∧ designCombine c ∧ designStopsEarly c := by
  have hor := isNamed_iff op "or" (by decide)
  simp only [evaluateCondition] at h
  have key : ∀ (any : Bool) (cs : List Condition) (next : Option Time) (passes : List Bool),
      cs.map (conditionPasses clock input) = passes.map some →
      evaluateConditions clock input any cs next = some (outcome, after) →
      let held := heldTimes clock input any cs next
      (outcome = if any ∈ passes then any else !any) ∧ held.head? = some next ∧ 1 ≤ held.length ∧
      held.length - 1 ≤ passes.length ∧ (∀ i, i + 1 < held.length - 1 → passes[i]? = some (!any)) ∧
      (held.length - 1 < passes.length → 0 < held.length - 1 ∧ passes[held.length - 1 - 1]? = some any) ∧
      held.getLast? = some after := by
    intro any cs
    induction cs with
    | nil =>
      intro next passes hp h
      have : passes = [] := by simpa using hp.symm
      subst this
      simp only [evaluateConditions, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      simp [heldTimes]
    | cons c cs ih =>
      intro next passes hp h
      rcases passes with _ | ⟨p, passes⟩
      · simp at hp
      simp only [List.map_cons, List.cons.injEq] at hp
      have hc : (evaluateCondition clock input c next).map Prod.fst = some p := by
        rw [evaluateCondition_offer]; exact hp.1
      rcases he : evaluateCondition clock input c next with _ | ⟨q, t⟩
      · simp [he] at hc
      simp only [he, Option.map_some, Option.some.injEq] at hc
      subst hc
      simp only [evaluateConditions, he] at h
      simp only [heldTimes, he]
      by_cases hq : q = any
      · subst hq
        simp only [↓reduceIte, Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        simp
      · simp only [hq, ↓reduceIte] at h ⊢
        obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := ih t passes hp.2 h
        generalize heldTimes clock input any cs t = held at *
        have hq' : q = !any := by cases q <;> cases any <;> simp_all
        refine ⟨?_, rfl, by simp, by simp; omega, ?_, ?_, ?_⟩
        · rw [h1]; simp [show ¬ any = q from fun h => hq h.symm]
        · intro i hi
          cases i with
          | zero => simp [hq']
          | succ i => simp only [List.getElem?_cons_succ]; exact h5 i (by simp at hi; omega)
        · intro hi
          simp only [List.length_cons] at hi ⊢
          obtain ⟨a, b⟩ := h6 (by omega)
          refine ⟨by omega, ?_⟩
          rw [show held.length + 1 - 1 - 1 = (held.length - 1 - 1) + 1 by omega, List.getElem?_cons_succ]; exact b
        · cases held with
          | nil => simp at h3
          | cons x l => simpa using h7
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := key _ cs next passes hp h
  refine ⟨h2, ⟨?_, ?_⟩, isNamed op "or", hor, h4, h5, h6, by simp only; omega, h7⟩ <;> intro hn <;> simp only at hn ⊢
  · rw [h1, hor.2 hn]; split <;> simp_all
  · rw [h1, show isNamed op "or" = false by rw [← Bool.not_eq_true]; exact mt hor.1 hn]; split <;> simp_all

theorem design_anyRule (clock : Int) (input : RuleInput) (rules : List Condition) (next after : Option Time)
    (passes : List Bool) (outcome : Bool) (hp : rules.map (conditionPasses clock input) = passes.map some)
    (h : evaluateRules clock input rules next = some (outcome, after)) : designAnyRule passes outcome := by
  rcases rules with _ | ⟨r, rules⟩
  · have : passes = [] := by simpa using hp.symm
    subst this
    simp only [evaluateRules, List.isEmpty_nil, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at h
    simp [designAnyRule, h.1]
  · have hne : passes ≠ [] := by rintro rfl; simp at hp
    simp only [evaluateRules, List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte] at h
    have := (design_combined clock input (some "or".toList) (r :: rules) next passes outcome after hp
      (by rw [evaluateCondition, show isNamed (some "or".toList) "or" = true by decide]; exact h)).2.1.1
      ⟨_, rfl, by decide⟩
    simp only at this
    simp [designAnyRule, this, hne]

theorem design_unknownCondition (clock : Int) (input : RuleInput) (element : String) (passes : Bool)
    (h : conditionPasses clock input .other = some passes) : designUnknownCondition element passes := by
  intro _
  simpa [conditionPasses, evaluateCondition] using h.symm

/-! ## Node attributes -/

/-- The evaluation of an `expression` as the design properties speak of it. -/
def testedOf (e : AttributeExpression) (input : RuleInput) (order : Int) (passes : Bool) : Tested where
  hasAttribute := e.name.isSome
  operationText := e.operation
  typeText := e.type
  sourceText := e.valueSource
  value := e.value
  operation := readOperation e.operation
  parameter := e.value.bind input.parameters
  metaAttribute := e.value.bind input.metaAttributes
  reference := referenceValue e.value e.valueSource input
  actual := e.name.bind (actualValue · input)
  type := readType e.type ((readOperation e.operation).getD .defined) (e.name.bind (actualValue · input))
    (referenceValue e.value e.valueSource input)
  order := order
  passes := passes

theorem readOperation_iff (a : Attr) (o : AttributeOperation) : readOperation a = some o ↔ Named a o.name := by
  rcases a with _ | t
  · simp [readOperation, isNamed, Named]
  · have hl : ∀ o : AttributeOperation, o.name.toList.map Char.toLower = o.name.toList := by
      intro o; cases o <;> decide
    have hn : ∀ o : AttributeOperation, isNamed (some t) o.name = (t.map Char.toLower == o.name.toList) := by
      intro o; simp [isNamed, strEqCasei, hl]
    simp only [readOperation, hn, Named, Option.some.injEq, exists_eq_left']
    generalize t.map Char.toLower = u
    constructor
    · intro h; simpa using List.find?_some h
    · rintro rfl; cases o <;> decide

theorem design_attributeOperation (e : AttributeExpression) (input : RuleInput) (order : Int) (passes : Bool)
    (h : evaluateAttribute e input = some passes) : designAttributeOperation (testedOf e input order passes) := by
  refine ⟨fun o => readOperation_iff _ _, fun h' => ?_⟩
  simp only [testedOf] at h' ⊢
  simp only [evaluateAttribute] at h
  rcases hn : e.name with _ | n <;> rcases ho : readOperation e.operation with _ | o <;> simp_all

theorem design_reference (e : AttributeExpression) (input : RuleInput) (order : Int) (passes : Bool) :
    designReference (testedOf e input order passes) := by
  have hp := isNamed_iff e.valueSource "param" (by decide)
  have hm := isNamed_iff e.valueSource "meta" (by decide)
  have hdiff : Named e.valueSource "param" → ¬ Named e.valueSource "meta" := by
    rintro ⟨t, ht, h1⟩ ⟨u, hu, h2⟩
    rw [ht] at hu; cases hu
    exact absurd (h1.symm.trans h2) (by decide)
  simp only [designReference, testedOf]
  rcases hv : e.value with _ | _ | ⟨c, cs⟩
  · simp [referenceValue]
  · simp [referenceValue]
  · simp only [referenceValue]
    refine ⟨by simp, fun _ _ => ⟨fun h => ?_, fun h => ?_, fun h h' => ?_⟩⟩
    · simp [hp.2 h]
    · simp [hm.2 h, mt hp.1 fun h' => hdiff h' h]
    · simp [mt hp.1 h, mt hm.1 h']

theorem design_type (e : AttributeExpression) (input : RuleInput) (order : Int) (passes : Bool) :
    designType (testedOf e input order passes) := by
  have n1 := isNamed_iff e.type "string" (by decide)
  have n2 := isNamed_iff e.type "integer" (by decide)
  have n3 := isNamed_iff e.type "number" (by decide)
  have n4 := isNamed_iff e.type "version" (by decide)
  refine ⟨fun h => ?_, fun h => ⟨fun h' => ?_, fun h' => ?_⟩⟩ <;> simp only [testedOf] at h ⊢
  · simp only [readType, h, ↓reduceIte, n1, n2, n3, n4]
    refine ⟨fun name hn => ?_, fun hu k name hk => ?_⟩
    · split at hn
      · cases hn; simp_all
      · split at hn
        · cases hn; simp_all
        · split at hn
          · cases hn; simp_all
          · split at hn
            · cases hn; simp_all
            · cases hn
    · (repeat' split at hu) <;> first | (cases hu; done) | skip
      cases k <;> cases hk <;> simp_all
  · simp only [testedOf] at h'
    simp only [readType, h, ↓reduceIte]
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h'
    rcases h' with h' | h' | h' | h' <;> simp [h', Option.any_eq_true] <;> congr
  · simp only [testedOf] at h'
    simp only [readType, h, ↓reduceIte]
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h'
    rcases h' with h' | h' <;> simp [h']

theorem operationPasses_cases (op : AttributeOperation) (type : ComparedAs) (actual reference : Option (List Char))
    (order : Int) (passes : Bool) (h : operationPasses op type actual reference = some passes)
    (ho : ∀ a b, actual = some a → reference = some b →
      compareTexts type a b = some order ∨ op ∈ [.defined, .notDefined]) :
    let equal := (actual = none ∧ reference = none) ∨ (actual ≠ none ∧ reference ≠ none ∧ order = 0)
    let both := actual ≠ none ∧ reference ≠ none
    match op with
    | .defined => passes = true ↔ actual ≠ none
    | .notDefined => passes = true ↔ actual = none
    | .eq => passes = true ↔ equal
    | .ne => passes = true ↔ ¬ equal
    | .lt => passes = true ↔ both ∧ order < 0
    | .lte => passes = true ↔ both ∧ order ≤ 0
    | .gt => passes = true ↔ both ∧ 0 < order
    | .gte => passes = true ↔ both ∧ 0 ≤ order := by
  rcases actual with _ | a <;> rcases reference with _ | r
  · cases op <;> simp [operationPasses, compareByType] at h ⊢ <;> first | exact h | exact h.symm | (cases passes <;> simp_all)
  · cases op <;> simp [operationPasses, compareByType] at h ⊢ <;> first | exact h | exact h.symm | (cases passes <;> simp_all)
  · cases op <;> simp [operationPasses, compareByType] at h ⊢ <;> first | exact h | exact h.symm | (cases passes <;> simp_all)
  · rcases ho a r rfl rfl with hk | hk
    · cases op <;> simp [operationPasses, compareByType, hk] at h ⊢ <;>
        first | exact h | exact h.symm | (subst h; simp; done) | (cases passes <;> simp_all)
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
      rcases hk with rfl | rfl <;> simp [operationPasses] at h ⊢ <;> first | exact h | exact h.symm | (cases passes <;> simp_all)

/-- `order` is how the values compare, if there are both. -/
theorem design_passes (e : AttributeExpression) (input : RuleInput) (order : Int) (passes : Bool)
    (h : evaluateAttribute e input = some passes)
    (ho : ∀ a b, (testedOf e input order passes).actual = some a → (testedOf e input order passes).reference = some b →
      compareTexts (testedOf e input order passes).type a b = some order ∨
        readOperation e.operation ∈ [some .defined, some .notDefined]) :
    designPasses (testedOf e input order passes) := by
  intro hname
  simp only [testedOf] at hname ho ⊢
  obtain ⟨n, hn⟩ := Option.isSome_iff_exists.1 hname
  rcases hop : readOperation e.operation with _ | op
  · simp
  · simp only [evaluateAttribute, hn, hop] at h
    simp only [hn, hop, Option.bind_some, Option.getD_some] at ho ⊢
    have := operationPasses_cases op _ _ _ order passes h (by simpa using ho)
    cases op <;> simpa using this

/-! ## Comparing -/

theorem compareCasei_first (same a b : List Char) :
    ∀ x y : List Char, x.map Char.toLower = same ++ a → y.map Char.toLower = same ++ b →
      (a = [] → b ≠ [] → compareCasei x y < 0) ∧ (b = [] → a ≠ [] → 0 < compareCasei x y) ∧
      (∀ p q a' b', a = p :: a' → b = q :: b' → p.toNat < q.toNat → compareCasei x y < 0) ∧
      (∀ p q a' b', a = p :: a' → b = q :: b' → q.toNat < p.toNat → 0 < compareCasei x y) := by
  induction same with
  | nil =>
    intro x y hx hy
    simp only [List.nil_append] at hx hy
    subst hx hy
    rcases x with _ | ⟨c, x⟩ <;> rcases y with _ | ⟨d, y⟩ <;> simp [compareCasei]
    constructor <;> rintro p q a' b' rfl rfl rfl rfl h
    · rw [show threeWay (c.toLower.toNat : Int) d.toLower.toNat = -1 by simp only [threeWay]; rw [ite_eq_left (by omega)]]
      simp
    · rw [show threeWay (c.toLower.toNat : Int) d.toLower.toNat = 1 by
        simp only [threeWay]; rw [ite_eq_right (by omega), ite_eq_left (by omega)]]
      simp
  | cons z same ih =>
    intro x y hx hy
    rcases x with _ | ⟨c, x⟩
    · simp at hx
    rcases y with _ | ⟨d, y⟩
    · simp at hy
    simp only [List.map_cons, List.cons_append, List.cons.injEq] at hx hy
    have : compareCasei (c :: x) (d :: y) = compareCasei x y := by
      simp [compareCasei, hx.1, hy.1, threeWay]
    rw [this]
    exact ih x y hx.2 hy.2

/-- Two values compared by the model as the design properties speak of it. -/
def orderedOf (a b : List Char) (type : ComparedAs) : Ordered where
  first := a
  second := b
  type := type
  integers := ((match scanLL a with | .ok n => some n | _ => none), (match scanLL b with | .ok n => some n | _ => none))
  numbers := if scanNumber a = .refused ∨ scanNumber b = .refused then none
    else some (compareNumbers (scanNumber a) (scanNumber b))
  strings := compareCasei a b
  order := compareTexts type a b

theorem design_strings (a b : List Char) (type : ComparedAs) : designStrings (orderedOf a b type) :=
  fun same x y hx hy => compareCasei_first same x y a b hx hy

theorem design_order (a b : List Char) (type : ComparedAs) : designOrder (orderedOf a b type) := by
  refine ⟨compareCasei_eq a b, ?_, ?_, ?_, ?_⟩ <;> intro h <;> simp only [orderedOf] at h ⊢ <;> subst h
  · exact ⟨_, rfl, Iff.rfl, Iff.rfl⟩
  · simp only [compareTexts]
    rcases scanLL a with m | _ | _ <;> rcases scanLL b with n | _ | _ <;>
      first
      | exact ⟨_, rfl, Iff.rfl, Iff.rfl⟩
      | (refine ⟨_, rfl, ?_, ?_⟩ <;> simp only [threeWay] <;> (repeat' split) <;> omega)
  · simp only [compareTexts]
    split
    · exact ⟨_, rfl, by simp [SameSign]⟩
    · exact ⟨_, rfl, by simp [SameSign]⟩
  · rfl

/-! ## Integers at the start of a text -/

theorem cspace_iff (c : Char) : isCSpace c = true ↔ c ∈ [' ', '\t', '\n', '\x0B', '\x0C', '\r'] := by
  simp [isCSpace, or_assoc]

/-- White space, a sign and digits are read off a text one after the other. -/
theorem split_parts (space sign digits after : List Char)
    (hs : ∀ c ∈ space, c ∈ [' ', '\t', '\n', '\x0B', '\x0C', '\r']) (hg : sign ∈ [[], ['+'], ['-']])
    (hne : digits ≠ []) (hd : ∀ c ∈ digits, c.isDigit) (ha : NoDigit after) :
    splitSign ((space ++ sign ++ digits ++ after).dropWhile isCSpace) =
        (decide (sign = ['-']), digits ++ after) ∧
      (digits ++ after).takeWhile Char.isDigit = digits ∧ (digits ++ after).dropWhile Char.isDigit = after := by
  obtain ⟨d, ds, rfl⟩ := List.exists_cons_of_ne_nil hne
  have f := digit_facts (hd d (by simp))
  refine ⟨?_, takeWhile_num hd ha, ?_⟩
  · rw [List.append_assoc, List.append_assoc, List.dropWhile_append_of_pos fun c hc => (cspace_iff c).2 (hs c hc)]
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl
    · rw [List.nil_append, List.cons_append, List.dropWhile_cons_of_neg (by simp [f.1])]
      unfold splitSign; split <;> simp_all
    · rw [List.cons_append, List.dropWhile_cons_of_neg (by decide)]; rfl
    · rw [List.cons_append, List.dropWhile_cons_of_neg (by decide)]; rfl
  · rw [List.dropWhile_append_of_pos hd]
    cases after with
    | nil => rfl
    | cons x xs => exact List.dropWhile_cons_of_neg (by simp [ha x (by simp)])

theorem noInteger_scan (t : List Char) (h : NoInteger t) : scanLL t = .einval := by
  have hdigits := h (t.takeWhile isCSpace)
    (match t.dropWhile isCSpace with | '-' :: _ => ['-'] | '+' :: _ => ['+'] | _ => [])
    ((splitSign (t.dropWhile isCSpace)).2.takeWhile Char.isDigit)
    ((splitSign (t.dropWhile isCSpace)).2.dropWhile Char.isDigit) ?_ ?_ ?_ ?_
  · simp only [scanLL, hdigits]; rfl
  · rw [List.append_assoc, List.takeWhile_append_dropWhile]
    conv => lhs; rw [← List.takeWhile_append_dropWhile (p := isCSpace) (l := t)]
    rw [List.append_assoc]
    congr 1
    unfold splitSign
    split <;> simp_all
  · intro c hc; exact (cspace_iff c).1 (List.all_eq_true.1 List.all_takeWhile c hc)
  · split <;> simp
  · intro c hc; exact List.all_eq_true.1 List.all_takeWhile c hc

/-! ## Zeros -/

theorem ofDigits_zero (l : List Char) (hl : ∀ c ∈ l, c.isDigit) :
    Nat.ofDigitChars 10 l 0 = 0 ↔ ∀ c ∈ l, c = '0' := by
  have gen : ∀ (l : List Char) (n : Nat), (∀ c ∈ l, c.isDigit) →
      (Nat.ofDigitChars 10 l n = 0 ↔ n = 0 ∧ ∀ c ∈ l, c = '0') := by
    intro l
    induction l with
    | nil => intro n _; simp [Nat.ofDigitChars]
    | cons c l ih =>
      intro n h
      rw [Nat.ofDigitChars_cons, ih _ fun x hx => h x (List.mem_cons_of_mem _ hx)]
      have hc : c.toNat - '0'.toNat = 0 ↔ c = '0' := by
        have hd := h c (by simp)
        simp only [Char.isDigit, Bool.and_eq_true, decide_eq_true_eq, ge_iff_le, UInt32.le_iff_toNat_le] at hd
        simp at hd
        have e1 : c.toNat = c.val.toNat := rfl
        have e2 : '0'.toNat = 48 := rfl
        rw [Char.ext_iff, ← UInt32.toNat_inj]
        show _ ↔ c.val.toNat = 48
        omega
      simp only [List.mem_cons, forall_eq_or_imp, ← hc]
      constructor
      · rintro ⟨a, b⟩; exact ⟨by omega, by omega, b⟩
      · rintro ⟨a, b, c⟩; exact ⟨by omega, c⟩
  simpa using gen l 0 hl

/-- A number as a text, and nothing after it: white space, a sign, digits, decimals after a point, and an exponent,
of which everything but some digits may be missing. -/
structure NumberText where
  space : List Char
  sign : List Char
  whole : List Char
  decimals : Option (List Char)
  exponent : Option (Char × List Char × List Char)

/-- The text that it is. -/
def NumberText.text (n : NumberText) : List Char :=
  n.space ++ (n.sign ++ (n.whole ++ ((n.decimals.elim [] ('.' :: ·)) ++
    n.exponent.elim [] fun (e, sign, digits) => e :: (sign ++ digits))))

/-- Its parts are what they have to be. -/
def NumberText.Valid (n : NumberText) : Prop :=
  (∀ c ∈ n.space, isCSpace c) ∧ n.sign ∈ [[], ['+'], ['-']] ∧ (∀ c ∈ n.whole, c.isDigit) ∧
  (∀ d ∈ n.decimals, ∀ c ∈ d, c.isDigit) ∧ n.whole ++ n.decimals.getD [] ≠ [] ∧
  ∀ x ∈ n.exponent, x.1 ∈ ['e', 'E'] ∧ x.2.1 ∈ [[], ['+'], ['-']] ∧ x.2.2 ≠ [] ∧ ∀ c ∈ x.2.2, c.isDigit

/-- White space and a sign are read off a text one after the other. -/
theorem split_sign (space sign : List Char) (c : Char) (body : List Char) (hs : ∀ x ∈ space, isCSpace x)
    (hg : sign ∈ [[], ['+'], ['-']]) (hc : isCSpace c = false) (hp : c ≠ '+') (hm : c ≠ '-') :
    (splitSign ((space ++ (sign ++ c :: body)).dropWhile isCSpace)).2 = c :: body := by
  rw [List.dropWhile_append_of_pos hs]
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl
  · rw [List.nil_append, List.dropWhile_cons_of_neg (by simp [hc])]
    unfold splitSign; split <;> simp_all
  · rw [List.cons_append, List.dropWhile_cons_of_neg (by decide)]; rfl
  · rw [List.cons_append, List.dropWhile_cons_of_neg (by decide)]; rfl

theorem readDecimals_none (l : List Char) (h : l.head? ≠ some '.') : readDecimals l = ([], l) := by
  unfold readDecimals; split <;> simp_all

theorem design_zero (n : NumberText) (h : n.Valid) :
    designZero n.text (decide (∀ c ∈ n.whole ++ n.decimals.getD [], c = '0'))
      (decide (scanNumber n.text = .refused)) := by
  obtain ⟨space, sign, whole, decimals, exponent⟩ := n
  obtain ⟨hs, hg, hw, hd, hne, hx⟩ := h
  simp only at hs hg hw hd hne hx
  intro hz
  simp only [decide_eq_true_eq] at hz ⊢
  let E : List Char := exponent.elim [] fun (e, sign, digits) => e :: (sign ++ digits)
  let D : List Char := decimals.elim [] ('.' :: ·)
  let X : List Char := exponent.elim [] fun (_, sign, digits) => sign ++ digits
  have hE : NoDigit E ∧ E.head? ≠ some '.' := by
    rcases exponent with _ | ⟨e, s, ds⟩
    · simp [E, NoDigit]
    · have he := (hx _ rfl).1
      simp only [List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with rfl | rfl <;> simp [E, NoDigit]
  have drop : ∀ a b : List Char, (∀ c ∈ a, c.isDigit) → NoDigit b → (a ++ b).dropWhile Char.isDigit = b := by
    intro a b ha hb
    rw [List.dropWhile_append_of_pos ha]
    cases b with
    | nil => rfl
    | cons x xs => exact List.dropWhile_cons_of_neg (by simp [hb x (by simp)])
  have take : ∀ a b : List Char, (∀ c ∈ a, c.isDigit) → NoDigit b → (a ++ b).takeWhile Char.isDigit = a :=
    fun a b ha hb => takeWhile_num ha hb
  have hDE : NoDigit (D ++ E) := by
    rcases decimals with _ | d
    · exact hE.1
    · simp [D, NoDigit]
  have hread : readDecimals (D ++ E) = (decimals.getD [], E) := by
    rcases decimals with _ | d
    · simp only [D, Option.elim_none, List.nil_append, Option.getD_none]
      exact readDecimals_none _ hE.2
    · simp only [D, Option.elim_some, List.cons_append, Option.getD_some, readDecimals]
      rw [take d E (hd d rfl) hE.1, drop d E (hd d rfl) hE.1]
  have hexp : (readExponent E).2 = X := by
    rcases exponent with _ | ⟨e, s, ds⟩
    · rfl
    · obtain ⟨he, hs', hds, hdd⟩ := hx _ rfl
      simp only at he hs' hds hdd
      obtain ⟨d, ds, rfl⟩ := List.exists_cons_of_ne_nil hds
      have f := digit_facts (hdd d (by simp))
      have h1 := split_sign [] s d ds (by simp) hs' f.1 f.2.2.1 f.2.1
      have h2 : (splitSign (s ++ d :: ds)).2 = d :: ds := by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hs'
        rcases hs' with rfl | rfl | rfl
        · rw [List.nil_append, List.nil_append, List.dropWhile_cons_of_neg (by simp [f.1])] at h1
          exact h1
        · rfl
        · rfl
      have h3 := take (d :: ds) [] hdd (by simp [NoDigit])
      rw [List.append_nil] at h3
      simp only [List.mem_cons, List.not_mem_nil, or_false] at he
      simp only [E, X, Option.elim_some, readExponent, h2, h3]
      rw [ite_eq_left ⟨he, by simp⟩]
      simp
  have hbody : ∃ c body, whole ++ (D ++ E) = c :: body ∧ isCSpace c = false ∧ c ≠ '+' ∧ c ≠ '-' := by
    rcases whole with _ | ⟨c, cs⟩
    · rcases decimals with _ | d
      · simp at hne
      · exact ⟨'.', d ++ E, rfl, by decide, by decide, by decide⟩
    · have f := digit_facts (hw c (by simp))
      exact ⟨c, _, rfl, f.1, f.2.2.1, f.2.1⟩
  obtain ⟨c, body, hb, hb1, hb2, hb3⟩ := hbody
  have ht : NumberText.text ⟨space, sign, whole, decimals, exponent⟩ = space ++ (sign ++ (whole ++ (D ++ E))) := rfl
  have hun : (splitSign ((space ++ (sign ++ (whole ++ (D ++ E)))).dropWhile isCSpace)).2 = whole ++ (D ++ E) := by
    rw [hb]; exact split_sign space sign c body hs hg hb1 hb2 hb3
  have hdig : ∀ x ∈ whole ++ decimals.getD [], x.isDigit := by
    intro x hx'; rw [hz x hx']; decide
  have hmant := (ofDigits_zero _ hdig).2 hz
  have hnil : ¬ (whole = [] ∧ decimals.getD [] = []) := fun ⟨a, b⟩ => hne (by rw [a, b]; rfl)
  have hscan : scanNumber (space ++ (sign ++ (whole ++ (D ++ E)))) = .refused ↔
      (space ++ sign ≠ [] ∨ ∃ x ∈ X, x ≠ '0') := by
    simp only [scanNumber, hun, take whole _ hw hDE, drop whole _ hw hDE, hread, hexp, hnil, ↓reduceIte, hmant,
      Int.ofNat_zero, true_and]
    have hlen : (whole ++ (D ++ E)).length ≠ (space ++ (sign ++ (whole ++ (D ++ E)))).length ↔ space ++ sign ≠ [] := by
      rw [← List.length_pos_iff]; simp only [List.length_append]; omega
    have hany : (X.any fun x => decide (x ≠ '0')) = true ↔ ∃ x ∈ X, x ≠ '0' := by simp
    rw [← hlen, ← hany]
    split
    · rename_i h'; exact ⟨fun _ => h', fun _ => rfl⟩
    · rename_i h'; exact ⟨nofun, fun h => absurd h h'⟩
  rw [ht, hscan]
  have hX : ∀ x ∈ X, x ∈ E ∧ (x ∈ ['0', '.', 'e', 'E'] → x = '0') := by
    intro x hx'
    rcases exponent with _ | ⟨e, s, ds⟩
    · simp [X] at hx'
    · obtain ⟨_, hs', _, hdd⟩ := hx _ rfl
      simp only at hs' hdd
      refine ⟨List.mem_cons_of_mem _ hx', fun hm => ?_⟩
      simp only [X, Option.elim_some, List.mem_append] at hx'
      have hnot : x ≠ '.' ∧ x ≠ 'e' ∧ x ≠ 'E' := by
        rcases hx' with hx' | hx'
        · simp only [List.mem_cons, List.not_mem_nil, or_false] at hs'
          rcases hs' with rfl | rfl | rfl <;> simp at hx' <;> subst hx' <;> decide
        · have := hdd x hx'
          refine ⟨?_, ?_, ?_⟩ <;> rintro rfl <;> exact absurd this (by decide)
      simpa [hnot] using hm
  constructor
  · rintro (h' | ⟨x, h1, h2⟩)
    · obtain ⟨x, l, hl⟩ := List.exists_cons_of_ne_nil h'
      have hm : x ∈ space ++ sign := by rw [hl]; simp
      refine ⟨x, by rw [← List.append_assoc]; exact List.mem_append_left _ hm, fun hin => ?_⟩
      rcases List.mem_append.1 hm with hm | hm
      · have := hs x hm
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hin
        rcases hin with rfl | rfl | rfl | rfl <;> exact absurd this (by decide)
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
        rcases hg with rfl | rfl | rfl <;> simp at hm <;> subst hm <;> exact absurd hin (by decide)
    · exact ⟨x, by simp [(hX x h1).1], fun hin => h2 ((hX x h1).2 hin)⟩
  · rintro ⟨x, h1, h2⟩
    have zero_in : x ≠ '0' := by rintro rfl; exact h2 (by simp)
    simp only [List.mem_append] at h1
    rcases h1 with h1 | h1 | h1 | h1 | h1
    · left; intro h'; simp [(List.append_eq_nil_iff.1 h').1] at h1
    · left; intro h'; simp [(List.append_eq_nil_iff.1 h').2] at h1
    · exact absurd (hz x (List.mem_append_left _ h1)) zero_in
    · rcases decimals with _ | d
      · simp [D] at h1
      · simp only [D, Option.elim_some, List.mem_cons] at h1
        rcases h1 with rfl | h1
        · exact absurd (by decide) h2
        · exact absurd (hz x (List.mem_append_right _ h1)) zero_in
    · rcases exponent with _ | ⟨e, s, ds⟩
      · simp [E] at h1
      · simp only [E, Option.elim_some, List.mem_cons] at h1
        rcases h1 with rfl | h1
        · have he := (hx _ rfl).1
          simp only [List.mem_cons, List.not_mem_nil, or_false] at he
          rcases he with he | he <;> exact absurd (by simp [he]) h2
        · exact .inr ⟨x, h1, zero_in⟩

/-! ## Versions -/

theorem skipDot_after (l : List Char) : AfterPart l (skipDot l) := by
  refine ⟨?_, ?_, ?_⟩
  · rintro (rfl | rfl) <;> rfl
  · rintro t ht rfl
    obtain ⟨c, cs, rfl⟩ := List.exists_cons_of_ne_nil ht
    rfl
  · intro h1 h2
    unfold skipDot
    split <;> simp_all

theorem design_versionPart (rest : Option (List Char)) :
    designVersionPart ⟨rest, (versionPart rest).1, (versionPart rest).2⟩ := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rintro rfl; exact ⟨rfl, rfl⟩
  · rintro rfl; exact ⟨rfl, rfl⟩
  · rintro t rfl hne hno
    obtain ⟨c, cs, rfl⟩ := List.exists_cons_of_ne_nil hne
    simp only [versionPart, noInteger_scan _ hno]
    exact ⟨trivial, skipDot_after _⟩
  · rintro space sign digits after rfl hs hg hne hd ha n hn
    have ha' : NoDigit after := fun c hc => ha c hc
    obtain ⟨h1, h2, h3⟩ := split_parts space sign digits after hs hg hne hd ha'
    have hv : ∀ t, t ≠ [] → scanLL t = .ok (if sign = ['-'] then -n else n) → afterInteger t = after →
        versionPart (some t) = (if sign = ['-'] then -n else n, skipDot after) := by
      intro t ht hs ha
      obtain ⟨c, cs, rfl⟩ := List.exists_cons_of_ne_nil ht
      simp only [versionPart, hs, ha, castInt]
      have : 0 ≤ n := Int.natCast_nonneg _
      congr 1
      split <;> omega
    rw [hv _ (by simp [hne]) ?_ (by simp only [afterInteger, h1, h3])]
    · exact ⟨rfl, skipDot_after _⟩
    · have : digits.isEmpty = false := by simpa using hne
      have hn0 : 0 ≤ n := Int.natCast_nonneg _
      simp only [scanLL, h1, h2, scanDigits, this, Bool.false_eq_true, ↓reduceIte, decide_eq_true_eq]
      rw [ite_eq_right]
      simp only [llongMin, llongMax]
      show ¬ ((if sign = ['-'] then -n else n) < _ ∨ (if sign = ['-'] then -n else n) > _)
      split <;> omega

theorem afterInteger_length (t : List Char) : (afterInteger t).length ≤ t.length := by
  have hs : ∀ l : List Char, (splitSign l).2.length ≤ l.length := by
    intro l; unfold splitSign; split <;> simp
  exact Nat.le_trans (List.dropWhile_sublist _).length_le
    (Nat.le_trans (hs _) (List.dropWhile_sublist _).length_le)

theorem skipDot_size (t : List Char) :
    restSize (skipDot t) ≤ t.length + 1 ∧ (restSize (skipDot t) = t.length + 1 → skipDot t = some t) := by
  unfold skipDot
  split <;> simp [restSize]

/-- What is left of a version after a step is shorter, or the same. -/
theorem versionPart_size (rest : Option (List Char)) :
    restSize (versionPart rest).2 ≤ restSize rest ∧
      (restSize (versionPart rest).2 = restSize rest → (versionPart rest).2 = rest) := by
  have shorter : ∀ t u : List Char, u <:+ t → restSize (skipDot u) ≤ t.length + 1 ∧
      (restSize (skipDot u) = t.length + 1 → skipDot u = some t) := by
    intro t u hu
    have h1 := skipDot_size u
    have h2 := hu.length_le
    refine ⟨by omega, fun h => ?_⟩
    have : u = t := hu.eq_of_length (by omega)
    subst this; exact h1.2 h
  have hsuf : ∀ t, afterInteger t <:+ t := by
    intro t
    have hs : ∀ l : List Char, (splitSign l).2 <:+ l := by
      intro l; unfold splitSign; split <;> simp
    exact (List.dropWhile_suffix _).trans ((hs _).trans (List.dropWhile_suffix _))
  rcases rest with _ | _ | ⟨c, cs⟩
  · simp [versionPart]
  · simp [versionPart, restSize]
  · simp only [versionPart]
    split
    · exact shorter _ _ (hsuf _)
    · exact shorter _ _ (List.suffix_refl _)
    · exact shorter _ _ (hsuf _)

theorem design_versionStep (a b : Option (List Char)) :
    designVersionStep ⟨a, (versionPart a).1, (versionPart a).2⟩ ⟨b, (versionPart b).1, (versionPart b).2⟩
      (compareRests (versionPart a).2 (versionPart b).2) (compareRests a b) := by
  refine ⟨?_, fun h => ⟨fun h' => ?_, fun h' => ?_, fun h' => ?_⟩⟩
  · rintro ⟨rfl, rfl⟩; rw [compareRests]; simp
  all_goals simp only at h h' ⊢
  all_goals have hne : ¬ (a = none ∧ b = none) := fun ⟨x, y⟩ => h.elim (· x) (· y)
  · rw [compareRests]; simp [hne, h']
  · rw [compareRests]; simp [hne, h', show ¬ (versionPart a).1 < (versionPart b).1 by omega]
  · conv => lhs; rw [compareRests]
    simp only [hne, h', Int.lt_irrefl, ↓reduceIte]
    have ha := versionPart_size a
    have hb := versionPart_size b
    split
    · rfl
    · rename_i hs
      have e1 := ha.2 (by omega)
      have e2 := hb.2 (by omega)
      rw [e1, e2, compareRests]
      simp [hne, h', e1, e2]

theorem design_versionStuck (a b : Option (List Char)) : designVersionStuck a b (compareRests a b) := by
  intro h ha hb
  have part : ∀ r : Option (List Char), (∀ t, r = some t → Stuck t) → versionPart r = (0, r) := by
    intro r hr
    rcases r with _ | t
    · rfl
    · obtain ⟨h1, h2, h3⟩ := hr t rfl
      have hp := (design_versionPart (some t)).2.2.1 t rfl h1 h3
      simp only at hp
      exact Prod.ext hp.1 (hp.2.2.2 h1 h2)
  have hne : ¬ (a = none ∧ b = none) := by
    rintro ⟨rfl, rfl⟩
    rcases h with ⟨_, h, _⟩ | ⟨_, h, _⟩ <;> cases h
  rw [compareRests]
  simp [hne, part a ha, part b hb]

/-! ## Submatches -/

/-- A submatch as the design properties speak of it: a text, `none` if it took no part. -/
def submatchOf (id : List Char) (p : Int × Int) : Option (List Char) :=
  if p.1 < 0 then none else some ((id.drop p.1.toNat).take (p.2 - p.1).toNat)

theorem submatchText_design (id : List Char) (subs : List (Int × Int)) (n : Nat) :
    submatchText id subs n = (((subs.map (submatchOf id))[n]?).join).getD [] := by
  simp only [submatchText, List.getElem?_map]
  rcases subs[n]? with _ | ⟨a, b⟩
  · rfl
  · simp only [submatchOf, Option.map_some]
    by_cases h : a < 0
    · simp [h]
    · by_cases h' : b ≤ a
      · simp [h, h', show (b - a).toNat = 0 by omega]
      · simp [h, h']

theorem design_submatches (id : Attr) (subs : List (Int × Int)) (pieces : List (Char ⊕ Nat)) (t : List Char) :
    designSubmatches (decide (id ≠ none ∧ id ≠ some [])) (subs.map (submatchOf (id.getD []))) pieces t
      (replaceSubmatches t id subs) := by
  intro hd hp ht
  refine ⟨fun h => ?_, fun h => ?_⟩
  · simp only [ne_eq, decide_eq_true_eq] at h
    rcases id with _ | _ | ⟨c, cs⟩
    · simp at h
    · simp at h
    · simp only [replaceSubmatches, Option.getD_some]
      subst ht
      induction pieces with
      | nil => rfl
      | cons p pieces ih =>
        have ih' := ih (fun d h => hd d (List.mem_cons_of_mem _ h))
          (fun l r h => hp (p :: l) r (by rw [h]; rfl))
        rcases p with x | d
        · simp only [List.flatMap_cons, List.singleton_append]
          by_cases hx : x = '%'
          · subst hx
            have hnext := hp [] pieces rfl
            rcases pieces with _ | ⟨y | d, pieces⟩
            · rfl
            · simp only [List.flatMap_cons, List.singleton_append] at ih' ⊢
              rw [expandSubmatches, show y.isDigit = false from hnext y rfl]
              simp only [Bool.false_eq_true, ↓reduceIte, ih']
            · simp only [List.flatMap_cons, List.cons_append] at ih' ⊢
              rw [expandSubmatches, show '%'.isDigit = false by decide]
              simp only [Bool.false_eq_true, ↓reduceIte, ih']
          · rw [expandSubmatches, ih']
            rintro _ _ rfl; exact absurd rfl hx
        · have hlt := hd d (by simp)
          have hdigit : ∀ d : Fin 10, Nat.toDigits 10 d.val = [Nat.digitChar d.val] ∧
              (Nat.digitChar d.val).isDigit = true ∧ (Nat.digitChar d.val).toNat - '0'.toNat = d.val := by decide
          obtain ⟨e1, e2, e3⟩ := hdigit ⟨d, hlt⟩
          simp only at e1 e2 e3
          simp only [List.flatMap_cons, e1, List.cons_append, List.nil_append]
          rw [expandSubmatches, e2]
          simp only [↓reduceIte, e3, ih', submatchText_design]
  · simp only [decide_eq_false_iff_not, not_and, ne_eq, Classical.not_not] at h
    rcases id with _ | _ | ⟨c, cs⟩
    · rfl
    · rfl
    · exact absurd (h (by simp)) (by simp)

/-! ## Resources and operations -/

theorem design_resource (e : ResourceExpression) (input : RuleInput) :
    designResource [(e.standard, input.standard), (e.provider, input.provider), (e.type, input.agent)]
      (evaluateResource e input) := by
  simp [designResource, evaluateResource, and_assoc]

theorem design_operationExpression (e : OperationExpression) (input : RuleInput) (actual : Nat)
    (ha : input.interval = actual) :
    designOperationExpression e.name (e.interval.map fun t => (readInterval (some t)).map Int.toNat) input.operationName
      actual (evaluateOperation e input) := by
  have hpos : ∀ t ms, readInterval (some t) = some ms → 0 ≤ ms := by
    intro t ms h
    simp only [readInterval, Option.bind_eq_some_iff] at h
    obtain ⟨x, _, h⟩ := h
    split at h
    · cases h
    · simp only [Option.some.injEq, uintMax] at h; omega
  simp only [designOperationExpression, evaluateOperation]
  rcases e.interval with _ | t
  · simp [readInterval]
  · rcases h : readInterval (some t) with _ | ms
    · simp [h]
    · have := hpos t ms h
      have e : ms = (actual : Int) ↔ ms.toNat = actual := by omega
      simp [h, ha, e, and_assoc]

theorem unit_of (t : List Char) (us : Nat) :
    UnitOf (t.map Char.toLower) us ↔ unitMicroseconds t = some (us : Int) := by
  simp only [unitMicroseconds, UnitOf]
  generalize t.map Char.toLower = u
  rcases u with _ | ⟨a, _ | ⟨b, u⟩⟩
  · simp only [List.head?_nil, List.take_nil]; simp; omega
  · by_cases h1 : a = 's'
    · subst h1; simp; omega
    by_cases h2 : a = 'm'
    · subst h2; simp; omega
    by_cases h3 : a = 'h'
    · subst h3; simp; omega
    split <;> simp_all
  · by_cases h1 : a = 's'
    · subst h1; simp; omega
    by_cases h2 : a = 'm'
    · subst h2
      by_cases h : b = 's'
      · subst h; simp; omega
      · split <;> first | (simp_all; done) | (rename_i heq; cases heq; simp [h]; omega)
    by_cases h3 : a = 'h'
    · subst h3; simp; omega
    by_cases h4 : a = 'u' ∧ b = 's'
    · obtain ⟨rfl, rfl⟩ := h4; simp; omega
    split <;> simp_all

theorem design_durationInterval (t : List Char) (d : Duration) (ht : t.head? = some 'P') (hd : parseDuration t = some d) :
    designDurationInterval d ((readInterval (some t)).map Int.toNat) := by
  have hy : yearsStart (d.years - 1).toNat = Spec.Date.daysBeforeYear d.years.toNat := by
    rw [yearsStart_eq]
    by_cases h : 1 ≤ d.years
    · rw [show (d.years - 1).toNat + 1 = d.years.toNat by omega]
    · rw [show (d.years - 1).toNat = 0 by omega, show d.years.toNat = 0 by omega]; rfl
  simp only [designDurationInterval, readInterval, ht, ↓reduceIte, hd, Option.map_some, Option.bind_some,
    durationSeconds, hy, daySeconds, uintMax]
  generalize (Spec.Date.daysBeforeYear d.years.toNat : Int) = y
  (repeat' split) <;> simp <;> omega

theorem design_interval (t : List Char) :
    designInterval t (match scanLL t with | .ok n => some n | _ => none) ((timeoutUnit t).map Char.toLower)
      ((readInterval (some t)).map Int.toNat) := by
  intro hP
  simp only [readInterval, hP, ↓reduceIte, readTimeout]
  refine ⟨fun n us hn h0 hu => ?_, fun n hn h => ?_, fun h => ?_⟩
  · rw [unit_of] at hu
    rcases hs : scanLL t with m | _ | _ <;> simp only [hs, Option.some.injEq, reduceCtorEq] at hn
    subst hn
    obtain ⟨k, rfl⟩ := Int.eq_ofNat_of_zero_le h0
    have hm : ((k : Int) * (us : Int)) / 1000 = ((k * us / 1000 : Nat) : Int) := by simp
    simp only [show ¬ ((k : Int) < 0) by omega, ↓reduceIte, Option.bind_some, hu, Option.map_some, hm,
      show ¬ (((k * us / 1000 : Nat) : Int) < 0) by omega, uintMax, Int.toNat_natCast, Option.some.injEq]
    omega
  · rcases hs : scanLL t with m | _ | _ <;> simp only [hs, Option.some.injEq, reduceCtorEq] at hn
    subst hn
    rcases h with h | h
    · simp [h]
    · have : unitMicroseconds (timeoutUnit t) = none := by
        rcases hu : unitMicroseconds (timeoutUnit t) with _ | us
        · rfl
        · have hpos : 0 ≤ us := by
            simp only [unitMicroseconds] at hu
            split at hu <;> cases hu <;> decide
          obtain ⟨k, rfl⟩ := Int.eq_ofNat_of_zero_le hpos
          exact absurd ⟨k, (unit_of _ _).2 hu⟩ h
      simp only [this]
      split <;> simp
  · simp [noInteger_scan t h]

end PcmkVerif.Proofs.Rule
