-- SPDX-License-Identifier: GPL-2.0-or-later
import PcmkVerif.Proofs.RuleCompare
import PcmkVerif.Proofs.RuleConditions

/-!
# Rules: conditions on node attributes

Where the documentation says what an `expression` comes to, the model agrees (`evaluateAttribute_documented`), but
for an empty `value`, a zero with a minus sign as a number, and versions with anything but numbers and dots.
That `eq` and `ne` are opposite for any two values, whatever they are, holds too (`evaluate_opposites`), but for an
empty `value` and a comparison of versions that does not end.
Examples show that the model need not agree in these cases (`not_isAttributeEvaluator` and the theorems before it).
-/

namespace PcmkVerif.Proofs.Rule

open PcmkVerif.Model PcmkVerif.Model.Date PcmkVerif.Model.Rule
open PcmkVerif.Spec.Rule (Comparison Situation Test Compares typeOf expand)

/-! ## The model, as the specification speaks of it -/

/-- The name of an operation that compares. -/
def comparisonOperation : Comparison → AttributeOperation
  | .lt => .lt
  | .gt => .gt
  | .lte => .lte
  | .gte => .gte
  | .eq => .eq
  | .ne => .ne

/-- The attribute `type`. -/
def typeText : Option Spec.Rule.ValueType → Attr
  | none => none
  | some .string => some "string".toList
  | some .integer => some "integer".toList
  | some .number => some "number".toList
  | some .version => some "version".toList

/-- The attribute `value-source`. -/
def sourceText : Option Spec.Rule.Source → Attr
  | none => none
  | some .literal => some "literal".toList
  | some .param => some "param".toList
  | some .metaAttribute => some "meta".toList

/-- The element `expression` of the configuration. -/
def attributeElement (e : Spec.Rule.AttributeExpression) : AttributeExpression :=
  match e.test with
  | .defined => { name := some e.name.toList, operation := some "defined".toList }
  | .notDefined => { name := some e.name.toList, operation := some "not_defined".toList }
  | .compare op type value source =>
    { name := some e.name.toList, operation := some (comparisonOperation op).name.toList, type := typeText type,
      value := some value.toList, valueSource := sourceText source }

/-- A table of the specification as one of the model. -/
def tableOf (f : String → Option String) (name : List Char) : Option (List Char) := text (f (String.ofList name))

/-- The starts and ends of texts that follow each other, from `k` on. -/
def offsets (k : Nat) : List String → List (Int × Int)
  | [] => []
  | t :: ts => ((k : Int), ((k + t.toList.length : Nat) : Int)) :: offsets (k + t.toList.length) ts

/-- What a rule is evaluated with in a situation: the ID of the resource is an `x` and then the submatches. -/
def inputOf (s : Situation) (now : Time) : RuleInput where
  now := now
  nodeAttributes := tableOf s.nodeAttribute
  parameters := tableOf s.parameter
  metaAttributes := tableOf s.metaAttribute
  id := some ('x' :: s.submatches.flatMap String.toList)
  submatches := (0, ((1 + (s.submatches.flatMap String.toList).length : Nat) : Int)) :: offsets 1 s.submatches

/-- The evaluation of an `expression` in a situation. -/
def evaluateIn (now : Time) (e : Spec.Rule.AttributeExpression) (s : Situation) : Option Bool :=
  evaluateAttribute (attributeElement e) (inputOf s now)

/-! ## Submatches -/

theorem submatch_offsets (before : List Char) (ts : List String) (i : Nat) (t : String) (h : ts[i]? = some t) :
    submatchText (before ++ ts.flatMap String.toList) (offsets before.length ts) i = t.toList := by
  induction ts generalizing before i with
  | nil => simp at h
  | cons u ts ih =>
    cases i with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at h
      subst h
      simp only [submatchText, offsets, List.getElem?_cons_zero, List.flatMap_cons]
      split
      · rename_i hc
        have : u.toList.length = 0 := by omega
        rw [List.length_eq_zero_iff.1 this]
      · rw [Int.toNat_natCast, List.drop_left,
          show ((((before.length + u.toList.length : Nat)) : Int) - (before.length : Int)).toNat = u.toList.length by omega,
          List.take_left]
    | succ i =>
      have := ih (before ++ u.toList) i (by simpa using h)
      simpa [submatchText, offsets, List.append_assoc] using this

/-- **Submatches are replaced as documented.** -/
theorem replace_documented (s : Situation) (t name : List Char) (h : expand s.submatches t = some name) :
    replaceSubmatches t (inputOf s default).id (inputOf s default).submatches = name := by
  have key : ∀ (n : Nat) (t name : List Char), t.length ≤ n → expand s.submatches t = some name →
      expandSubmatches ('x' :: s.submatches.flatMap String.toList) (inputOf s default).submatches t = name := by
    intro n
    induction n with
    | zero =>
      intro t name hl h
      have : t = [] := List.length_eq_zero_iff.1 (by omega)
      subst this; simpa [expand, expandSubmatches] using h
    | succ n ih =>
      intro t name hl h
      unfold expand at h
      unfold expandSubmatches
      split at h
      · rename_i d rest
        simp only [List.length_cons] at hl
        split at h
        · rename_i hd
          simp only [hd, ↓reduceIte]
          by_cases h0 : d = '0'
          · simp [h0] at h
          · simp only [h0, ↓reduceIte, Option.bind_eq_bind, Option.pure_def, Option.bind_eq_some_iff,
              Option.some.injEq] at h
            obtain ⟨v, hv, r, hr, rfl⟩ := h
            rw [ih rest r (by omega) hr]
            congr 1
            have hn : d.toNat - '0'.toNat = (d.toNat - '1'.toNat) + 1 := by
              simp only [Char.isDigit, Bool.and_eq_true, decide_eq_true_eq, ge_iff_le, UInt32.le_iff_toNat_le] at hd
              have h1 : d.val.toNat ≠ 48 := fun h => h0 (Char.ext (UInt32.toNat_inj.1 h))
              have e1 : d.toNat = d.val.toNat := rfl
              have e2 : '1'.toNat = 49 := rfl
              have e3 : '0'.toNat = 48 := rfl
              simp at hd; omega
            rw [hn]
            have := submatch_offsets ['x'] s.submatches _ v hv
            simpa [submatchText, inputOf] using this
        · rename_i hd
          simp only [hd, Bool.false_eq_true, ↓reduceIte]
          simp only [Option.bind_eq_bind, Option.pure_def, Option.bind_eq_some_iff, Option.some.injEq] at h
          obtain ⟨r, hr, rfl⟩ := h
          rw [ih (d :: rest) r (by simp; omega) hr]
      · rename_i c rest hne
        simp only [Option.bind_eq_bind, Option.pure_def, Option.bind_eq_some_iff, Option.some.injEq] at h
        obtain ⟨r, hr, rfl⟩ := h
        simp only [List.length_cons] at hl
        split
        · rename_i heq; exact absurd heq (by intro hh; cases hh; exact hne _ _ rfl rfl)
        · rename_i heq; cases heq; rw [ih rest r (by omega) hr]
        · rename_i heq; cases heq
      · simpa using h
  exact key _ t name (Nat.le_refl _) h

/-! ## Evaluating an expression -/

theorem readOperation_name (op : AttributeOperation) : readOperation (some op.name.toList) = some op := by
  cases op <;> decide

/-- An evaluation in a situation by its parts, for `value` that is not empty. -/
theorem evaluateIn_compare (now : Time) (n : String) (op : Comparison) (type : Option Spec.Rule.ValueType)
    (value : String) (source : Option Spec.Rule.Source) (s : Situation) (name : List Char) (a b : String)
    (hn : expand s.submatches n.toList = some name) (ha : s.nodeAttribute (String.ofList name) = some a)
    (hb : s.reference value source = some b) (hv : value ≠ "") :
    evaluateIn now ⟨n, .compare op type value source⟩ s =
      operationPasses (comparisonOperation op) (comparedAs (typeOf type op a b)) (some a.toList) (some b.toList) := by
  have hactual : actualValue n.toList (inputOf s now) = some a.toList := by
    have := replace_documented s _ _ hn
    simp only [actualValue]
    rw [show replaceSubmatches n.toList (inputOf s now).id (inputOf s now).submatches = name from this]
    simp [inputOf, tableOf, ha, text]
  have hreference : referenceValue (some value.toList) (sourceText source) (inputOf s now) = some b.toList := by
    have hne : value.toList ≠ [] := fun h => hv (by rw [← String.toList_inj, h]; rfl)
    obtain ⟨c, cs, hcs⟩ := List.exists_cons_of_ne_nil hne
    have hr : referenceValue (some value.toList) (sourceText source) (inputOf s now) =
        if isNamed (sourceText source) "param" then (inputOf s now).parameters value.toList
        else if isNamed (sourceText source) "meta" then (inputOf s now).metaAttributes value.toList
        else some value.toList := by rw [hcs]; rfl
    have hp : ∀ x, isNamed (sourceText x) "param" = (x matches some .param) := by
      intro x; rcases x with _ | _ | _ | _ <;> decide
    have hm : ∀ x, isNamed (sourceText x) "meta" = (x matches some .metaAttribute) := by
      intro x; rcases x with _ | _ | _ | _ <;> decide
    rw [hr, hp, hm]
    rcases source with _ | _ | _ | _ <;> simp only [Situation.reference, Option.some.injEq] at hb <;>
      simp [inputOf, tableOf, text, hb]
  have htype : readType (typeText type) (comparisonOperation op) (some a.toList) (some b.toList) =
      comparedAs (typeOf type op a b) := by
    rcases type with _ | _ | _ | _ | _
    · cases op <;> simp [typeText, readType, comparisonOperation, typeOf, comparedAs] <;> split <;> rfl
    all_goals simp only [typeText, readType, typeOf, comparedAs, reduceCtorEq, ↓reduceIte] <;> decide
  simp only [evaluateIn, evaluateAttribute, attributeElement, readOperation_name, hactual, hreference, htype]

/-- **Where the documentation says what an `expression` with two values comes to, the model agrees**, unless `value`
is empty, a zero has a minus sign and is compared as a number, or two versions are the same text. -/
theorem evaluateAttribute_documented (now : Time) (n : String) (op : Comparison) (type : Option Spec.Rule.ValueType)
    (value : String) (source : Option Spec.Rule.Source) (s : Situation) (name : List Char) (a b : String)
    (v : Spec.Rule.Verdict) (answer : Bool)
    (hn : expand s.submatches n.toList = some name) (ha : s.nodeAttribute (String.ofList name) = some a)
    (hb : s.reference value source = some b) (hc : Compares (typeOf type op a b) a b v)
    (hd : op.decide v = some answer) (hv : value ≠ "")
    (hz : typeOf type op a b = .number → ¬ MinusZero a ∧ ¬ MinusZero b)
    (hs : typeOf type op a b = .version → a ≠ b) :
    evaluateIn now ⟨n, .compare op type value source⟩ s = some answer := by
  rw [evaluateIn_compare now n op type value source s name a b hn ha hb hv]
  obtain ⟨k, hk, hag⟩ := compareTexts_documented _ a b v hc hz hs
  cases op <;> cases v <;> simp only [Spec.Rule.Comparison.decide, reduceCtorEq, Option.some.injEq] at hd <;> subst hd <;>
    simp [comparisonOperation, operationPasses, compareByType, hk, Agrees] at hag ⊢ <;> omega

/-- **`defined` and `not_defined` come to what is documented.** -/
theorem evaluateAttribute_defined (now : Time) (n : String) (s : Situation) (name : List Char)
    (hn : expand s.submatches n.toList = some name) :
    evaluateIn now ⟨n, .defined⟩ s = some (s.nodeAttribute (String.ofList name)).isSome ∧
    evaluateIn now ⟨n, .notDefined⟩ s = some (s.nodeAttribute (String.ofList name)).isNone := by
  have hactual : actualValue n.toList (inputOf s now) = text (s.nodeAttribute (String.ofList name)) := by
    have := replace_documented s _ _ hn
    simp only [actualValue]
    rw [show replaceSubmatches n.toList (inputOf s now).id (inputOf s now).submatches = name from this]
    rfl
  constructor <;>
    simp only [evaluateIn, evaluateAttribute, attributeElement, hactual,
      show readOperation (some "defined".toList) = some .defined by decide,
      show readOperation (some "not_defined".toList) = some .notDefined by decide, operationPasses] <;>
    cases s.nodeAttribute (String.ofList name) <;> rfl

/-! ## Where the model does not evaluate as documented -/

/-- A node with the attribute `a`. -/
def nodeWith (a : String) : Situation where
  nodeAttribute name := if name = "a" then some a else none
  parameter _ := none
  metaAttribute _ := none
  submatches := []

/-- `attribute="a"` compared with a value. -/
def comparedWith (op : Comparison) (type : Option Spec.Rule.ValueType) (value : String) :
    Spec.Rule.AttributeExpression := ⟨"a", .compare op type value none⟩

/-- **An attribute whose value is empty is not equal to `value=""`**, and is so where there is no attribute at
all. -/
theorem empty_notEqual (now : Time) :
    evaluateIn now (comparedWith .eq none "") (nodeWith "") = some false ∧
    evaluateIn now (comparedWith .eq none "") { nodeWith "" with nodeAttribute := fun _ => none } = some true := by
  constructor <;> rfl

/-- **The number `-0` is not equal to `0`.** -/
theorem minusZero_notEqual (now : Time) :
    evaluateIn now (comparedWith .eq (some .number) "0") (nodeWith "-0") = some false := by
  rfl

/-- **A comparison of versions can go on for ever**: that of `1.0-rc1` with itself, and that of `1.0` with `1.0a`. -/
theorem version_endless (now : Time) :
    evaluateIn now (comparedWith .eq (some .version) "1.0-rc1") (nodeWith "1.0-rc1") = none ∧
    evaluateIn now (comparedWith .lt (some .version) "1.0a") (nodeWith "1.0") = none := by
  have h1 : compareRests (some "1.0-rc1".toList) (some "1.0-rc1".toList) = none := by decide +kernel
  have h2 : compareRests (some "1.0".toList) (some "1.0a".toList) = none := by decide +kernel
  exact ⟨congrArg (Option.map _) h1, congrArg (Option.map _) h2⟩

/-- **So the model, like Pacemaker, does not evaluate `expression` as documented.** -/
theorem not_isAttributeEvaluator (now : Time) : ¬ Spec.Rule.IsAttributeEvaluator (evaluateIn now) := by
  intro h
  have := (h (comparedWith .eq (some .number) "0") (nodeWith "-0") ['a'] (by simp [comparedWith, nodeWith, expand])).2
    "-0" "0" .equal true (by rfl) (by rfl) (Compares.numbers ⟨true, 0, []⟩ ⟨false, 0, []⟩
      (by show _ ≤ _; decide) (by show _ ≤ _; decide)) rfl
  rw [minusZero_notEqual] at this
  exact absurd this (by decide)

/-! ## Opposite comparisons -/

/-- The evaluation of a comparison with a fixed type on a node with the attribute. -/
def comparison (now : Time) (type : Option Spec.Rule.ValueType) (op : Comparison) (actual reference : String) :
    Option Bool := evaluateIn now (comparedWith op type reference) (nodeWith actual)

/-- **Of two opposite comparisons of two values just one is satisfied**, if `value` is not empty and the comparison
comes to an end. -/
theorem evaluate_opposites (now : Time) (n : String) (op : Comparison) (type : Option Spec.Rule.ValueType)
    (value : String) (source : Option Spec.Rule.Source) (s : Situation) (name : List Char) (a b : String) (answer : Bool)
    (hn : expand s.submatches n.toList = some name) (ha : s.nodeAttribute (String.ofList name) = some a)
    (hb : s.reference value source = some b) (hv : value ≠ "")
    (h : evaluateIn now ⟨n, .compare op type value source⟩ s = some answer) :
    evaluateIn now ⟨n, .compare (Expect.opposite op) type value source⟩ s = some (!answer) := by
  have he := fun op => evaluateIn_compare now n op type value source s name a b hn ha hb hv
  have ht : typeOf type (Expect.opposite op) a b = typeOf type op a b := by
    cases op <;> cases type <;> rfl
  rw [he] at h ⊢
  rw [ht]
  cases hk : compareTexts (comparedAs (typeOf type op a b)) a.toList b.toList with
  | none => cases op <;> simp [comparisonOperation, operationPasses, compareByType, hk] at h
  | some k =>
    cases op <;> simp only [comparisonOperation, Expect.opposite, operationPasses, compareByType, hk, Option.map_some,
      Option.some.injEq, Option.isSome_some, Bool.and_self, Bool.true_and] at h ⊢ <;> subst h <;>
      rw [Bool.eq_iff_iff] <;> simp <;> omega

/-- The same, as our expectation speaks of it. -/
theorem opposites (now : Time) (type : Option Spec.Rule.ValueType) (op : Comparison) (a b : String) (answer : Bool)
    (hb : b ≠ "") (h : comparison now type op a b = some answer) :
    comparison now type (Expect.opposite op) a b = some (!answer) :=
  evaluate_opposites now "a" op type b none (nodeWith a) ['a'] a b answer (by simp [nodeWith, expand]) (by rfl) rfl hb h

/-- **The expectation is violated where `value` is empty**: neither `lt` nor `gte` is satisfied. -/
theorem expect_opposites_violated (now : Time) : ¬ Expect.expectOpposites (comparison now none) := by
  intro h
  have h' : some false = some true := h .lt "1" "" false (by rfl)
  exact absurd h' (by decide)

end PcmkVerif.Proofs.Rule
