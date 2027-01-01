-- SPDX-License-Identifier: GPL-2.0-or-later
import PcmkVerif.Spec.RuleConditions
import PcmkVerif.Model.Rule
import PcmkVerif.Proofs.RuleSpec

/-!
# Rules: comparing two values

Where the documentation says how two values compare, the model compares them so (`compareTexts_documented`), but for
a zero with a minus sign as a number and for versions with anything but numbers and dots.
-/

namespace PcmkVerif.Proofs.Rule

open PcmkVerif.Model PcmkVerif.Model.Date PcmkVerif.Model.Rule
open PcmkVerif.Proofs.Date
open PcmkVerif.Spec.Rule (Decimal Verdict verdict Compares)

/-- A comparison comes to what the documentation says. -/
def Agrees (order : Int) : Verdict → Prop
  | .less => order < 0
  | .equal => order = 0
  | .greater => 0 < order
  | .different => order ≠ 0

theorem agrees_threeWay (m n : Int) : Agrees (threeWay m n) (verdict m n) := by
  simp only [threeWay, verdict]
  (repeat' split) <;> simp_all [Agrees] <;> omega

theorem threeWay_mul (m n c : Int) (h : 0 < c) : threeWay (m * c) (n * c) = threeWay m n := by
  have h1 : m * c < n * c ↔ m < n := Int.mul_lt_mul_right h
  have h2 : n * c < m * c ↔ n < m := Int.mul_lt_mul_right h
  simp only [threeWay, gt_iff_lt, h1, h2]

/-! ## Strings -/

theorem compareCasei_eq (a b : List Char) : compareCasei a b = 0 ↔ a.map Char.toLower = b.map Char.toLower := by
  induction a generalizing b with
  | nil => cases b <;> simp [compareCasei]
  | cons x a ih =>
    cases b with
    | nil => simp [compareCasei]
    | cons y b =>
      have hc : threeWay x.toLower.toNat y.toLower.toNat = 0 ↔ x.toLower = y.toLower := by
        rw [Char.ext_iff, ← UInt32.toNat_inj]
        simp only [threeWay, Char.toNat]
        (repeat' split) <;> omega
      simp only [compareCasei, List.map_cons, List.cons.injEq]
      split
      · rename_i h; rw [ih]; simp [hc.1 h]
      · rename_i h; simp [h, mt hc.2 h]

/-! ## Integers -/

/-- The text of a number: a minus sign, or none, and digits. -/
def signed (negative : Bool) (l : List Char) : List Char := (if negative then ['-'] else []) ++ l

theorem split_signed (negative : Bool) (m : Nat) (rest : List Char) :
    splitSign ((signed negative (Nat.toDigits 10 m ++ rest)).dropWhile isCSpace) =
      (negative, Nat.toDigits 10 m ++ rest) := by
  obtain ⟨c, ds, e, hc, _⟩ := digits_cons m
  have f := digit_facts hc
  cases negative with
  | true => simp [signed, splitSign, show isCSpace '-' = false by decide]
  | false =>
    simp only [signed, Bool.false_eq_true, ↓reduceIte, List.nil_append]
    rw [e, List.cons_append, List.dropWhile_cons_of_neg (by simp [f.1])]
    unfold splitSign; split <;> simp_all

theorem scan_signed (negative : Bool) (m : Nat) (rest : List Char) (hr : NoDigit rest)
    (h1 : -(2 ^ 63) ≤ if negative then -(m : Int) else m) (h2 : (if negative then -(m : Int) else m) < 2 ^ 63) :
    scanLL (signed negative (Nat.toDigits 10 m ++ rest)) = .ok (if negative then -(m : Int) else m) := by
  obtain ⟨c, ds, e, _, hd⟩ := digits_cons m
  simp only [scanLL, split_signed]
  rw [takeWhile_num hd hr]
  have hne : (Nat.toDigits 10 m).isEmpty = false := by rw [e]; rfl
  simp only [scanDigits, hne, Bool.false_eq_true, ↓reduceIte, Nat.ofDigitChars_toDigits (b := 10) (by decide) (by decide),
    llongMin, llongMax]
  rw [ite_eq_right]
  omega

theorem decimals_digits (l : List (Fin 10)) :
    (String.join (l.map fun x => toString x.val)).toList = l.map fun x => Nat.digitChar x.val := by
  have gen : ∀ s : String, (List.foldl (fun r t => r ++ t) s (l.map fun x => toString x.val)).toList =
      s.toList ++ l.map fun x => Nat.digitChar x.val := by
    induction l with
    | nil => simp
    | cons x l ih =>
      intro s
      have hx : (toString x.val).toList = [Nat.digitChar x.val] := by
        revert x; decide
      simp only [List.map_cons, List.foldl_cons, ih, String.toList_append, hx, List.append_assoc, List.singleton_append]
  simpa [String.join] using gen ""

/-- What follows the digits before the decimal point. -/
def pointed (l : List (Fin 10)) : List Char := if l = [] then [] else '.' :: l.map fun x => Nat.digitChar x.val

theorem write_toList (d : Decimal) :
    d.write.toList = signed d.negative (Nat.toDigits 10 d.whole ++ pointed d.decimals) := by
  simp only [Decimal.write, String.toList_append, signed, pointed, List.append_assoc]
  congr 1
  · split <;> rfl
  · congr 1
    · simp [Nat.repr]
    · split
      · rfl
      · rw [String.toList_append, decimals_digits]; rfl

theorem pointed_noDigit (l : List (Fin 10)) : NoDigit (pointed l) := by
  intro c hc
  simp only [pointed] at hc
  split at hc
  · simp at hc
  · simp at hc; subst hc; decide

theorem scan_write (d : Decimal) (h : Spec.Rule.FitsInteger d.truncated) :
    scanLL d.write.toList = .ok d.truncated := by
  rw [write_toList]
  exact scan_signed _ _ _ (pointed_noDigit _) h.1 h.2

/-! ## Numbers -/

theorem scanNumber_write (d : Decimal) (h : d.negative = true → d.unscaled ≠ 0) :
    scanNumber d.write.toList = .finite d.unscaled (-(d.decimals.length : Int)) := by
  obtain ⟨c, ds, e, hc, hd⟩ := digits_cons d.whole
  have hne : Nat.toDigits 10 d.whole ≠ [] := by rw [e]; simp
  have hp := pointed_noDigit d.decimals
  have hwhole := takeWhile_num hd hp
  have hafter : (Nat.toDigits 10 d.whole ++ pointed d.decimals).dropWhile Char.isDigit = pointed d.decimals := by
    rw [List.dropWhile_append_of_pos hd]
    cases hq : pointed d.decimals with
    | nil => rfl
    | cons x xs => exact List.dropWhile_cons_of_neg (by simp [hp x (by simp [hq])])
  have hdig : ∀ x ∈ d.decimals.map (fun x => Nat.digitChar x.val), Char.isDigit x = true := by
    intro x hx
    obtain ⟨y, _, rfl⟩ := List.mem_map.1 hx
    exact (by decide : ∀ y : Fin 10, (Nat.digitChar y.val).isDigit = true) y
  have hdec : readDecimals (pointed d.decimals) = (d.decimals.map fun x => Nat.digitChar x.val, []) := by
    simp only [pointed]
    split
    · rename_i h0; simp [h0, readDecimals]
    · simp only [readDecimals, Prod.mk.injEq]
      exact ⟨by simpa using takeWhile_num (rest := []) hdig (by simp [NoDigit]), by simpa using List.dropWhile_append_of_pos (l₂ := []) hdig⟩
  have hmant : (Nat.ofDigitChars 10 (Nat.toDigits 10 d.whole ++ d.decimals.map fun x => Nat.digitChar x.val) 0 : Int) =
      d.decimals.foldl (fun n x => 10 * n + (x.val : Int)) (d.whole : Int) := by
    have hv : ∀ x : Fin 10, (Nat.digitChar x.val).toNat - '0'.toNat = x.val := by decide
    have gen : ∀ (l : List (Fin 10)) (n : Nat),
        ((Nat.ofDigitChars 10 (l.map fun x => Nat.digitChar x.val) n : Nat) : Int) =
          l.foldl (fun n x => 10 * n + (x.val : Int)) (n : Int) := by
      intro l
      induction l with
      | nil => intro n; rfl
      | cons x l ih =>
        intro n
        rw [List.map_cons, Nat.ofDigitChars_cons, ih, hv]; simp
    rw [Nat.ofDigitChars_append, Nat.ofDigitChars_toDigits (by decide) (by decide)]
    exact gen _ _
  have hlen : ∀ b, (signed b (Nat.toDigits 10 d.whole ++ pointed d.decimals)).length =
      (if b then 1 else 0) + (Nat.toDigits 10 d.whole ++ pointed d.decimals).length := by
    intro b; cases b <;> simp [signed]; omega
  rw [write_toList]
  simp only [scanNumber, split_signed, hwhole, hafter, hdec, hne, false_and, ↓reduceIte, readExponent, hmant,
    hlen]
  simp only [Decimal.unscaled] at h ⊢
  cases hn : d.negative with
  | true =>
    have := h hn
    simp only [hn, ↓reduceIte] at this ⊢
    rw [ite_eq_right (by intro h'; apply this; rw [h'.1]; rfl)]
    simp
  | false => simp

theorem compareNumbers_decimal (m n : Int) (j k : Nat) :
    compareNumbers (.finite m (-(j : Int))) (.finite n (-(k : Int))) = threeWay (m * 10 ^ k) (n * 10 ^ j) := by
  have e1 : ((-(j : Int)) - min (-(j : Int)) (-(k : Int))).toNat = max j k - j := by omega
  have e2 : ((-(k : Int)) - min (-(j : Int)) (-(k : Int))).toNat = max j k - k := by omega
  simp only [compareNumbers, e1, e2]
  rw [← threeWay_mul _ _ (10 ^ min j k) (Int.pow_pos (by decide)), Int.mul_assoc, Int.mul_assoc, ← Int.pow_add,
    ← Int.pow_add, show max j k - j + min j k = k by omega, show max j k - k + min j k = j by omega]

/-! ## Versions -/

/-- The text of a version whose parts are numbers, `none` for no parts. -/
def dotted : List Nat → Option (List Char)
  | [] => none
  | [n] => some (Nat.toDigits 10 n)
  | n :: m :: rest => some (Nat.toDigits 10 n ++ '.' :: (dotted (m :: rest)).getD [])

theorem dotted_write (n : Nat) (rest : List Nat) :
    some (Spec.Rule.writeVersion (n :: rest)).toList = dotted (n :: rest) := by
  induction rest generalizing n with
  | nil => simp [Spec.Rule.writeVersion, dotted, Nat.repr]
  | cons m rest ih =>
    rw [dotted, ← ih m]
    simp [Spec.Rule.writeVersion, String.intercalate_cons_cons, String.toList_append, Nat.repr]

theorem versionPart_dotted (n : Nat) (rest : List Nat) (hn : n ≤ 2147483647) :
    versionPart (dotted (n :: rest)) = ((n : Int), dotted rest) := by
  obtain ⟨c, ds, e, _, _⟩ := digits_cons n
  have hcast : castInt n = n := by simp only [castInt]; omega
  have hne : ∀ l, Nat.toDigits 10 n ++ l ≠ [] := by intro l; rw [e]; simp
  have part : ∀ l, NoDigit l → versionPart (some (Nat.toDigits 10 n ++ l)) = ((n : Int), skipDot l) := by
    intro l hl
    have hs := scan_digits n (by omega) l hl
    unfold versionPart
    split
    · simp_all
    · rename_i h; exact absurd (Option.some.inj h) (hne l)
    · rename_i h; cases h; simp [hs, hcast]
  cases rest with
  | nil => simpa [dotted, skipDot] using part [] (by simp [NoDigit])
  | cons m rest =>
    obtain ⟨c', ds', e', _, _⟩ := digits_cons m
    have hd : ∃ x l, dotted (m :: rest) = some (x :: l) := by
      cases rest <;> simp [dotted, e']
    obtain ⟨x, l, hd⟩ := hd
    rw [dotted, part _ (by intro c hc; simp at hc; subst hc; decide), hd]
    rfl

theorem compareRests_step (n : Nat) (as bs : List Nat) (hn : n ≤ 2147483647) :
    compareRests (dotted (n :: as)) (dotted (n :: bs)) = compareRests (dotted as) (dotted bs) := by
  have size : ∀ l, restSize (dotted l) < restSize (dotted (n :: l)) := by
    intro l
    obtain ⟨c, ds, e, _, _⟩ := digits_cons n
    cases l with
    | nil => simp [dotted, restSize]
    | cons m l =>
      have : ∃ t, dotted (m :: l) = some t := by cases l <;> simp [dotted]
      obtain ⟨t, ht⟩ := this
      simp only [dotted, ht, restSize, Option.getD_some, List.length_append, List.length_cons]; omega
  have hs : ∀ l, dotted (n :: l) ≠ none := by intro l; cases l <;> simp [dotted]
  rw [compareRests]
  simp only [versionPart_dotted n _ hn, hs, false_and, ↓reduceIte, Int.lt_irrefl]
  rw [dite_eq_left (by have := size as; have := size bs; omega)]

theorem compareRests_versions (before : List Nat) (m n : Nat) (as bs : List Nat) (hne : m ≠ n)
    (h : ∀ x ∈ before ++ m :: n :: (as ++ bs), x ≤ 2147483647) :
    compareRests (dotted (before ++ m :: as)) (dotted (before ++ n :: bs)) = some (threeWay m n) := by
  induction before with
  | nil =>
    have hm := h m (by simp)
    have hn := h n (by simp)
    have hs : ∀ n l, dotted (n :: l) ≠ none := by intro n l; cases l <;> simp [dotted]
    simp only [List.nil_append]
    rw [compareRests]
    simp only [versionPart_dotted m _ hm, versionPart_dotted n _ hn, hs, false_and, ↓reduceIte, threeWay]
    (repeat' split) <;> first | rfl | omega
  | cons x before ih =>
    simp only [List.cons_append]
    rw [compareRests_step _ _ _ (h x (by simp)), ih fun y hy => h y (by simp only [List.cons_append]; exact List.mem_cons_of_mem _ hy)]

/-- **Two equal versions of numbers and dots are equal.** -/
theorem compareRests_same (parts : List Nat) (h : ∀ x ∈ parts, x ≤ 2147483647) :
    compareRests (dotted parts) (dotted parts) = some 0 := by
  induction parts with
  | nil => rw [dotted, compareRests]; simp
  | cons x parts ih =>
    rw [compareRests_step _ _ _ (h x (by simp)), ih fun y hy => h y (List.mem_cons_of_mem _ hy)]

/-! ## All types -/

/-- The type of the specification. -/
def comparedAs : Spec.Rule.ValueType → ComparedAs
  | .string => .string
  | .integer => .integer
  | .number => .number
  | .version => .version

/-- A zero with a minus sign. -/
def MinusZero (s : String) : Prop := ∃ d : Decimal, d.negative = true ∧ d.unscaled = 0 ∧ s = d.write

theorem toLower_toList (s : String) : s.toLower.toList = s.toList.map Char.toLower := by
  simp [String.toLower, String.toList_map]

theorem notNumeric_scan (s : String) (h : Spec.Rule.NotNumeric s) :
    (∀ n, scanLL s.toList ≠ .ok n) ∧ scanNumber s.toList = .refused := by
  obtain ⟨c, rest, e, ha, hc⟩ := h
  have f : isCSpace c = false ∧ c ≠ '-' ∧ c ≠ '+' ∧ c.isDigit = false ∧ c ≠ '.' := by
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · cases h : isCSpace c with
      | false => rfl
      | true =>
        simp only [isCSpace, Bool.or_eq_true, decide_eq_true_eq] at h
        rcases h with ((((h | h) | h) | h) | h) | h <;> subst h <;> exact absurd ha (by decide)
    · rintro rfl; exact absurd ha (by decide)
    · rintro rfl; exact absurd ha (by decide)
    · cases h : c.isDigit with
      | false => rfl
      | true =>
        simp only [Char.isAlpha, Char.isUpper, Char.isLower, Char.isDigit, Bool.or_eq_true, Bool.and_eq_true,
          decide_eq_true_eq, ge_iff_le, UInt32.le_iff_toNat_le] at ha h
        simp at ha h; omega
    · rintro rfl; exact absurd ha (by decide)
  have hs : splitSign (s.toList.dropWhile isCSpace) = (false, c :: rest) := by
    rw [e, List.dropWhile_cons_of_neg (by simp [f.1])]
    unfold splitSign; split <;> simp_all
  have hw : c.toLower ≠ 'i' ∧ c.toLower ≠ 'n' := by
    have hb : c.toNat ≤ 122 := by
      simp only [Char.isAlpha, Char.isUpper, Char.isLower, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq,
        ge_iff_le, UInt32.le_iff_toNat_le] at ha
      simp at ha; have : c.toNat = c.val.toNat := rfl; omega
    have key : ∀ n : Fin 123, (Char.ofNat n.val).toLower ∈ ['i', 'n'] → Char.ofNat n.val ∈ ['i', 'I', 'n', 'N'] := by
      decide
    have := key ⟨c.toNat, by omega⟩
    simp only [Char.ofNat_toNat] at this
    constructor <;> intro h <;> exact hc (this (by simp [h]))
  constructor
  · intro n
    simp only [scanLL, hs, List.takeWhile_cons, f.2.2.2.1]
    simp [scanDigits]
  · have hd : readDecimals (c :: rest) = ([], c :: rest) := by
      unfold readDecimals; split <;> simp_all
    have hdw : (c :: rest).dropWhile Char.isDigit = c :: rest := List.dropWhile_cons_of_neg (by simp [f.2.2.2.1])
    have htw : (c :: rest).takeWhile Char.isDigit = [] := List.takeWhile_cons_of_neg (by simp [f.2.2.2.1])
    simp only [scanNumber, hs, hdw, htw, hd]
    simp [hw]

/-- **Where the documentation says how two values compare, the model compares them so**, but for a zero with a minus
sign as a number; and of versions it is said here only of two different ones. -/
theorem compareTexts_documented (t : Spec.Rule.ValueType) (a b : String) (v : Verdict) (h : Compares t a b v)
    (hz : t = .number → ¬ MinusZero a ∧ ¬ MinusZero b) (hv : t = .version → a ≠ b) :
    ∃ n, compareTexts (comparedAs t) a.toList b.toList = some n ∧ Agrees n v := by
  induction h with
  | sameText s => exact ⟨_, rfl, (compareCasei_eq _ _).2 rfl⟩
  | otherText a b _ hne =>
    refine ⟨_, rfl, fun h => hne ?_⟩
    rw [← String.toList_inj, toLower_toList, toLower_toList]
    exact (compareCasei_eq _ _).1 h
  | integers a b ha hb =>
    simp only [comparedAs, compareTexts, scan_write a ha, scan_write b hb]
    exact ⟨_, rfl, agrees_threeWay _ _⟩
  | numbers a b =>
    have za : a.negative = true → a.unscaled ≠ 0 := fun h h' => (hz rfl).1 ⟨a, h, h', rfl⟩
    have zb : b.negative = true → b.unscaled ≠ 0 := fun h h' => (hz rfl).2 ⟨b, h, h', rfl⟩
    simp only [comparedAs, compareTexts, scanNumber_write a za, scanNumber_write b zb, compareNumbers_decimal]
    exact ⟨_, by simp, agrees_threeWay _ _⟩
  | notNumeric t a b v ht hn _ ih =>
    obtain ⟨n, h1, h2⟩ := ih (by simp) (by simp)
    refine ⟨n, ?_, h2⟩
    simp only [comparedAs, compareTexts] at h1
    rcases ht with rfl | rfl
    · simp only [comparedAs, compareTexts]
      rcases hn with hn | hn
      · have := (notNumeric_scan _ hn).1
        split
        · rename_i h _; exact absurd h (this _)
        · exact h1
      · have := (notNumeric_scan _ hn).1
        split
        · rename_i h; exact absurd h (this _)
        · exact h1
    · simp only [comparedAs, compareTexts]
      rcases hn with hn | hn <;> simp [(notNumeric_scan _ hn).2, h1]
  | sameVersion => exact absurd rfl (hv rfl)
  | versions before m n as bs hne hle =>
    have hw : ∀ (x : Nat) (l : List Nat), some (Spec.Rule.writeVersion (before ++ x :: l)).toList =
        dotted (before ++ x :: l) := by
      intro x l; cases before <;> exact dotted_write _ _
    refine ⟨threeWay m n, ?_, agrees_threeWay _ _⟩
    simp only [comparedAs, compareTexts, hw]
    exact compareRests_versions before m n as bs hne hle

end PcmkVerif.Proofs.Rule
