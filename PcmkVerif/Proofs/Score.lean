-- SPDX-License-Identifier: GPL-2.0-or-later
import PcmkVerif.Spec.Score
import PcmkVerif.Model.Score

/-!
# Scores: the model satisfies the specification

`addScores`, `char2score` and `readableScore` (`PcmkVerif.Model.Score`) satisfy the
documented rules of `PcmkVerif.Spec.Score`. The last section states facts about the model
that the documentation does not cover: addition is commutative but not associative, its
result is always a score, and arguments beyond the bounds count as the bound.
-/

namespace PcmkVerif.Proofs

open PcmkVerif.Model

/-- The model's bound is the documented one. -/
theorem scoreInfinity_eq : scoreInfinity = Spec.infinity := rfl

/-! ## Addition -/

theorem addScores_spec : Spec.IsScoreAddition addScores := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;>
    intros <;>
    simp only [Spec.InRange, Spec.clamp, Spec.infinity, addScores, scoreInfinity] at * <;>
    repeat' (first | split | omega)

/-! ## Parsing -/

/-- The health settings of the specification, as the model takes them. -/
def toHealthScores (h : Spec.Health) : HealthScores :=
  { red := h.red, yellow := h.yellow, green := h.green }

/-- `char2score` with the specification's health settings and a non-`NULL` string. -/
def char2scoreSpec (h : Spec.Health) (s : String) : Int :=
  char2score (toHealthScores h) (some s)

private theorem takeWhile_of_all {p : Char → Bool} :
    ∀ {l : List Char}, (∀ c ∈ l, p c = true) → l.takeWhile p = l
  | [], _ => rfl
  | c :: l, h => by
    rw [List.takeWhile_cons_of_pos (h c (by simp)), takeWhile_of_all (fun x hx => h x (by simp [hx]))]

private theorem isDigit_not_space {c : Char} (h : c.isDigit = true) : isCSpace c = false := by
  revert h
  simp only [Char.isDigit, isCSpace]
  intro h
  simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not]
  refine ⟨⟨⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩ <;> intro e <;> subst e <;> simp at h

private theorem isDigit_toLower {c : Char} (h : c.isDigit = true) : c.toLower = c := by
  simp only [Char.toLower]
  split
  · rename_i hc
    simp only [Char.isDigit, Bool.and_eq_true, decide_eq_true_eq] at h
    exact absurd (Nat.le_trans hc.1 h.2) (by decide)
  · rfl

private theorem toDigits_isDigit (m : Nat) : ∀ x ∈ Nat.toDigits 10 m, x.isDigit = true :=
  fun _ hx => Nat.isDigit_of_mem_toDigits (b := 10) (by decide) (by decide) hx

private theorem toDigits_isEmpty (m : Nat) : (Nat.toDigits 10 m).isEmpty = false := by
  cases h : Nat.toDigits 10 m with
  | nil => exact absurd h Nat.toDigits_ne_nil
  | cons => rfl

/-- The digits of a natural number within `long long`, after an optional minus sign. -/
private theorem scanDigits_toDigits (negative : Bool) (m : Nat) (hm : (m : Int) ≤ 2 ^ 63 - 1) :
    scanDigits negative (Nat.toDigits 10 m) = .ok (if negative then -(m : Int) else m) := by
  simp only [scanDigits, toDigits_isEmpty, Nat.ofDigitChars_ten_toDigits, Bool.false_eq_true,
    ite_false, llongMin, llongMax]
  cases negative <;> simp only [Bool.false_eq_true, ite_false, ite_true] <;>
    split <;> first | rfl | omega

/-- The decimal digits of a natural number scan as that number. -/
private theorem scanLL_digits (m : Nat) (hm : (m : Int) ≤ 2 ^ 63 - 1) :
    scanLL (Nat.toDigits 10 m) = .ok m := by
  obtain ⟨c, rest, hcr⟩ : ∃ c rest, Nat.toDigits 10 m = c :: rest := by
    cases h : Nat.toDigits 10 m with
    | nil => exact absurd h Nat.toDigits_ne_nil
    | cons c rest => exact ⟨c, rest, rfl⟩
  have hc : c.isDigit = true := toDigits_isDigit m c (by rw [hcr]; simp)
  have hminus : c ≠ '-' := by intro e; subst e; simp at hc
  have hplus : c ≠ '+' := by intro e; subst e; simp at hc
  have hsign : splitSign (c :: rest) = (false, c :: rest) := by
    unfold splitSign; split <;> simp_all
  have hscan := scanDigits_toDigits false m hm
  have hdrop : (c :: rest).dropWhile isCSpace = c :: rest :=
    List.dropWhile_cons_of_neg (by simp [isDigit_not_space hc])
  have htake : (c :: rest).takeWhile Char.isDigit = c :: rest :=
    takeWhile_of_all (hcr ▸ toDigits_isDigit m)
  rw [hcr] at hscan ⊢
  simp only [scanLL, hdrop, hsign, htake]
  simpa using hscan

/-- A minus sign followed by the decimal digits of a natural number scans as its negation. -/
private theorem scanLL_minus_digits (m : Nat) (hm : (m : Int) ≤ 2 ^ 63 - 1) :
    scanLL ('-' :: Nat.toDigits 10 m) = .ok (-(m : Int)) := by
  have hdrop : ('-' :: Nat.toDigits 10 m).dropWhile isCSpace = '-' :: Nat.toDigits 10 m :=
    List.dropWhile_cons_of_neg (by decide)
  simp only [scanLL, hdrop, splitSign, takeWhile_of_all (toDigits_isDigit m)]
  simpa using scanDigits_toDigits true m hm

/-- The decimal string of an integer as characters. -/
private theorem toList_toString_int (n : Int) :
    (toString n).toList =
      if 0 ≤ n then Nat.toDigits 10 n.toNat else '-' :: Nat.toDigits 10 (-n).toNat := by
  rw [Int.toString_eq_repr, Int.repr_eq_ite]
  split <;> simp [String.toList_append]

/-- The first character of the digits of a number is a digit. -/
private theorem toDigits_head (m : Nat) :
    ∃ c rest, Nat.toDigits 10 m = c :: rest ∧ c.isDigit = true ∧
      ∀ x ∈ c :: rest, x.isDigit = true := by
  cases h : Nat.toDigits 10 m with
  | nil => exact absurd h Nat.toDigits_ne_nil
  | cons c rest =>
    have hdig : ∀ x ∈ c :: rest, x.isDigit = true := fun x hx =>
      toDigits_isDigit m x (by rw [h]; exact hx)
    exact ⟨c, rest, rfl, hdig c (by simp), hdig⟩

/-- `parseScore` on a string of digits, possibly after a minus sign, that is none of the
named scores: the scanned value, bounded. -/
private theorem parseScore_number (h : HealthScores) (s : String) (v : Int)
    (hinf : s.toList ≠ "-INFINITY".toList) (hpinf : s.toList ≠ "INFINITY".toList)
    (hpinf' : s.toList ≠ "+INFINITY".toList)
    (hr : strEqCasei s.toList "red".toList = false)
    (hy : strEqCasei s.toList "yellow".toList = false)
    (hg : strEqCasei s.toList "green".toList = false)
    (hscan : scanLL s.toList = .ok v) (hv : Spec.InRange v) :
    char2score h (some s) = v := by
  simp only [Spec.InRange, Spec.infinity] at hv
  simp only [char2score, parseScore, hinf, hpinf, hpinf', hr, hy, hg, hscan, ↓reduceIte,
    or_self, Bool.false_eq_true]
  have hI : scoreInfinity = 1000000 := rfl
  simp only [show ¬ v > scoreInfinity by omega, show ¬ v < -scoreInfinity by omega, ↓reduceIte]

/-- A digit is none of the first letters of the named scores, even in lower case. -/
private theorem digit_not_named {c : Char} (hc : c.isDigit = true) :
    c ≠ 'I' ∧ c ≠ '+' ∧ c ≠ '-' ∧ c.toLower ≠ 'r' ∧ c.toLower ≠ 'y' ∧ c.toLower ≠ 'g' := by
  rw [isDigit_toLower hc]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> intro e <;> subst e <;> simp at hc

theorem char2score_spec : Spec.IsScoreParser char2scoreSpec := by
  refine ⟨fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl, ?_⟩
  intro h n hn
  have hn' := hn
  simp only [Spec.InRange, Spec.infinity] at hn'
  have hlist := toList_toString_int n
  unfold char2scoreSpec
  by_cases h0 : 0 ≤ n
  · simp only [h0, ↓reduceIte] at hlist
    obtain ⟨c, rest, hcr, hc, _⟩ := toDigits_head n.toNat
    rw [hcr] at hlist
    have hscan : scanLL (toString n).toList = .ok n := by
      rw [hlist, ← hcr, scanLL_digits _ (by omega)]
      congr 1; omega
    obtain ⟨hI, hP, hM, hR, hY, hG⟩ := digit_not_named hc
    apply parseScore_number _ _ _ _ _ _ _ _ _ hscan hn <;> rw [hlist]
    · simp [hM]
    · simp [hI]
    · simp [hP]
    · simp [strEqCasei, hR]
    · simp [strEqCasei, hY]
    · simp [strEqCasei, hG]
  · simp only [h0, ↓reduceIte] at hlist
    obtain ⟨c, rest, hcr, hc, _⟩ := toDigits_head (-n).toNat
    have hscan : scanLL (toString n).toList = .ok n := by
      rw [hlist, scanLL_minus_digits _ (by omega)]
      congr 1; omega
    rw [hcr] at hlist
    obtain ⟨hI, _, _, _, _, _⟩ := digit_not_named hc
    apply parseScore_number _ _ _ _ _ _ _ _ _ hscan hn <;> rw [hlist]
    · simp [hI]
    · simp
    · simp
    · simp [strEqCasei]
    · simp [strEqCasei]
    · simp [strEqCasei]

/-! ## Display -/

theorem readableScore_spec : Spec.IsScoreDisplay readableScore char2scoreSpec := by
  intro h s hs
  have hs' := hs
  simp only [Spec.InRange, Spec.infinity] at hs'
  unfold readableScore
  simp only [scoreInfinity]
  by_cases h1 : s ≥ 1000000
  · have : s = 1000000 := by omega
    subst this; rfl
  · by_cases h2 : s ≤ -1000000
    · have : s = -1000000 := by omega
      subst this; rfl
    · simp only [h1, h2, ↓reduceIte]
      exact char2score_spec.integer h s hs

/-! ## Facts about the model beyond the documentation -/

/-- Score addition is commutative. -/
theorem addScores_comm (a b : Int) : addScores a b = addScores b a := by
  simp only [addScores, scoreInfinity]
  repeat' (first | split | omega)

/-- Score addition is not associative: a finite sum that reaches `INFINITY` stays there. -/
theorem addScores_not_assoc :
    addScores (addScores 999999 1) (-1) ≠ addScores 999999 (addScores 1 (-1)) := by
  decide

/-- The sum is always a score, whatever the arguments. -/
theorem addScores_inRange (a b : Int) : Spec.InRange (addScores a b) := by
  simp only [Spec.InRange, Spec.infinity, addScores, scoreInfinity]
  repeat' (first | split | omega)

/-- Arguments beyond the bounds count as the bound. -/
theorem addScores_clamp (a b : Int) :
    addScores a b = addScores (Spec.clamp a) (Spec.clamp b) := by
  simp only [Spec.clamp, Spec.infinity, addScores, scoreInfinity]
  repeat' (first | split | omega)

end PcmkVerif.Proofs
