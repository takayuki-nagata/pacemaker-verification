-- SPDX-License-Identifier: GPL-2.0-or-later
import PcmkVerif.Spec.Rule
import PcmkVerif.Model.Rule
import PcmkVerif.Proofs.Score
import PcmkVerif.Proofs.DateRead

/-!
# Rules: ranges of numbers and date specifications

The model reads the documented forms of a range, and evaluates a `date_spec` as specified
(`PcmkVerif.Spec.Rule.IsDateSpecEvaluator`).
-/

namespace PcmkVerif.Proofs.Rule

open PcmkVerif.Model PcmkVerif.Model.Date PcmkVerif.Model.Rule
open PcmkVerif.Proofs.Date
open PcmkVerif.Spec.Date (DateTime daysBeforeYear daysInYear)
open PcmkVerif.Spec.Rule (Range DateSpec IsDateSpecEvaluator yearDay weekDay)

/-! ## Ranges -/

theorem digits_cons (m : Nat) : ∃ c ds, Nat.toDigits 10 m = c :: ds ∧ c.isDigit = true ∧
    ∀ x ∈ Nat.toDigits 10 m, x.isDigit = true := by
  have hd : ∀ x ∈ Nat.toDigits 10 m, x.isDigit = true :=
    fun _ hx => Nat.isDigit_of_mem_toDigits (b := 10) (by decide) (by decide) hx
  cases h : Nat.toDigits 10 m with
  | nil => exact absurd h Nat.toDigits_ne_nil
  | cons c ds => exact ⟨c, ds, rfl, hd c (by simp [h]), by rw [← h]; exact hd⟩

/-- A number is read from the start of a text, and what follows is what is left. -/
theorem scan_digits (m : Nat) (hm : (m : Int) ≤ 2 ^ 63 - 1) (rest : List Char) (hr : NoDigit rest) :
    scanLL (Nat.toDigits 10 m ++ rest) = .ok m ∧ afterInteger (Nat.toDigits 10 m ++ rest) = rest := by
  obtain ⟨c, ds, e, hc, hd⟩ := digits_cons m
  have f := digit_facts hc
  have hdrop : ∀ r, (Nat.toDigits 10 m ++ r).dropWhile isCSpace = Nat.toDigits 10 m ++ r := by
    intro r; rw [e, List.cons_append, List.dropWhile_cons_of_neg (by simp [f.1])]
  have hsign : ∀ r, splitSign (Nat.toDigits 10 m ++ r) = (false, Nat.toDigits 10 m ++ r) := by
    intro r; rw [e, List.cons_append]; unfold splitSign; split <;> simp_all
  have h0 := scanLL_digits m hm
  rw [← List.append_nil (Nat.toDigits 10 m)] at h0
  simp only [scanLL, afterInteger, hdrop, hsign] at h0 ⊢
  rw [takeWhile_num hd (by simp [NoDigit])] at h0
  rw [takeWhile_num hd hr]
  refine ⟨h0, ?_⟩
  rw [List.dropWhile_append_of_pos hd]
  cases rest with
  | nil => rfl
  | cons x xs => exact List.dropWhile_cons_of_neg (by simp [hr x (by simp)])

theorem wholeInteger_digits (m : Nat) (hm : (m : Int) ≤ 2 ^ 63 - 1) :
    wholeInteger (Nat.toDigits 10 m) = some (m : Int) := by
  have := scan_digits m hm [] (by simp [NoDigit])
  rw [List.append_nil] at this
  simp [wholeInteger, this.1, this.2]

/-- The limits of a range as the code keeps them. -/
def limitsOf : Range → Int × Int
  | .single n => (n, n)
  | .atLeast low => (low, noLimit)
  | .atMost high => (noLimit, high)
  | .between low high => (low, high)

theorem readRange_digits (m : Nat) (rest : List Char) :
    readRange (Nat.toDigits 10 m ++ rest) =
      match scanLL (Nat.toDigits 10 m ++ rest) with
      | .ok low =>
        match afterInteger (Nat.toDigits 10 m ++ rest) with
        | [] => some (low, low)
        | ['-'] => some (low, noLimit)
        | '-' :: rest => (wholeInteger rest).map (low, ·)
        | _ => none
      | _ => none := by
  obtain ⟨c, ds, e, hc, _⟩ := digits_cons m
  have hne := (digit_facts hc).2.1
  rw [e, List.cons_append]
  exact readRange.eq_3 _ (by simp) (by intro r h; simp_all)

/-- **Every documented form of a range is read as it is meant.** -/
theorem readRange_write (r : Range) (least greatest : Nat) (hg : greatest ≤ 2147483647)
    (h : r.Valid least greatest) : readRange r.write.toList = some (limitsOf r) := by
  have dash : NoDigit ['-'] := noDigit_cons (by decide)
  cases r with
  | single n =>
    have hn : (n : Int) ≤ 2 ^ 63 - 1 := by simp only [Range.Valid] at h; omega
    have := scan_digits n hn [] (by simp [NoDigit])
    have e : (Range.single n).write.toList = Nat.toDigits 10 n ++ [] := by simp [Range.write]
    rw [e, readRange_digits, this.1, this.2]; rfl
  | atLeast n =>
    have hn : (n : Int) ≤ 2 ^ 63 - 1 := by simp only [Range.Valid] at h; omega
    have := scan_digits n hn ['-'] dash
    have e : (Range.atLeast n).write.toList = Nat.toDigits 10 n ++ ['-'] := by
      simp [Range.write, String.toList_append]
    rw [e, readRange_digits, this.1, this.2]; rfl
  | atMost n =>
    have hn : (n : Int) ≤ 2 ^ 63 - 1 := by simp only [Range.Valid] at h; omega
    have e : (Range.atMost n).write.toList = '-' :: Nat.toDigits 10 n := by
      simp [Range.write, String.toList_append]
    rw [e, readRange, wholeInteger_digits n hn]; rfl
  | between a b =>
    have ha : (a : Int) ≤ 2 ^ 63 - 1 := by simp only [Range.Valid] at h; omega
    have hb : (b : Int) ≤ 2 ^ 63 - 1 := by simp only [Range.Valid] at h; omega
    have := scan_digits a ha ('-' :: Nat.toDigits 10 b) (noDigit_cons (by decide))
    have e : (Range.between a b).write.toList = Nat.toDigits 10 a ++ '-' :: Nat.toDigits 10 b := by
      simp [Range.write, String.toList_append]
    rw [e, readRange_digits, this.1, this.2]
    obtain ⟨c, ds, e', _, _⟩ := digits_cons b
    have hw := wholeInteger_digits b hb
    rw [e'] at hw ⊢
    simp only [hw]; rfl

/-! ## Date specifications -/

/-- The element with the texts of a specification's `date_spec`. -/
def specElement (s : DateSpec String) : DateSpecElement where
  years := s.years.map String.toList
  months := s.months.map String.toList
  monthdays := s.monthdays.map String.toList
  hours := s.hours.map String.toList
  minutes := s.minutes.map String.toList
  seconds := s.seconds.map String.toList
  yeardays := s.yeardays.map String.toList
  weekdays := s.weekdays.map String.toList

/-- The date/time of a node whose clock, `offset` seconds ahead of UTC, shows `t`. -/
def shown (offset : Int) (t : DateTime) : Time where
  year := t.year
  day := dayOf t
  seconds := 3600 * t.hour + 60 * t.minute + t.second
  offset := offset

/-- Whether an evaluation of a `date_spec` passes, as the specification speaks of it. -/
def specPasses (offset : Int) (s : DateSpec String) (t : DateTime) : Bool :=
  (evaluateDateSpec (specElement s) (shown offset t)).passes

theorem limits_ok (low high v : Int) :
    (if low ≠ noLimit ∧ v < low then Outcome.before else if high ≠ noLimit ∧ v > high then .after else .ok) =
      .ok ↔ (low = -1 ∨ low ≤ v) ∧ (high = -1 ∨ v ≤ high) := by
  have hn : noLimit = -1 := rfl
  (repeat' split) <;> simp only [reduceCtorEq, false_iff, true_iff] <;> omega

theorem checkRange_iff (r : Option Range) (least greatest : Nat) (hg : greatest ≤ 2147483647)
    (h : ∀ x ∈ r, x.Valid least greatest) (v : Nat) :
    checkRange ((r.map Range.write).map String.toList) v = .ok ↔ ∀ x ∈ r, x.Contains v := by
  cases r with
  | none => simp [checkRange]
  | some r =>
    have := readRange_write r least greatest hg (h r rfl)
    simp only [Option.map_some, checkRange, Option.bind_some, this, Option.mem_def, Option.some.injEq,
      forall_eq', limits_ok]
    have hn : noLimit = -1 := rfl
    cases r <;> simp [limitsOf, Range.Contains, hn] <;> omega

theorem firstFailure_ok (cs : List (Attr × Int)) :
    firstFailure cs = .ok ↔ ∀ c ∈ cs, checkRange c.1 c.2 = .ok := by
  induction cs with
  | nil => simp [firstFailure]
  | cons c cs ih =>
    simp only [firstFailure, List.mem_cons, forall_eq_or_imp]
    split
    · rename_i h; simp [h, ih]
    · rename_i h; constructor
      · intro e; exact absurd e h
      · intro e; exact absurd e.1 h

theorem firstFailure_notWithin (cs : List (Attr × Int)) : firstFailure cs ≠ .within := by
  induction cs with
  | nil => simp [firstFailure]
  | cons c cs ih =>
    simp only [firstFailure]
    split
    · exact ih
    · simp only [checkRange]; (repeat' split) <;> simp

theorem daysBeforeYear_eq (n : Nat) :
    daysBeforeYear (n + 1) + n / 100 = 365 * n + n / 4 + n / 400 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have := daysBeforeYear_succ (n + 1) (by omega)
    rw [this]; clear this
    simp only [daysInYear, Spec.Date.isLeap, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq,
      bne_iff_ne]
    split <;> omega

/-- The model's day of the week is the calendar's. -/
theorem weekday_eq (t : DateTime) (ht : t.Valid) :
    (isoWeek t.year (dayOf t)).2.2 = (weekDay t : Int) := by
  have hy := ht.1
  have hd := (dayOf_bounds t ht).1
  obtain ⟨n, hn⟩ : ∃ n, t.year = n + 1 := ⟨t.year - 1, by omega⟩
  have hj : january1Weekday t.year = ((daysBeforeYear t.year % 7 : Nat) : Int) + 1 := by
    have h := daysBeforeYear_eq n
    rw [hn]
    have e : ((n + 1 : Nat) : Int) - 1 = (n : Int) := by omega
    have a1 : (n : Int).tmod 100 = ((n % 100 : Nat) : Int) := rfl
    have a2 : ((n % 100 : Nat) : Int).tdiv 4 = ((n % 100 / 4 : Nat) : Int) := rfl
    have a3 : ((n : Int) - ((n % 100 : Nat) : Int)).tdiv 100 = ((n / 100 : Nat) : Int) := by
      rw [Int.tdiv_eq_ediv_of_nonneg (by omega)]; omega
    have a4 : ((n / 100 : Nat) : Int).tmod 4 = ((n / 100 % 4 : Nat) : Int) := rfl
    have b1 : n / 100 = 4 * (n / 400) + n / 100 % 4 := by omega
    have b2 : n / 4 = 100 * (n / 400) + 25 * (n / 100 % 4) + n % 100 / 4 := by omega
    have b3 : n = 400 * (n / 400) + 100 * (n / 100 % 4) + n % 100 := by omega
    have b4 : daysBeforeYear (n + 1) =
        7 * (20871 * (n / 400) + 5217 * (n / 100 % 4) + 52 * (n % 100)) +
          (n / 100 % 4 * 5 + (n % 100 + n % 100 / 4)) := by omega
    simp only [january1Weekday, e, a1, a2, a3, a4]
    rw [b4, Int.tmod_eq_emod_of_nonneg (by omega)]
    omega
  have e : (isoWeek t.year (dayOf t)).2.2 = 1 + (dayOf t + january1Weekday t.year - 2).tmod 7 := by
    simp only [isoWeek]; (repeat' split) <;> rfl
  have e4 : dayOf t = (yearDay t : Int) := by simp [dayOf, yearDay]
  rw [e, hj, Int.tmod_eq_emod_of_nonneg (by omega)]
  simp only [weekDay]
  omega

/-- **A `date_spec` is evaluated as documented**, on a clock with any distance from UTC. -/
theorem isDateSpecEvaluator (offset : Int) : IsDateSpecEvaluator (specPasses offset) := by
  intro s t hs ht
  obtain ⟨s1, s2, s3, s4, s5, s6, s7, s8⟩ := hs
  have hd := dayOf_bounds t ht
  have hwd := weekday_eq t ht
  have ht' := ht
  obtain ⟨_, _, hm1, hm2, hd1, hd2, hh, hmi, hse⟩ := ht'
  have hg : gregorian (t.year : Int) (dayOf t) = (t.month, (t.day : Int)) :=
    gregorian_eq (shown offset t) t.month t.day (by simp only [shown]; omega)
      ⟨hm1, hm2, hd1, by simpa [shown] using hd2, by simp [shown, dayOf]⟩
  have e1 : (3600 * (t.hour : Int) + 60 * t.minute + t.second).tdiv 3600 = t.hour := by
    rw [Int.tdiv_eq_ediv_of_nonneg (by omega)]; omega
  have e2 : ((3600 * (t.hour : Int) + 60 * t.minute + t.second).tmod 3600).tdiv 60 = t.minute := by
    rw [Int.tmod_eq_emod_of_nonneg (by omega), Int.tdiv_eq_ediv_of_nonneg (by omega)]; omega
  have e3 : (3600 * (t.hour : Int) + 60 * t.minute + t.second).tmod 60 = t.second := by
    rw [Int.tmod_eq_emod_of_nonneg (by omega)]; omega
  have e4 : dayOf t = (yearDay t : Int) := by simp [dayOf, yearDay]
  have hp : specPasses offset s.write t = true ↔
      firstFailure (specChecks (specElement s.write) (shown offset t)) = .ok := by
    have := firstFailure_notWithin (specChecks (specElement s.write) (shown offset t))
    simp only [specPasses, evaluateDateSpec]
    generalize firstFailure (specChecks (specElement s.write) (shown offset t)) = o at this
    cases o <;> first | exact absurd rfl this | decide
  rw [hp, firstFailure_ok]
  simp only [specChecks, specElement, DateSpec.write, shown, hg, hwd, hourSeconds, e1, e2, e3,
    List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
  rw [e4, checkRange_iff _ _ _ (by decide) s8, checkRange_iff _ _ _ (by decide) s7,
    checkRange_iff _ _ _ (by decide) s4, checkRange_iff _ _ _ (by decide) s3,
    checkRange_iff _ _ _ (by decide) s2, checkRange_iff _ _ _ (by decide) s1,
    checkRange_iff _ _ _ (by decide) s6, checkRange_iff _ _ _ (by decide) s5]
  simp only [checkRange, Option.bind_none, true_and, and_true, DateSpec.Satisfied]
  constructor
  · rintro ⟨a, b, c, d, e, f, g, h⟩; exact ⟨f, e, d, c, h, g, b, a⟩
  · rintro ⟨f, e, d, c, h, g, b, a⟩; exact ⟨a, b, c, d, e, f, g, h⟩

end PcmkVerif.Proofs.Rule
