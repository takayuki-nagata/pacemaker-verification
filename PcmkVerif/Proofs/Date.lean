-- SPDX-License-Identifier: GPL-2.0-or-later
import PcmkVerif.Spec.Date
import PcmkVerif.Model.Date
import PcmkVerif.Model.Date.Design
import PcmkVerif.Model.Date.Expect

/-!
# Dates and times: the arithmetic of the model

How the model's additions, comparison and calendar relate to the calendar of the specification
(`PcmkVerif.Spec.Date`), to the design properties (`PcmkVerif.Model.Date.Design`, theorems
`design_*`) and to our expectations (`PcmkVerif.Model.Date.Expect`, theorems `expect_*`).
-/

namespace PcmkVerif.Proofs.Date

open PcmkVerif.Model.Date
open PcmkVerif.Model.Date.Design
open PcmkVerif.Spec.Date (isLeap daysInYear daysInMonth daysBeforeYear daysBeforeMonth)

/-! ## The calendar -/

theorem leapYear_eq (y : Nat) : leapYear y = isLeap y := by
  have h4 : ((y : Int).tmod 4) = ((y % 4 : Nat) : Int) := rfl
  have h100 : ((y : Int).tmod 100) = ((y % 100 : Nat) : Int) := rfl
  have h400 : ((y : Int).tmod 400) = ((y % 400 : Nat) : Int) := rfl
  rw [Bool.eq_iff_iff]
  simp only [leapYear, isLeap, h4, h100, h400, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq,
    bne_iff_ne, decide_eq_true_eq, Bool.not_eq_true', decide_eq_false_iff_not, Bool.and_eq_false_iff]
  omega

/-- The model's years have as many days as the calendar's. -/
theorem yearDays_eq (y : Nat) : yearDays y = daysInYear y := by
  simp only [yearDays, daysInYear, leapYear_eq]; split <;> rfl

theorem yearDays_bounds (y : Int) : yearDays y = 365 ∨ yearDays y = 366 := by
  unfold yearDays; split <;> simp

/-- The model's months have as many days as the calendar's. -/
theorem monthDays_eq (m y : Nat) (hy : 1 ≤ y) : monthDays m y = daysInMonth y m := by
  have h : ¬ (y : Int) < 1 := by omega
  simp only [monthDays, h, ↓reduceIte]
  unfold daysInMonth
  split <;> first
    | rfl
    | (simp only [leapYear_eq]; split <;> rfl)
    | simp_all

/-- Every month has days, and none more than 31. -/
theorem daysInMonth_bounds (y m : Nat) (h1 : 1 ≤ m) (h2 : m ≤ 12) :
    28 ≤ daysInMonth y m ∧ daysInMonth y m ≤ 31 := by
  have : m = 1 ∨ m = 2 ∨ m = 3 ∨ m = 4 ∨ m = 5 ∨ m = 6 ∨ m = 7 ∨ m = 8 ∨ m = 9 ∨ m = 10 ∨ m = 11 ∨
      m = 12 := by omega
  rcases this with h | h | h | h | h | h | h | h | h | h | h | h <;> subst h <;>
    simp only [daysInMonth] <;> first | omega | (split <;> omega)

theorem daysBeforeYear_succ (y : Nat) (hy : 1 ≤ y) :
    daysBeforeYear (y + 1) = daysBeforeYear y + daysInYear y := by
  obtain ⟨n, rfl⟩ : ∃ n, y = n + 1 := ⟨y - 1, by omega⟩
  simp [daysBeforeYear, List.range_succ]

theorem daysBeforeMonth_succ (y m : Nat) (hm : 1 ≤ m) :
    daysBeforeMonth y (m + 1) = daysBeforeMonth y m + daysInMonth y m := by
  obtain ⟨n, rfl⟩ : ∃ n, m = n + 1 := ⟨m - 1, by omega⟩
  simp [daysBeforeMonth, List.range_succ]

/-! ## Adding days and seconds -/

/-- The days from the start of year 1 to day `d` of year `y`. -/
def dayNumber (y d : Int) : Int := daysBeforeYear y.toNat + (d - 1)

theorem dayNumber_next (y d : Int) (hy : 1 ≤ y) :
    dayNumber (y + 1) (d - yearDays y) = dayNumber y d := by
  obtain ⟨n, rfl⟩ : ∃ n : Nat, y = n := ⟨y.toNat, by omega⟩
  have := daysBeforeYear_succ n (by omega)
  have e : ((n : Int) + 1).toNat = n + 1 := by omega
  simp only [dayNumber, yearDays_eq, e, this, Int.toNat_natCast]
  omega

theorem normalizeUp_spec (y d : Int) (hy : 1 ≤ y) (hl : (normalizeUp y d).1 < lastYear) :
    dayNumber (normalizeUp y d).1 (normalizeUp y d).2 = dayNumber y d ∧
      y ≤ (normalizeUp y d).1 ∧ (normalizeUp y d).2 ≤ yearDays (normalizeUp y d).1 ∧
      (1 ≤ d → 1 ≤ (normalizeUp y d).2) := by
  fun_induction normalizeUp y d with
  | case1 y d h1 h2 => simp only [lastYear] at *; omega
  | case2 y d h1 h2 ih =>
    obtain ⟨a, b, c, e⟩ := ih (by omega) hl
    rw [dayNumber_next y d hy] at a
    exact ⟨a, by omega, c, fun _ => e (by omega)⟩
  | case3 y d h => exact ⟨rfl, Int.le_refl _, Int.not_lt.mp h, id⟩

theorem normalizeDown_spec (y d : Int) (hy : 1 ≤ y) :
    1 ≤ (normalizeDown y d).1 ∧ 1 ≤ (normalizeDown y d).2 ∧ (normalizeDown y d).1 ≤ y ∧
      (0 ≤ dayNumber y d →
        dayNumber (normalizeDown y d).1 (normalizeDown y d).2 = dayNumber y d) ∧
      (dayNumber y d < 0 → normalizeDown y d = (1, 1)) ∧
      (d ≤ yearDays y → (normalizeDown y d).2 ≤ yearDays (normalizeDown y d).1) := by
  fun_induction normalizeDown y d with
  | case1 y d h1 h2 =>
    have : y = 1 := by omega
    subst this
    have e : daysBeforeYear 1 = 0 := rfl
    have : dayNumber 1 d = d - 1 := by simp [dayNumber, e]
    have := yearDays_bounds 1
    refine ⟨by omega, by omega, by omega, by omega, fun _ => rfl, fun _ => ?_⟩
    simp only; omega
  | case2 y d h1 h2 ih =>
    obtain ⟨a, b, c, e, f, g⟩ := ih (by omega)
    have hn := dayNumber_next (y - 1) (d + yearDays (y - 1)) (by omega)
    rw [show y - 1 + 1 = y by omega, show d + yearDays (y - 1) - yearDays (y - 1) = d by omega] at hn
    rw [← hn] at e f
    exact ⟨a, b, by omega, e, f, fun _ => g (by omega)⟩
  | case3 y d h =>
    have : 0 ≤ dayNumber y d := by simp only [dayNumber]; omega
    exact ⟨by omega, by simp only; omega, by omega, fun _ => rfl, by omega, id⟩

theorem clock_eq (t : Time) : clock t = 86400 * dayNumber t.year t.day + t.seconds := rfl

/-- Adding days moves the day by exactly that many, as long as the result is after the first day of
year 1 and before the last year there is. -/
theorem addDays_number (t : Time) (n : Int) (hy : 1 ≤ t.year) (hl : (addDays t n).year < lastYear)
    (h0 : 0 ≤ dayNumber t.year t.day + n) :
    dayNumber (addDays t n).year (addDays t n).day = dayNumber t.year t.day + n := by
  have e : dayNumber t.year (t.day + n) = dayNumber t.year t.day + n := by
    simp only [dayNumber]; omega
  unfold addDays at hl ⊢
  by_cases hp : n > 0
  · simp only [hp, ↓reduceIte] at hl ⊢
    rw [(normalizeUp_spec _ _ hy hl).1, e]
  · by_cases hn : n < 0
    · simp only [hp, hn, ↓reduceIte] at hl ⊢
      rw [(normalizeDown_spec _ _ hy).2.2.2.1 (by omega), e]
    · simp only [hp, hn, ↓reduceIte]
      omega

theorem addDays_first (t : Time) (n : Int) (hy : 1 ≤ t.year) (hd : 1 ≤ t.day)
    (h : dayNumber t.year t.day + n < 0) : addDays t n = { t with year := 1, day := 1 } := by
  have h0 : 0 ≤ dayNumber t.year t.day := by simp only [dayNumber]; omega
  have hp : ¬ n > 0 := by omega
  have hn : n < 0 := by omega
  have e : dayNumber t.year (t.day + n) < 0 := by simp only [dayNumber] at *; omega
  simp only [addDays, hp, hn, ↓reduceIte, (normalizeDown_spec _ _ hy).2.2.2.2.1 e]

theorem addDays_keeps (t : Time) (n : Int) :
    (addDays t n).seconds = t.seconds ∧ (addDays t n).offset = t.offset := ⟨rfl, rfl⟩

/-- A day after year 1 has a number that is not below 0, and is not the day 0 of year 1. -/
theorem after_year_one {t : Time} {n : Int} (hy : 1 ≤ t.year) (hd : 1 ≤ t.day)
    (h2 : 2 ≤ (addDays t n).year) : 0 ≤ dayNumber t.year t.day + n := by
  by_cases h : 0 ≤ dayNumber t.year t.day + n
  · exact h
  · rw [addDays_first t n hy hd (by omega)] at h2
    simp at h2

theorem lastYear_eq : lastYear = 2147483647 := rfl

theorem design_addDays (t : Time) (n : Int) : designAddDays ⟨t, n, addDays t n⟩ := by
  intro hb ha
  simp only [InScope] at hb ha
  have h0 := after_year_one (n := n) (by omega) hb.2.2.1 ha.1
  have := addDays_number t n (by omega) (by simp only [lastYear_eq]; omega) h0
  refine ⟨?_, rfl, rfl⟩
  simp only [clock_eq, this, (addDays_keeps t n).1]
  omega

theorem design_yearOne (t : Time) (n : Int) : designYearOne ⟨t, n, addDays t n⟩ := by
  intro hy hd h
  exact addDays_first t n hy hd (by simpa only [dayNumber] using h)

/-- What `addSeconds` does to the time of day, and the days it adds. -/
theorem addSeconds_split (t : Time) (n : Int) (h0 : 0 ≤ t.seconds) (h1 : t.seconds ≤ 86400) :
    ∃ s k : Int, addSeconds t n = addDays { t with seconds := s } k ∧ 0 ≤ s ∧ s ≤ 86400 ∧
      86400 * k + s = t.seconds + n ∧
      (t.seconds < 86400 → (s = 86400 ↔ t.seconds + n.tmod 86400 = 86400)) := by
  have hdiv := Int.mul_tdiv_add_tmod n 86400
  have hlt := Int.tmod_lt_of_pos n (show (0 : Int) < 86400 by decide)
  have hgt : -86400 < n.tmod 86400 := by
    have := Int.lt_tmod_of_pos n (show (0 : Int) < 86400 by decide); omega
  simp only [addSeconds, daySeconds]
  by_cases hover : t.seconds + n.tmod 86400 > 86400
  · simp only [hover, ↓reduceIte]
    exact ⟨_, _, rfl, by omega, by omega, by omega, by omega⟩
  · by_cases hunder : t.seconds + n.tmod 86400 < 0
    · simp only [hover, hunder, ↓reduceIte]
      exact ⟨_, _, rfl, by omega, by omega, by omega, by omega⟩
    · simp only [hover, hunder, ↓reduceIte]
      exact ⟨_, _, rfl, by omega, by omega, by omega, by omega⟩

theorem design_addSeconds (t : Time) (n : Int) : designAddSeconds ⟨t, n, addSeconds t n⟩ := by
  intro hb ha
  simp only [InScope] at hb ha
  obtain ⟨s, k, he, hs0, hs1, hsum, _⟩ := addSeconds_split t n hb.2.2.2.2.1 hb.2.2.2.2.2
  rw [he] at ha ⊢
  have h0 := after_year_one (t := { t with seconds := s }) (n := k) (by simp; omega) hb.2.2.1 ha.1
  have := addDays_number { t with seconds := s } k (by simp; omega) (by simp only [lastYear_eq]; omega) h0
  refine ⟨?_, rfl⟩
  simp only [clock_eq, this, (addDays_keeps _ k).1]
  omega

theorem design_dayEnd (t : Time) (n : Int) : designDayEnd ⟨t, n, addSeconds t n⟩ := by
  intro hb hlt
  simp only [InScope] at hb hlt
  obtain ⟨s, k, he, _, _, _, hend⟩ := addSeconds_split t n hb.2.2.2.2.1 hb.2.2.2.2.2
  simp only [he, (addDays_keeps _ k).1]
  exact hend hlt

theorem design_addYears (t : Time) (n : Int) : designAddYears ⟨t, n, addYears t n⟩ := by
  intro h1 h2 h3
  simp only at h1 h2 h3
  have a : ¬ (n > 0 ∧ t.year + n > lastYear) := by simp only [lastYear_eq]; omega
  have b : ¬ (n < 0 ∧ t.year + n < 1) := by omega
  simp only [addYears, a, b, ↓reduceIte]

/-! ## Months -/

theorem monthStart_eq (y n : Nat) (hy : 1 ≤ y) : monthStart y n = daysBeforeMonth y (n + 1) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [monthStart, ih, monthDays_eq _ _ hy, daysBeforeMonth_succ y (n + 1) (by omega)]
    omega

/-- The day of the year of a date is the one the calendar gives. -/
theorem ordinalDay_eq (y m d : Nat) (hy : 1 ≤ y) (hm : 1 ≤ m) (hm' : m ≤ 12) (hd : 1 ≤ d)
    (hd' : d ≤ daysInMonth y m) : ordinalDay y m d = daysBeforeMonth y m + d := by
  have h31 := daysInMonth_bounds y m hm hm'
  have hc : 0 < (y : Int) ∧ 1 ≤ m ∧ m ≤ 12 ∧ 1 ≤ (d : Int) ∧ (d : Int) ≤ 31 := by omega
  obtain ⟨n, rfl⟩ : ∃ n, m = n + 1 := ⟨m - 1, by omega⟩
  simp only [ordinalDay, hc, and_self, ↓reduceIte, Nat.add_sub_cancel, monthStart_eq _ _ hy]
  omega

/-- Taking whole months off gives back the month and day that the days before them were added to. -/
theorem splitMonths_eq (y left k m d : Nat) (hy : 1 ≤ y) (hk : 1 ≤ k) (hkm : k ≤ m) (hm : m ≤ 12)
    (hl : left + k = 13) (hd : 1 ≤ d) (hd' : d ≤ daysInMonth y m) :
    splitMonths y left k (daysBeforeMonth y m + d - daysBeforeMonth y k) = (m, (d : Int)) := by
  induction left generalizing k with
  | zero => omega
  | succ left ih =>
    have hmono : ∀ j, k + j ≤ m → daysBeforeMonth y k ≤ daysBeforeMonth y (k + j) := by
      intro j
      induction j with
      | zero => intro _; exact Nat.le_refl _
      | succ j ihj =>
        intro h
        have := daysBeforeMonth_succ y (k + j) (by omega)
        have := ihj (by omega)
        simp only [← Nat.add_assoc] at *; omega
    have hle := hmono (m - k) (by omega)
    rw [show k + (m - k) = m by omega] at hle
    have h0 : ¬ (daysBeforeMonth y m + d - daysBeforeMonth y k : Int) ≤ 0 := by omega
    simp only [splitMonths, h0, ↓reduceIte, monthDays_eq _ _ hy]
    by_cases hkm' : k = m
    · subst hkm'
      have : (daysBeforeMonth y k + d - daysBeforeMonth y k : Int) ≤ daysInMonth y k := by omega
      simp only [this, ↓reduceIte]
      congr 1; omega
    · have hs := daysBeforeMonth_succ y k hk
      have hle2 : daysBeforeMonth y (k + 1) ≤ daysBeforeMonth y m := by
        have h2 : ∀ j, k + 1 + j ≤ m → daysBeforeMonth y (k + 1) ≤ daysBeforeMonth y (k + 1 + j) := by
          intro j
          induction j with
          | zero => intro _; exact Nat.le_refl _
          | succ j ihj =>
            intro h
            have := daysBeforeMonth_succ y (k + 1 + j) (by omega)
            have := ihj (by omega)
            simp only [← Nat.add_assoc] at *; omega
        have := h2 (m - (k + 1)) (by omega)
        rwa [show k + 1 + (m - (k + 1)) = m by omega] at this
      have : ¬ (daysBeforeMonth y m + d - daysBeforeMonth y k : Int) ≤ daysInMonth y k := by omega
      simp only [this, ↓reduceIte]
      have := ih (k + 1) (by omega) (by omega) (by omega)
      rw [← this]
      congr 1; omega

/-- The model's month and day of a day of the year are the calendar's. -/
theorem gregorian_eq (t : Time) (m d : Nat) (hy : 1 ≤ t.year) (h : IsDate t m d) :
    gregorian t.year t.day = (m, (d : Int)) := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := h
  obtain ⟨y, hy'⟩ : ∃ y : Nat, t.year = y := ⟨t.year.toNat, by omega⟩
  rw [hy'] at h4 h5 ⊢
  simp only [Int.toNat_natCast] at h4 h5
  have h0 : ¬ (y : Int) = 0 := by omega
  have := splitMonths_eq y 12 1 m d (by omega) (by omega) (by omega) h2 (by omega) h3 h4
  have e : daysBeforeMonth y 1 = 0 := rfl
  simp only [gregorian, h0, ↓reduceIte, h5]
  rw [← this, e]; simp

theorem design_addMonths (t : Time) (n : Int) : designAddMonths ⟨t, n, addMonths t n⟩ := by
  intro m d hb ha hd
  simp only [InScope] at hb ha hd ⊢
  have hg := gregorian_eq t m d (by omega) hd
  obtain ⟨h1, h2, h3, h4, h5⟩ := hd
  have h13 : ¬ (m = 13 ∧ 0 ≤ n) := by omega
  have hyear : (addMonths t n).year = (12 * t.year + (m - 1 : Int) + n).fdiv 12 := by
    simp [addMonths, hg, shiftMonths, h13]
  have hday : (addMonths t n).day = ordinalDay ((12 * t.year + (m - 1 : Int) + n).fdiv 12)
      (((12 * t.year + (m - 1 : Int) + n).fmod 12).toNat + 1)
      (min d (monthDays (((12 * t.year + (m - 1 : Int) + n).fmod 12).toNat + 1)
        ((12 * t.year + (m - 1 : Int) + n).fdiv 12))) := by
    simp [addMonths, hg, shiftMonths, h13]
  rw [Int.fdiv_eq_ediv_of_nonneg _ (by decide)] at hyear hday
  rw [Int.fmod_eq_emod_of_nonneg _ (by decide)] at hday
  obtain ⟨y', hy'⟩ : ∃ y' : Nat, (addMonths t n).year = y' := ⟨_, (Int.toNat_of_nonneg (by omega)).symm⟩
  rw [← hyear, hy'] at hday
  rw [hy'] at hyear ha ⊢
  refine ⟨((12 * t.year + (m - 1 : Int) + n) % 12).toNat + 1, by omega, ?_, rfl, rfl⟩
  generalize hm' : ((12 * t.year + (m - 1 : Int) + n) % 12).toNat + 1 = m' at hday ⊢
  have hpos := daysInMonth_bounds y' m' (by omega) (by omega)
  rw [monthDays_eq _ _ (by omega),
    show min (d : Int) (daysInMonth y' m') = (min d (daysInMonth y' m') : Nat) by omega,
    ordinalDay_eq y' m' _ (by omega) (by omega) (by omega) (by omega) (by omega)] at hday
  simp only [IsDate, hy', Int.toNat_natCast, hday]
  refine ⟨by omega, by omega, by omega, by omega, by simp⟩

/-! ## UTC, comparing, and the seconds since the epoch -/

/-- A date/time as a text, a clock or an addition gives it, in the years from 2 to 9999: a day that its
year has, a time of day up to 24:00:00, which an addition can leave, and less than a day from UTC. -/
def Ordinary (t : Time) : Prop :=
  2 ≤ t.year ∧ t.year ≤ 9999 ∧ 1 ≤ t.day ∧ t.day ≤ yearDays t.year ∧ 0 ≤ t.seconds ∧
    t.seconds ≤ 86400 ∧ -86400 < t.offset ∧ t.offset < 86400

/-- The instant of a date/time in seconds, from the start of year 1 in UTC. -/
def instantOf (t : Time) : Int := clock t - t.offset

theorem normalizeUp_year (y d : Int) : (normalizeUp y d).1 ≤ y + d.toNat := by
  fun_induction normalizeUp y d with
  | case1 y d h1 h2 => simp only; omega
  | case2 y d h1 h2 ih => have := yearDays_bounds y; omega
  | case3 y d h => simp only; omega

/-- Converting to UTC keeps the instant, and leaves a day from 1 on and a time of day up to
24:00:00. -/
theorem toUtc_spec (t : Time) (h : Ordinary t) :
    clock (toUtc t) = instantOf t ∧ 1 ≤ (toUtc t).year ∧ 1 ≤ (toUtc t).day ∧
      (toUtc t).day ≤ yearDays (toUtc t).year ∧
      0 ≤ (toUtc t).seconds ∧ (toUtc t).seconds ≤ 86400 := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := h
  by_cases h0 : t.offset = 0
  · simp only [toUtc, h0, ↓reduceIte, instantOf]
    refine ⟨by omega, by omega, h3, h4, h5, by omega⟩
  · have hb := yearDays_bounds t.year
    obtain ⟨s, k, he, hs0, hs1, hsum, _⟩ :=
      addSeconds_split { t with offset := 0 } (-t.offset) h5 (by simp only; omega)
    simp only at hsum
    have hk : -1 ≤ k ∧ k ≤ 1 := by omega
    have hone : 365 ≤ dayNumber t.year t.day := by
      obtain ⟨n, hn⟩ : ∃ n : Nat, t.year = (n + 2 : Nat) := ⟨t.year.toNat - 2, by omega⟩
      have h2 : ∀ n, 365 ≤ daysBeforeYear (n + 2) := by
        intro n
        induction n with
        | zero => decide
        | succ n ih =>
          have := daysBeforeYear_succ (n + 2) (by omega)
          rw [show n + 1 + 2 = n + 2 + 1 by omega]
          omega
      have := h2 n
      simp only [dayNumber, hn, Int.toNat_natCast]
      omega
    have hyear : (addDays { t with offset := 0, seconds := s } k).year < lastYear := by
      have hu := normalizeUp_year t.year (t.day + k)
      have hd := (normalizeDown_spec t.year (t.day + k) (by omega)).2.2.1
      simp only [addDays, lastYear_eq]
      split
      · omega
      · split <;> omega
    have hnum := addDays_number { t with offset := 0, seconds := s } k (by simp only; omega) hyear
      (by simp only; omega)
    have hrange : 1 ≤ (addDays { t with offset := 0, seconds := s } k).year ∧
        1 ≤ (addDays { t with offset := 0, seconds := s } k).day ∧
        (addDays { t with offset := 0, seconds := s } k).day ≤
          yearDays (addDays { t with offset := 0, seconds := s } k).year := by
      simp only [addDays] at hyear ⊢
      split at hyear
      · rename_i hp
        have := normalizeUp_spec t.year (t.day + k) (by omega) hyear
        simp only [hp, ↓reduceIte]
        exact ⟨by omega, this.2.2.2 (by omega), this.2.2.1⟩
      · rename_i hp
        by_cases hn : k < 0
        · have := normalizeDown_spec t.year (t.day + k) (by omega)
          simp only [hp, hn, ↓reduceIte]
          exact ⟨this.1, this.2.1, this.2.2.2.2.2 (by omega)⟩
        · simp only [hp, hn, ↓reduceIte]
          exact ⟨by omega, h3, h4⟩
    simp only [toUtc, h0, ↓reduceIte, he]
    refine ⟨?_, hrange.1, hrange.2.1, hrange.2.2, hs0, hs1⟩
    simp only [clock_eq, hnum, instantOf, (addDays_keeps _ k).1]
    omega

theorem yearsStart_eq (n : Nat) : yearsStart n = daysBeforeYear (n + 1) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have := daysBeforeYear_succ (n + 1) (by omega)
    have e : ((n : Int) + 1) = ((n + 1 : Nat) : Int) := by omega
    rw [yearsStart, ih, e, yearDays_eq]
    omega

/-- The seconds since the epoch of a date/time are those of the instant it names. -/
theorem sinceEpoch_eq (t : Time) (h : Ordinary t) : sinceEpoch t = instantOf t - 62135596800 := by
  obtain ⟨hc, hy, hd, _⟩ := toUtc_spec t h
  have e : ((toUtc t).year - 1).toNat + 1 = (toUtc t).year.toNat := by omega
  have hd' : (toUtc t).day > 0 := by omega
  simp only [sinceEpoch, yearsStart_eq, e, hd', ↓reduceIte, daySeconds, ← hc, clock_eq, dayNumber]
  omega

theorem daysBeforeYear_mono (a b : Nat) (ha : 1 ≤ a) (h : a < b) :
    daysBeforeYear a + daysInYear a ≤ daysBeforeYear b := by
  obtain ⟨k, rfl⟩ : ∃ k, b = a + 1 + k := ⟨b - a - 1, by omega⟩
  induction k with
  | zero => have := daysBeforeYear_succ a ha; simp only [Nat.add_zero]; omega
  | succ k ih =>
    have := ih (by omega)
    have := daysBeforeYear_succ (a + 1 + k) (by omega)
    simp only [← Nat.add_assoc] at *; omega

theorem dayNumber_lt (y y' d d' : Int) (hy : 1 ≤ y) (h : y < y') (hd : d ≤ yearDays y) (hd' : 1 ≤ d') :
    dayNumber y d < dayNumber y' d' := by
  have := daysBeforeYear_mono y.toNat y'.toNat (by omega) (by omega)
  have e := yearDays_eq y.toNat
  rw [Int.toNat_of_nonneg (by omega)] at e
  simp only [dayNumber]
  omega

theorem sign_lt (a b : Int) : sign a b = -1 ↔ a < b := by
  simp only [sign]; split <;> first | omega | (split <;> omega)

theorem sign_eq (a b : Int) : sign a b = 0 ↔ a = b := by
  simp only [sign]; split <;> first | omega | (split <;> omega)

theorem sign_cases (a b : Int) : sign a b = -1 ∨ sign a b = 0 ∨ sign a b = 1 := by
  simp only [sign]; split <;> first | omega | (split <;> omega)

theorem design_compare (a b : Time) : designCompare ⟨a, b, toUtc a, toUtc b, compareTimes a b⟩ := by
  have hutc : ∀ t : Time, designAddSeconds ⟨t, -t.offset, { toUtc t with offset := t.offset }⟩ := by
    intro t hb ha
    by_cases h0 : t.offset = 0
    · simp only [toUtc, h0, ↓reduceIte, clock_eq]; simp
    · simp only [toUtc, h0, ↓reduceIte] at ha ⊢
      have := design_addSeconds { t with offset := 0 } (-t.offset) hb ha
      exact ⟨this.1, trivial⟩
  refine ⟨hutc a, hutc b, ?_, ?_, ?_⟩ <;> simp only [compareTimes]
  · split
    · rw [sign_lt]; omega
    · split
      · rw [sign_lt]; omega
      · rw [sign_lt]; omega
  · split
    · rw [sign_eq]; omega
    · split
      · rw [sign_eq]; omega
      · rw [sign_eq]; omega
  · split
    · exact sign_cases _ _
    · split <;> exact sign_cases _ _

/-- **Two date/times compare as the instants they name, unless one of them is at 24:00:00 in UTC.** -/
theorem compare_instants (a b : Time) (ha : Ordinary a) (hb : Ordinary b)
    (ha' : (toUtc a).seconds < 86400) (hb' : (toUtc b).seconds < 86400) :
    (compareTimes a b < 0 ↔ instantOf a < instantOf b) ∧
      (compareTimes a b = 0 ↔ instantOf a = instantOf b) := by
  obtain ⟨ca, ya, da, da', sa, _⟩ := toUtc_spec a ha
  obtain ⟨cb, yb, db, db', sb, _⟩ := toUtc_spec b hb
  obtain ⟨_, _, hlt, heq, hc⟩ := design_compare a b
  simp only at hlt heq hc
  have hneg : compareTimes a b < 0 ↔ compareTimes a b = -1 := by omega
  rw [hneg, hlt, heq, ← ca, ← cb, clock_eq, clock_eq]
  rcases Int.lt_trichotomy (toUtc a).year (toUtc b).year with h | h | h
  · have := dayNumber_lt _ _ _ _ ya h da' db; omega
  · have e : daysBeforeYear (toUtc a).year.toNat = daysBeforeYear (toUtc b).year.toNat := by rw [h]
    simp only [dayNumber, e]; omega
  · have := dayNumber_lt _ _ _ _ yb h db' da; omega

/-! ## Our expectations -/

/-- The model's date/times, as our expectations speak of them. -/
def times : Expect.Times Time where
  real := Ordinary
  instant := instantOf
  date t := (t.year.toNat, (gregorian t.year t.day).1, (gregorian t.year t.day).2.toNat)
  compare := compareTimes

/-- 19:00:00 -05:00 on 1 January 2024 is found earlier than 00:00:00 UTC on 2 January, the same
instant: what comes to midnight in UTC stays at 24:00:00 of the day before. -/
theorem compare_same_instant :
    let a : Time := { year := 2024, day := 1, seconds := 68400, offset := -18000 }
    let b : Time := { year := 2024, day := 2, seconds := 0, offset := 0 }
    Ordinary a ∧ Ordinary b ∧ instantOf a = instantOf b ∧ compareTimes a b = -1 := by
  have h : compareTimes { year := 2024, day := 1, seconds := 68400, offset := -18000 }
      { year := 2024, day := 2, seconds := 0, offset := 0 } = -1 := by
    simp [compareTimes, toUtc, addSeconds, addDays, daySeconds, sign, Int.tmod, Int.tdiv]
  have hy : yearDays 2024 = 366 := by decide
  refine ⟨?_, ?_, ?_, h⟩
  · simp only [Ordinary, hy]; omega
  · simp only [Ordinary, hy]; omega
  · simp only [instantOf, clock]; omega

/-- **The model, like Pacemaker, does not compare times by the instants they name.** -/
theorem expect_sameInstant_violated : ¬ Expect.expectSameInstant times := by
  intro h
  obtain ⟨ha, hb, hi, hc⟩ := compare_same_instant
  have := ((h _ _ ha hb).2).2 hi
  simp only [times] at this
  rw [hc] at this
  exact absurd this (by decide)

theorem normalizeUp_forward (y d e : Int) (hy : 1 ≤ y) (h1 : e ≤ d) (h2 : e ≤ yearDays y) :
    dayNumber y e ≤ dayNumber (normalizeUp y d).1 (normalizeUp y d).2 := by
  fun_induction normalizeUp y d generalizing e with
  | case1 y d h3 h4 => simp only [dayNumber]; omega
  | case2 y d h3 h4 ih =>
    have := yearDays_bounds (y + 1)
    have := ih 1 (by omega) (by omega) (by omega)
    have := dayNumber_lt y (y + 1) e 1 hy (by omega) h2 (by omega)
    omega
  | case3 y d h => simp only [dayNumber]; omega

theorem addDays_forward (t : Time) (n : Int) (hy : 1 ≤ t.year) (hd : t.day ≤ yearDays t.year)
    (hn : 0 ≤ n) : dayNumber t.year t.day ≤ dayNumber (addDays t n).year (addDays t n).day := by
  by_cases hp : n > 0
  · simp only [addDays, hp, ↓reduceIte]
    exact normalizeUp_forward _ _ _ hy (by omega) hd
  · simp only [addDays, hp, show ¬ n < 0 by omega, ↓reduceIte]
    omega

/-- Adding days never goes back. -/
theorem expect_addDays_forward : Expect.expectAddForward times addDays := by
  intro t n ⟨h1, _, _, h4, _⟩ hn
  have := addDays_forward t n (by omega) h4 (by omega)
  simp only [times, instantOf, clock_eq, (addDays_keeps t n).1, (addDays_keeps t n).2]
  omega

/-- Adding seconds never goes back. -/
theorem expect_addSeconds_forward : Expect.expectAddForward times addSeconds := by
  intro t n ⟨h1, _, _, h4, h5, h6, _⟩ hn
  obtain ⟨s, k, he, hs0, hs1, hsum, _⟩ := addSeconds_split t n h5 (by omega)
  have := addDays_forward { t with seconds := s } k (by simp only; omega) h4 (by omega)
  simp only at this
  by_cases hk : k = 0
  · subst hk
    simp only [times, he, instantOf, clock_eq, addDays]
    simp only [gt_iff_lt, Int.lt_irrefl, ↓reduceIte]
    omega
  · have hnext : dayNumber t.year t.day + 1 ≤ dayNumber (addDays { t with seconds := s } k).year
        (addDays { t with seconds := s } k).day ∨ t.seconds ≤ s := by
      by_cases hs : t.seconds ≤ s
      · exact .inr hs
      · left
        simp only [addDays, show k > 0 by omega, ↓reduceIte]
        by_cases hlast : t.day + 1 ≤ yearDays t.year
        · have := normalizeUp_forward t.year (t.day + k) (t.day + 1) (by omega) (by omega) hlast
          simp only [dayNumber] at *; omega
        · have hover : t.day + k > yearDays t.year := by omega
          have hl : ¬ t.year + 1 > lastYear := by simp only [lastYear_eq]; omega
          rw [normalizeUp]
          simp only [hover, hl, ↓reduceIte]
          have hb := yearDays_bounds (t.year + 1)
          have := normalizeUp_forward (t.year + 1) (t.day + k - yearDays t.year) 1 (by omega) (by omega)
            (by omega)
          have := dayNumber_lt t.year (t.year + 1) t.day 1 (by omega) (by omega) h4 (by omega)
          omega
    simp only [times, he, instantOf, clock_eq, (addDays_keeps _ k).1, (addDays_keeps _ k).2]
    omega

/-- **The model, like Pacemaker, does not keep the month and day when it adds years**: 1 March 2024
plus a year is 2 March 2025. -/
theorem expect_yearKeepsDate_violated : ¬ Expect.expectYearKeepsDate times addYears := by
  intro h
  have := h { year := 2024, day := 61, seconds := 0, offset := 0 } 1 2024 3 1
    (by have hy : yearDays 2024 = 366 := by decide
        simp only [times, Ordinary, hy]; omega)
    (by decide) (by decide) (by decide)
  revert this
  decide

end PcmkVerif.Proofs.Date
