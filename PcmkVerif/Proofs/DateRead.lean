-- SPDX-License-Identifier: GPL-2.0-or-later
import PcmkVerif.Proofs.Date

/-!
# Dates and times: reading texts

Whether the model reads the texts of the specification (`PcmkVerif.Spec.Date`) as the instants they
name: with `Z`, and in the form of the documentation's example with a space before the distance from
UTC, it does; with the distance right after the time, as ISO 8601 writes it, it does not.
-/

namespace PcmkVerif.Proofs.Date

open PcmkVerif.Model PcmkVerif.Model.Date
open PcmkVerif.Spec.Date (DateTime Zone instant write writeSpaced twoDigits IsDateReader daysInYear
  daysInMonth daysBeforeYear daysBeforeMonth)

/-! ## Numbers -/

/-- A text is a number of one to four digits. -/
structure IsNum (ds : List Char) (n : Nat) : Prop where
  ne : ds ≠ []
  len : ds.length ≤ 4
  digits : ∀ c ∈ ds, c.isDigit = true
  value : Nat.ofDigitChars 10 ds 0 = n

theorem isNum_toDigits (n : Nat) (h : n < 10000) : IsNum (Nat.toDigits 10 n) n where
  ne := Nat.toDigits_ne_nil
  len := (Nat.length_toDigits_le_iff (by decide) (by decide)).2 (by omega)
  digits := fun _ hc => Nat.isDigit_of_mem_toDigits (b := 10) (by decide) (by decide) hc
  value := Nat.ofDigitChars_ten_toDigits

theorem isNum_year (n : Nat) (h : n < 10000) : IsNum (toString n).toList n := by
  have : (toString n).toList = Nat.toDigits 10 n := by simp
  rw [this]; exact isNum_toDigits n h

theorem isNum_two (n : Nat) (h : n < 100) : IsNum (twoDigits n).toList n := by
  have e : (twoDigits n).toList = [(n / 10).digitChar, (n % 10).digitChar] := by
    simp [twoDigits, String.toList_append, Nat.toDigits_of_lt_base, show n / 10 < 10 by omega,
      show n % 10 < 10 by omega]
  have : ∀ n : Fin 100, [(n.1 / 10).digitChar, (n.1 % 10).digitChar].all Char.isDigit = true ∧
      Nat.ofDigitChars 10 [(n.1 / 10).digitChar, (n.1 % 10).digitChar] 0 = n.1 := by decide
  have := this ⟨n, h⟩
  rw [e]
  exact ⟨by simp, by simp, by simpa using this.1, this.2⟩

theorem digit_facts {c : Char} (h : c.isDigit = true) :
    isCSpace c = false ∧ c ≠ '-' ∧ c ≠ '+' ∧ c ≠ 'Z' ∧ c ≠ ' ' ∧ c ≠ ':' ∧ c ≠ 'T' ∧
      c.toLower ≠ 'e' := by
  have hlow : c.toLower = c := by
    unfold Char.toLower
    simp only [Char.isDigit, Bool.and_eq_true, decide_eq_true_eq] at h
    have h2 := h.2
    split
    · rename_i hu
      exact absurd (UInt32.le_trans hu.1 h2) (by decide)
    · rfl
  rw [hlow]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · cases hs : isCSpace c with
    | false => rfl
    | true =>
      exfalso
      simp only [isCSpace, Bool.or_eq_true, decide_eq_true_eq] at hs
      rcases hs with ((((hs | hs) | hs) | hs) | hs) | hs <;> subst hs <;> simp at h
  all_goals intro e; subst e; simp at h

/-- No digit at the start of a text. -/
def NoDigit (text : List Char) : Prop := ∀ c ∈ text.head?, c.isDigit = false

theorem takeWhile_num {ds rest : List Char} (hd : ∀ c ∈ ds, c.isDigit = true) (hr : NoDigit rest) :
    (ds ++ rest).takeWhile Char.isDigit = ds := by
  rw [List.takeWhile_append_of_pos hd]
  cases rest with
  | nil => simp
  | cons c rest => simp [hr c (by simp)]

theorem noDigit_take {rest : List Char} (h : NoDigit rest) (k : Nat) : NoDigit (rest.take k) := by
  cases rest with
  | nil => simpa using h
  | cons c rest =>
    cases k with
    | zero => intro x hx; simp at hx
    | succ k => simpa [NoDigit] using h

theorem scan_num {ds rest : List Char} {n w : Nat} (h : IsNum ds n) (hr : NoDigit rest) (hw : 4 ≤ w) :
    scanUnsigned w (ds ++ rest) = some (n, rest) := by
  obtain ⟨hne, hlen, hdig, hval⟩ := h
  obtain ⟨c, ds', rfl⟩ : ∃ c ds', ds = c :: ds' := by
    cases ds with
    | nil => exact absurd rfl hne
    | cons c ds' => exact ⟨c, ds', rfl⟩
  obtain ⟨h1, h2, h3, _⟩ := digit_facts (hdig c (by simp))
  have hdrop : (c :: ds' ++ rest).dropWhile isCSpace = c :: ds' ++ rest := by simp [h1]
  have hsign : splitSign (c :: ds' ++ rest) = (false, c :: ds' ++ rest) := by
    simp only [List.cons_append]; unfold splitSign; split <;> simp_all
  have htake : ((c :: ds' ++ rest).take w).takeWhile Char.isDigit = c :: ds' := by
    rw [List.take_append, List.take_of_length_le (by omega)]
    exact takeWhile_num hdig (noDigit_take hr _)
  simp only [scanUnsigned, hdrop, hsign, Nat.sub_self, Nat.sub_zero, htake, hval]
  simp

theorem noDigit_cons {c : Char} {rest : List Char} (h : c.isDigit = false) : NoDigit (c :: rest) := by
  intro x hx; simp at hx; subst hx; exact h

theorem scan_three {a b c rest : List Char} {x y z : Nat} {sep : Char} (ha : IsNum a x) (hb : IsNum b y)
    (hc : IsNum c z) (hs : sep.isDigit = false) (hr : NoDigit rest) :
    scanFields [⟨[], anyWidth⟩, ⟨[sep], anyWidth⟩, ⟨[sep], anyWidth⟩]
      (a ++ sep :: (b ++ sep :: (c ++ rest))) = [x, y, z] := by
  simp [scanFields, scan_num ha (noDigit_cons hs) (w := anyWidth) (by decide),
    scan_num hb (noDigit_cons hs) (w := anyWidth) (by decide), scan_num hc hr (w := anyWidth) (by decide)]

theorem scan_two {a b : List Char} {x y : Nat} {sep : Char} (ha : IsNum a x) (hb : IsNum b y)
    (hs : sep.isDigit = false) :
    scanFields [⟨[], anyWidth⟩, ⟨[sep], anyWidth⟩, ⟨[sep], anyWidth⟩] (a ++ sep :: b) = [x, y] := by
  have hb' := scan_num hb (rest := []) (by intro c hc; simp at hc) (w := anyWidth) (by decide)
  rw [List.append_nil] at hb'
  simp [scanFields, scan_num ha (noDigit_cons hs) (w := anyWidth) (by decide), hb']

/-! ## Times and distances from UTC -/

theorem parseSeconds_three {a b c rest : List Char} {h m s : Nat} (ha : IsNum a h) (hb : IsNum b m)
    (hc : IsNum c s) (hr : NoDigit rest) (h1 : h < 24) (h2 : m < 60) (h3 : s < 60) :
    parseSeconds (a ++ ':' :: (b ++ ':' :: (c ++ rest))) = some (3600 * h + 60 * m + s : Int) := by
  have hs : (':' : Char).isDigit = false := by decide
  simp only [parseSeconds, scan_three ha hb hc hs hr, List.length_cons, List.length_nil, Nat.reduceAdd,
    Nat.reduceEqDiff, ↓reduceIte, List.isEmpty_cons, Bool.false_eq_true, false_and, List.getD_cons_zero,
    List.getD_cons_succ, show ¬ h ≥ 24 by omega, show ¬ (m ≥ 60 ∨ s ≥ 60) by omega, hourSeconds,
    Option.some.injEq]
  omega

theorem parseSeconds_two {a b : List Char} {h m : Nat} (ha : IsNum a h) (hb : IsNum b m)
    (h1 : h < 24) (h2 : m < 60) : parseSeconds (a ++ ':' :: b) = some (3600 * h + 60 * m : Int) := by
  have hs : (':' : Char).isDigit = false := by decide
  simp only [parseSeconds, scan_two ha hb hs, List.length_cons, List.length_nil, Nat.reduceAdd,
    Nat.reduceEqDiff, ↓reduceIte, List.isEmpty_cons, Bool.false_eq_true, false_and, List.getD_cons_zero,
    List.getD_cons_succ, List.getD_nil, show ¬ h ≥ 24 by omega, show ¬ (m ≥ 60 ∨ 0 ≥ 60) by omega,
    hourSeconds, Option.some.injEq]
  omega

theorem zone_ahead (h m : Nat) : (Zone.ahead h m).write.toList =
    '+' :: ((twoDigits h).toList ++ ':' :: (twoDigits m).toList) := by
  simp [Zone.write, String.toList_append]

theorem zone_behind (h m : Nat) : (Zone.behind h m).write.toList =
    '-' :: ((twoDigits h).toList ++ ':' :: (twoDigits m).toList) := by
  simp [Zone.write, String.toList_append]

/-- A distance from UTC as the specification writes it reads as that distance. -/
theorem parseOffset_zone (z : Zone) (hz : z.Valid) (hu : z ≠ .utc) :
    parseOffset z.write.toList = some z.seconds := by
  cases z with
  | utc => exact absurd rfl hu
  | ahead h m =>
    simp only [Zone.Valid] at hz
    simp only [zone_ahead, parseOffset, Zone.seconds,
      parseSeconds_two (isNum_two h (by omega)) (isNum_two m (by omega)) hz.1 hz.2]
  | behind h m =>
    simp only [Zone.Valid] at hz
    simp only [zone_behind, parseOffset, Zone.seconds,
      parseSeconds_two (isNum_two h (by omega)) (isNum_two m (by omega)) hz.1 hz.2.1, Option.map_some]

theorem num_lacks {ds : List Char} {n : Nat} (h : IsNum ds n) : 'Z' ∉ ds ∧ ' ' ∉ ds :=
  ⟨fun hc => (digit_facts (h.digits _ hc)).2.2.2.1 rfl,
    fun hc => (digit_facts (h.digits _ hc)).2.2.2.2.1 rfl⟩

theorem zone_lacks (z : Zone) (hz : z.Valid) (hu : z ≠ .utc) :
    'Z' ∉ z.write.toList ∧ ' ' ∉ z.write.toList := by
  cases z with
  | utc => exact absurd rfl hu
  | ahead h m =>
    simp only [Zone.Valid] at hz
    have a := num_lacks (isNum_two h (by omega)); have b := num_lacks (isNum_two m (by omega))
    simp [zone_ahead, a, b]
  | behind h m =>
    simp only [Zone.Valid] at hz
    have a := num_lacks (isNum_two h (by omega)); have b := num_lacks (isNum_two m (by omega))
    simp [zone_behind, a, b]

/-! ## Dates -/

/-- The day of a date in its year, as the model keeps it. -/
def dayOf (t : DateTime) : Int := daysBeforeMonth t.year t.month + t.day

/-- What follows the date, `tail`, begins with a space or a `T`. -/
theorem parseDate_date (clock : Int) (t : DateTime) (ht : t.Valid) (sep : Char) (time : List Char)
    (hs : sep = ' ' ∨ sep = 'T') :
    let text := (toString t.year).toList ++ '-' :: ((twoDigits t.month).toList ++
      '-' :: ((twoDigits t.day).toList ++ sep :: time))
    isTimeOnly text = false ∧ parseDate clock text =
      (parseTime clock time { year := t.year, day := dayOf t, seconds := 0, offset := 0 }).bind
        fun r => if isSensible r then some r else none := by
  obtain ⟨h1, h2, h3, h4, h5, h6, _⟩ := ht
  have hm := daysInMonth_bounds t.year t.month h3 h4
  have ny := isNum_year t.year (by omega)
  have nm := isNum_two t.month (by omega)
  have nd := isNum_two t.day (by omega)
  have hsep : sep.isDigit = false := by rcases hs with h | h <;> subst h <;> decide
  have hday : parseDay ((toString t.year).toList ++ '-' :: ((twoDigits t.month).toList ++
      '-' :: ((twoDigits t.day).toList ++ sep :: time))) =
      some { year := t.year, day := dayOf t, seconds := 0, offset := 0 } := by
    have hc : 1 ≤ t.month ∧ t.month ≤ 12 ∧ 1 ≤ t.year ∧ t.year < 2 ^ 31 ∧ 1 ≤ t.day ∧
        t.day ≤ monthDays t.month t.year := by
      rw [monthDays_eq _ _ (by omega)]; omega
    have hdash : ('-' : Char).isDigit = false := by decide
    simp only [parseDay, scan_three ny nm nd hdash (noDigit_cons hsep), List.length_cons,
      List.length_nil, Nat.reduceAdd, Nat.reduceEqDiff, ↓reduceIte, hc, and_self,
      ordinalDay_eq t.year t.month t.day (by omega) h3 h4 h5 h6, dayOf]
  have hrest : ((toString t.year).toList ++ '-' :: ((twoDigits t.month).toList ++
      '-' :: ((twoDigits t.day).toList ++ sep :: time))).dropWhile
        (fun c => c.isDigit || c = '-' || c = 'W') = sep :: time := by
    have hp : ∀ {ds n}, IsNum ds n → ∀ c ∈ ds,
        (c.isDigit || decide (c = '-') || decide (c = 'W')) = true :=
      fun h c hc => by simp [h.digits c hc]
    rw [List.dropWhile_append_of_pos (hp ny), List.dropWhile_cons_of_pos (by decide),
      List.dropWhile_append_of_pos (hp nm), List.dropWhile_cons_of_pos (by decide),
      List.dropWhile_append_of_pos (hp nd), List.dropWhile_cons_of_neg]
    rcases hs with h | h <;> subst h <;> decide
  have hlen : (toString t.year).toList.length = 4 := by
    have e : (toString t.year).toList = Nat.toDigits 10 t.year := by simp
    have := ny.len
    have h3 := Nat.length_toDigits_le_iff (b := 10) (n := t.year) (k := 3) (by decide) (by decide)
    rw [e] at *; omega
  generalize hY : (toString t.year).toList = Y at *
  match Y, hlen with
  | [a, b, c, d], _ =>
    have fa := digit_facts (ny.digits a (by simp))
    have fc := digit_facts (ny.digits c (by simp))
    have hep : isEpoch ([a, b, c, d] ++ '-' :: ((twoDigits t.month).toList ++
        '-' :: ((twoDigits t.day).toList ++ sep :: time))) = false := by
      simp [isEpoch, strEqCasei]
    refine ⟨by simp [isTimeOnly, fa, fc], ?_⟩
    simp only [parseDate, hep, hday, hrest]
    rcases hs with h | h <;> subst h <;> rfl

theorem dayOf_bounds (t : DateTime) (ht : t.Valid) : 1 ≤ dayOf t ∧ dayOf t ≤ yearDays t.year := by
  obtain ⟨h1, h2, h3, h4, h5, h6, _⟩ := ht
  rw [yearDays_eq]
  simp only [dayOf]
  generalize t.month = m at *
  have : m = 1 ∨ m = 2 ∨ m = 3 ∨ m = 4 ∨ m = 5 ∨ m = 6 ∨ m = 7 ∨ m = 8 ∨ m = 9 ∨ m = 10 ∨ m = 11 ∨
      m = 12 := by omega
  rcases this with h | h | h | h | h | h | h | h | h | h | h | h <;> subst h <;>
    simp only [daysInMonth, daysBeforeMonth, List.range_succ, List.range_zero, List.map_append,
      List.map_cons, List.map_nil, List.sum_append, List.sum_cons, List.sum_nil, List.nil_append,
      daysInYear] at h6 ⊢ <;>
    split <;> simp_all <;> omega

theorem zone_bounds (z : Zone) (hz : z.Valid) : -86400 < z.seconds ∧ z.seconds < 86400 := by
  cases z <;> simp only [Zone.Valid, Zone.seconds] at * <;> omega

/-! ## The reader -/

/-- The instant that the model reads from a text, as the specification speaks of it. -/
def readInstant (clock : Int) (text : String) : Option Int :=
  (parseDate clock text.toList).map sinceEpoch

/-- The model's date/time of a date, a time of day and a distance from UTC is the instant that the
specification gives them. -/
theorem sinceEpoch_instant (t : DateTime) (ht : t.Valid) (offset : Int) (h1 : -86400 < offset)
    (h2 : offset < 86400) :
    let r : Time := { year := t.year, day := dayOf t, seconds := 3600 * t.hour + 60 * t.minute + t.second,
                      offset := offset }
    isSensible r = true ∧ sinceEpoch r = instant t .utc - offset := by
  have hd := dayOf_bounds t ht
  obtain ⟨a, b, _, _, _, _, hh, hm, hs⟩ := ht
  have hyd := yearDays_bounds t.year
  refine ⟨?_, ?_⟩
  · simp only [isSensible, Bool.and_eq_true, decide_eq_true_eq, daySeconds]
    exact ⟨⟨⟨by omega, hd.2⟩, by omega⟩, decide_eq_true (by omega)⟩
  rw [sinceEpoch_eq _ (by refine ⟨?_, ?_, ?_, ?_, ?_, ?_, h1, h2⟩ <;> simp only <;> omega)]
  have e : daysBeforeYear 1970 = 719162 := by
    decide +kernel
  simp only [instantOf, clock_eq, dayNumber, instant, e, Zone.seconds, dayOf, Int.toNat_natCast]
  omega

/-- A time of day with a tail, on a date. -/
theorem parseTime_written (clock : Int) (t : DateTime) (ht : t.Valid) (tail : List Char) (offset : Int)
    (date : Time) (hr : NoDigit tail)
    (ho : (if 'Z' ∈ tail then some 0
      else if ' ' ∈ tail then parseOffset ((tail.dropWhile (· ≠ ' ')).dropWhile isCSpace)
      else some (localOffset clock)) = some offset) :
    parseTime clock ((twoDigits t.hour).toList ++ ':' :: ((twoDigits t.minute).toList ++
      ':' :: ((twoDigits t.second).toList ++ tail))) date =
      some { date with seconds := 3600 * t.hour + 60 * t.minute + t.second, offset := offset } := by
  obtain ⟨_, _, _, _, _, _, hh, hm, hs⟩ := ht
  have nh := isNum_two t.hour (by omega)
  have nm := isNum_two t.minute (by omega)
  have ns := isNum_two t.second (by omega)
  have lh := num_lacks nh; have lm := num_lacks nm; have ls := num_lacks ns
  have hp : ∀ {ds n}, IsNum ds n → ∀ c ∈ ds, decide (c ≠ ' ') = true :=
    fun h c hc => by simp [(digit_facts (h.digits c hc)).2.2.2.2.1]
  have hdrop : ((twoDigits t.hour).toList ++ ':' :: ((twoDigits t.minute).toList ++
      ':' :: ((twoDigits t.second).toList ++ tail))).dropWhile (fun c => decide (c ≠ ' ')) =
      tail.dropWhile (fun c => decide (c ≠ ' ')) := by
    rw [List.dropWhile_append_of_pos (hp nh), List.dropWhile_cons_of_pos (by decide),
      List.dropWhile_append_of_pos (hp nm), List.dropWhile_cons_of_pos (by decide),
      List.dropWhile_append_of_pos (hp ns)]
  have hZ : ('Z' ∈ (twoDigits t.hour).toList ++ ':' :: ((twoDigits t.minute).toList ++
      ':' :: ((twoDigits t.second).toList ++ tail))) ↔ 'Z' ∈ tail := by simp [lh, lm, ls]
  have hS : (' ' ∈ (twoDigits t.hour).toList ++ ':' :: ((twoDigits t.minute).toList ++
      ':' :: ((twoDigits t.second).toList ++ tail))) ↔ ' ' ∈ tail := by simp [lh, lm, ls]
  have hne : ¬ (3600 * t.hour + 60 * t.minute + t.second : Int) = daySeconds := by
    simp only [daySeconds]; omega
  simp only [parseTime, parseSeconds_three nh nm ns hr hh hm hs, hZ, hS, hdrop, Option.bind_eq_bind,
    Option.bind_some, hne, ↓reduceIte]
  by_cases h1 : 'Z' ∈ tail
  · simp only [h1, ↓reduceIte, Option.some.injEq] at ho ⊢
    rw [ho]
  · by_cases h2 : ' ' ∈ tail
    · simp only [h1, h2, ↓reduceIte] at ho ⊢
      rw [ho]; rfl
    · simp only [h1, h2, ↓reduceIte, Option.some.injEq] at ho ⊢
      rw [ho]

theorem write_toList (t : DateTime) (z : Zone) : (write t z).toList =
    (toString t.year).toList ++ '-' :: ((twoDigits t.month).toList ++ '-' :: ((twoDigits t.day).toList ++
      'T' :: ((twoDigits t.hour).toList ++ ':' :: ((twoDigits t.minute).toList ++
        ':' :: ((twoDigits t.second).toList ++ z.write.toList))))) := by
  simp only [write, String.toList_append, List.append_assoc]; rfl

theorem writeSpaced_toList (t : DateTime) (z : Zone) : (writeSpaced t z).toList =
    (toString t.year).toList ++ '-' :: ((twoDigits t.month).toList ++ '-' :: ((twoDigits t.day).toList ++
      ' ' :: ((twoDigits t.hour).toList ++ ':' :: ((twoDigits t.minute).toList ++
        ':' :: ((twoDigits t.second).toList ++ ' ' :: z.write.toList))))) := by
  simp only [writeSpaced, String.toList_append, List.append_assoc]; rfl

/-- **A date/time with `Z` is read as the instant it names.** -/
theorem read_utc (clock : Int) (t : DateTime) (ht : t.Valid) :
    readInstant clock (write t .utc) = some (instant t .utc) := by
  have hs := sinceEpoch_instant t ht 0 (by decide) (by decide)
  have e : Zone.utc.write.toList = ['Z'] := rfl
  simp only [readInstant, write_toList, (parseDate_date clock t ht 'T' _ (.inr rfl)).2, e,
    parseTime_written clock t ht ['Z'] 0 _ (noDigit_cons (by decide)) (by simp), Option.bind_some,
    hs.1, ↓reduceIte, Option.map_some, hs.2]
  simp

/-- **A date/time in the form of the documentation's example, with a space before the distance from
UTC, is read as the instant it names.** -/
theorem read_spaced (clock : Int) (t : DateTime) (z : Zone) (ht : t.Valid) (hz : z.Valid)
    (hu : z ≠ .utc) : readInstant clock (writeSpaced t z) = some (instant t z) := by
  have hb := zone_bounds z hz
  have hs := sinceEpoch_instant t ht z.seconds hb.1 hb.2
  have hl := zone_lacks z hz hu
  have hsp : ∃ c rest, z.write.toList = c :: rest ∧ isCSpace c = false := by
    cases z with
    | utc => exact absurd rfl hu
    | ahead h m => exact ⟨_, _, zone_ahead h m, by decide⟩
    | behind h m => exact ⟨_, _, zone_behind h m, by decide⟩
  obtain ⟨c, rest, hc, hc'⟩ := hsp
  have ho : (if 'Z' ∈ ' ' :: z.write.toList then some 0
      else if ' ' ∈ ' ' :: z.write.toList then
        parseOffset (((' ' :: z.write.toList).dropWhile (· ≠ ' ')).dropWhile isCSpace)
      else some (localOffset clock)) = some z.seconds := by
    have hd : ((' ' :: z.write.toList).dropWhile (fun c => decide (c ≠ ' '))).dropWhile isCSpace =
        z.write.toList := by
      rw [List.dropWhile_cons_of_neg (by decide), List.dropWhile_cons_of_pos (by decide), hc,
        List.dropWhile_cons_of_neg (by simp [hc'])]
    rw [hd, parseOffset_zone z hz hu]
    simp [hl]
  simp only [readInstant, writeSpaced_toList, (parseDate_date clock t ht ' ' _ (.inl rfl)).2,
    parseTime_written clock t ht _ _ _ (noDigit_cons (by decide)) ho, Option.bind_some,
    hs.1, ↓reduceIte, Option.map_some, hs.2]
  simp only [instant, Zone.seconds, Int.sub_zero]

/-- **The distance from UTC of ISO 8601's own form is ignored**: whatever distance the text
gives, the time gets the one that the code takes for the node's own (`localOffset`, which is another
than the node's west of UTC if it has minutes: `localOffset_west`). For a node less than a day from
UTC. -/
theorem read_iso_ignores_zone (clock : Int) (t : DateTime) (z : Zone) (ht : t.Valid) (hz : z.Valid)
    (hu : z ≠ .utc) (h1 : -86400 < localOffset clock) (h2 : localOffset clock < 86400) :
    readInstant clock (write t z) = some (instant t .utc - localOffset clock) := by
  have hs := sinceEpoch_instant t ht (localOffset clock) h1 h2
  have hl := zone_lacks z hz hu
  have hn : NoDigit z.write.toList := by
    cases z with
    | utc => exact absurd rfl hu
    | ahead h m => rw [zone_ahead]; exact noDigit_cons (by decide)
    | behind h m => rw [zone_behind]; exact noDigit_cons (by decide)
  simp only [readInstant, write_toList, (parseDate_date clock t ht 'T' _ (.inr rfl)).2,
    parseTime_written clock t ht _ (localOffset clock) _ hn (by simp [hl]), Option.bind_some,
    hs.1, ↓reduceIte, Option.map_some, hs.2]

/-- **So the model, like Pacemaker, is no reader as the specification asks for**: on a node that
keeps UTC, 1 January 2024 at midnight nine hours ahead of UTC is read as midnight UTC. -/
theorem not_isDateReader : ¬ IsDateReader readInstant := by
  intro h
  let t : DateTime := { year := 2024, month := 1, day := 1, hour := 0, minute := 0, second := 0 }
  have ht : t.Valid := by simp [t, DateTime.Valid, daysInMonth]
  have hz : (Zone.ahead 9 0).Valid := by simp [Zone.Valid]
  have h0 : localOffset 0 = 0 := by decide
  have a := h.complete 0 t (.ahead 9 0) ht hz
  rw [read_iso_ignores_zone 0 t _ ht hz (by simp) (by rw [h0]; decide) (by rw [h0]; decide), h0] at a
  simp only [instant, Zone.seconds, Option.some.injEq] at a
  omega

/-- West of UTC, the node's distance is taken wrong by twice its minutes: a node at -03:30 gives its
times -02:30. -/
theorem localOffset_west : localOffset (-(3 * 3600 + 30 * 60)) = -(2 * 3600 + 30 * 60) := by decide

end PcmkVerif.Proofs.Date
