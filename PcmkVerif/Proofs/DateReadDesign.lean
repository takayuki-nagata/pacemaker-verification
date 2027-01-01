-- SPDX-License-Identifier: GPL-2.0-or-later
import PcmkVerif.Proofs.DateRead

/-!
# Dates and times: what the model does with a text

The design properties of reading (`PcmkVerif.Model.Date.Design`) hold of every text that the model
accepts (`design_*`).
-/

namespace PcmkVerif.Proofs.Date

open PcmkVerif.Model PcmkVerif.Model.Date PcmkVerif.Model.Date.Design
open PcmkVerif.Spec.Date (Zone twoDigits)

/-- What the model takes for the time in a text. -/
def timeIn (text : List Char) : Option (List Char) :=
  if isEpoch text then none
  else match text.dropWhile fun c => c.isDigit || c = '-' || c = 'W' with
    | ' ' :: time | 'T' :: time => some time
    | _ => none

/-- The date in a text. -/
def dateIn (text : List Char) : Option Time :=
  if isEpoch text then some { year := 1970, day := 1, seconds := 0, offset := 0 } else parseDay text

/-- What the design properties look at, for a text with the date `date` that is read as `r`. -/
def readOf (clock : Int) (text : List Char) (date r : Time) : Read where
  time := timeIn text
  localOffset := clock
  offset := r.offset
  seconds := r.seconds
  dayAdded := decide (dayNumber r.year r.day = dayNumber date.year date.day + 1)

theorem parseDay_midnight {text : List Char} {date : Time} (h : parseDay text = some date) :
    date.seconds = 0 ∧ date.offset = 0 := by
  simp only [parseDay] at h
  split at h
  all_goals first
    | (split at h
       · simp only [Option.some.injEq] at h; subst h; exact ⟨rfl, rfl⟩
       · simp at h)
    | simp at h

/-- A text that is accepted is its date, or its date with the time in it. -/
theorem parseDate_cases {clock : Int} {text : List Char} {r : Time} (h : parseDate clock text = some r) :
    ∃ date, dateIn text = some date ∧ date.seconds = 0 ∧ date.offset = 0 ∧
      ((timeIn text = none ∧ r = date) ∨ ∃ t, timeIn text = some t ∧ parseTime clock t date = some r) := by
  by_cases he : isEpoch text = true
  · simp only [parseDate, he, ↓reduceIte, Option.some.injEq] at h
    exact ⟨_, by simp only [dateIn, he, ↓reduceIte], rfl, rfl,
      .inl ⟨by simp only [timeIn, he, ↓reduceIte], h.symm⟩⟩
  · simp only [parseDate, he, Bool.false_eq_true, ↓reduceIte, Option.bind_eq_bind] at h
    cases hd : parseDay text with
    | none => simp [hd] at h
    | some date =>
      obtain ⟨h0, h1⟩ := parseDay_midnight hd
      refine ⟨date, by simp only [dateIn, he, Bool.false_eq_true, ↓reduceIte, hd], h0, h1, ?_⟩
      simp only [hd, Option.bind_some] at h
      simp only [timeIn, he, Bool.false_eq_true, ↓reduceIte]
      have sensible : ∀ {x : Option Time},
          (x.bind fun t => if isSensible t = true then some t else none) = some r → x = some r := by
        intro x hx
        obtain ⟨t, ht, hs⟩ := Option.bind_eq_some_iff.1 hx
        split at hs
        · rw [ht]; exact hs
        · simp at hs
      split at h
      · rename_i time heq; exact .inr ⟨time, by simp [heq], sensible h⟩
      · rename_i time heq; exact .inr ⟨time, by simp [heq], sensible h⟩
      · rename_i n1 n2
        refine .inl ⟨?_, ?_⟩
        · split
          · rename_i time heq; exact absurd heq (n1 time)
          · rename_i time heq; exact absurd heq (n2 time)
          · rfl
        split at h
        · simpa using h.symm
        · simp at h

/-- What a time in a text gives. -/
theorem parseTime_cases {clock : Int} {text : List Char} {date r : Time}
    (h : parseTime clock text date = some r) :
    ∃ s o, parseSeconds text = some s ∧
      (if 'Z' ∈ text then some 0
        else if ' ' ∈ text then parseOffset ((text.dropWhile (· ≠ ' ')).dropWhile isCSpace)
        else some (localOffset clock)) = some o ∧ r.offset = o ∧
      ((s = 86400 ∧ r = addDays { date with seconds := 0, offset := o } 1) ∨
        (s ≠ 86400 ∧ r = { date with seconds := s, offset := o })) := by
  simp only [parseTime, Option.bind_eq_bind] at h
  obtain ⟨s, hs, h⟩ := Option.bind_eq_some_iff.1 h
  have key : ∀ o, (if s = daySeconds then some (addDays { date with seconds := 0, offset := o } 1)
      else some { date with seconds := s, offset := o }) = some r → r.offset = o ∧
      ((s = 86400 ∧ r = addDays { date with seconds := 0, offset := o } 1) ∨
        (s ≠ 86400 ∧ r = { date with seconds := s, offset := o })) := by
    intro o h
    by_cases h86 : s = daySeconds
    · simp only [h86, ↓reduceIte, Option.some.injEq] at h
      subst h; exact ⟨rfl, .inl ⟨h86, rfl⟩⟩
    · simp only [h86, ↓reduceIte, Option.some.injEq] at h
      subst h; exact ⟨rfl, .inr ⟨h86, rfl⟩⟩
  split at h
  · rename_i hz; exact ⟨s, 0, hs, by simp only [hz, ↓reduceIte], key _ h⟩
  · rename_i hz
    split at h
    · rename_i hsp
      obtain ⟨o, ho, h⟩ := Option.bind_eq_some_iff.1 h
      exact ⟨s, o, hs, by simp only [hz, hsp, ↓reduceIte, ho], key o h⟩
    · rename_i hsp; exact ⟨s, _, hs, by simp only [hz, hsp, ↓reduceIte], key _ h⟩

theorem parseSeconds_bounds {text : List Char} {s : Int} (h : parseSeconds text = some s) :
    0 ≤ s ∧ s ≤ 86400 := by
  have key : ∀ (refused : Prop) [Decidable refused] (a b c : Nat),
      (if refused then none
        else if a ≥ 24 ∧ ¬ (a = 24 ∧ b = 0 ∧ c = 0) then none
        else if b ≥ 60 ∨ c ≥ 60 then none
        else some (a * hourSeconds + b * 60 + c)) = some s → 0 ≤ s ∧ s ≤ 86400 := by
    intro refused _ a b c h
    simp only [hourSeconds] at h
    split at h
    · cases h
    · split at h
      · cases h
      · split at h
        · cases h
        · simp only [Option.some.injEq] at h; omega
  exact key _ _ _ _ h

theorem design_dateOnly {clock : Int} {text : List Char} {date r : Time}
    (hd : dateIn text = some date) (h : parseDate clock text = some r) :
    designDateOnly (readOf clock text date r) := by
  intro hn
  obtain ⟨d, hd', h0, h1, h2⟩ := parseDate_cases h
  rw [hd] at hd'; cases hd'
  simp only [readOf] at hn ⊢
  rcases h2 with ⟨_, rfl⟩ | ⟨t, ht, _⟩
  · exact ⟨h0, h1, by simp only [decide_eq_false_iff_not]; omega⟩
  · rw [hn] at ht; cases ht

theorem dropWhile_space {p q : List Char} (hp : ' ' ∉ p) :
    (p ++ ' ' :: q).dropWhile (fun c => decide (c ≠ ' ')) = ' ' :: q := by
  rw [List.dropWhile_append_of_pos, List.dropWhile_cons_of_neg (by decide)]
  intro c hc
  simp only [decide_eq_true_eq]
  intro e; subst e; exact hp hc

theorem design_zone {clock : Int} {text : List Char} {date r : Time}
    (hd : dateIn text = some date) (h : parseDate clock text = some r) :
    designZone (readOf clock text date r) := by
  intro t ht
  obtain ⟨d, hd', _, _, h2⟩ := parseDate_cases h
  rw [hd] at hd'; cases hd'
  simp only [readOf] at ht ⊢
  rcases h2 with ⟨hn, _⟩ | ⟨t', ht', hp⟩
  · rw [hn] at ht; cases ht
  rw [ht] at ht'; cases ht'
  obtain ⟨s, o, _, ho, hr, _⟩ := parseTime_cases hp
  rw [hr]
  refine ⟨?_, ?_, ?_⟩
  · intro hz
    simp only [hz, ↓reduceIte, Option.some.injEq] at ho
    exact ho.symm
  · intro p z hv hz hsp e
    have hu : z ≠ .utc := by
      intro hu; subst hu; apply hz; rw [e]; simp [Zone.write]
    have hc : ∃ c rest, z.write.toList = c :: rest ∧ isCSpace c = false := by
      cases z with
      | utc => exact absurd rfl hu
      | ahead h m => exact ⟨_, _, zone_ahead h m, by decide⟩
      | behind h m => exact ⟨_, _, zone_behind h m, by decide⟩
    obtain ⟨c, rest, hc, hc'⟩ := hc
    have hs : ' ' ∈ t := by rw [e]; simp
    simp only [hz, hs, ↓reduceIte] at ho
    rw [e, dropWhile_space hsp, List.dropWhile_cons_of_pos (by decide), hc,
      List.dropWhile_cons_of_neg (by simp [hc']), ← hc, parseOffset_zone z hv hu] at ho
    simpa using ho.symm
  · intro p q hz hsp e hq
    have hs : ' ' ∈ t := by rw [e]; simp
    simp only [hz, hs, ↓reduceIte] at ho
    rw [e, dropWhile_space hsp, List.dropWhile_cons_of_pos (by decide)] at ho
    cases q with
    | nil => simpa [parseOffset] using ho.symm
    | cons c q =>
      obtain ⟨a, b, c', d, e1, e2⟩ := hq c (by simp)
      have hsp' : isCSpace c = false := by
        simp only [Char.isWhitespace, Bool.or_eq_true, decide_eq_true_eq, not_or] at d
        simp only [isCSpace, Bool.or_eq_false_iff, decide_eq_false_iff_not]
        simp_all
      rw [List.dropWhile_cons_of_neg (by simp [hsp'])] at ho
      unfold parseOffset at ho
      split at ho <;> simp_all

theorem localOffset_cases (h m : Nat) (hm : m < 60) :
    localOffset (3600 * h + 60 * m) = 3600 * h + 60 * m ∧
      (0 < h → localOffset (-(3600 * h + 60 * m)) = -(3600 * h) + 60 * m) ∧
      localOffset (-(60 * m)) = -(60 * m) := by
  have pos : ∀ x : Int, 0 ≤ x → x.tdiv 3600 = x / 3600 := fun x hx => Int.tdiv_eq_ediv_of_nonneg hx
  have pos' : ∀ x : Int, 0 ≤ x → x.tdiv 60 = x / 60 := fun x hx => Int.tdiv_eq_ediv_of_nonneg hx
  have a : (3600 * h + 60 * m : Int).tdiv 3600 = h := by rw [pos _ (by omega)]; omega
  have b : (60 * m : Int).tdiv 60 = m := by rw [pos' _ (by omega)]; omega
  have c : (60 * m : Int).tdiv 3600 = 0 := by rw [pos _ (by omega)]; omega
  refine ⟨?_, ?_, ?_⟩
  · simp only [localOffset, hourSeconds, a]
    rw [show (3600 * h + 60 * m - 3600 * h : Int) = 60 * m by omega, b]
    split <;> omega
  · intro hh
    simp only [localOffset, hourSeconds, Int.neg_tdiv, a]
    rw [show (-(3600 * h + 60 * m) - 3600 * -h : Int) = -(60 * m) by omega, Int.neg_tdiv, b]
    split <;> omega
  · simp only [localOffset, hourSeconds, Int.neg_tdiv, c]
    rw [show (-(60 * m) - 3600 * -0 : Int) = -(60 * m) by omega, Int.neg_tdiv, b]
    split <;> omega

theorem design_localOffset {clock : Int} {text : List Char} {date r : Time}
    (hd : dateIn text = some date) (h : parseDate clock text = some r) :
    designLocalOffset (readOf clock text date r) := by
  intro t ht hz hs h' m hm
  obtain ⟨d, hd', _, _, h2⟩ := parseDate_cases h
  rw [hd] at hd'; cases hd'
  simp only [readOf] at ht ⊢
  rcases h2 with ⟨hn, _⟩ | ⟨t', ht', hp⟩
  · rw [hn] at ht; cases ht
  rw [ht] at ht'; cases ht'
  obtain ⟨s, o, _, ho, hr, _⟩ := parseTime_cases hp
  simp only [hz, hs, ↓reduceIte, Option.some.injEq] at ho
  obtain ⟨a, b, c⟩ := localOffset_cases h' m hm
  rw [hr, ← ho]
  exact ⟨fun e => by rw [e, a], fun e h0 => by rw [e, b h0], fun e => by rw [e, c]⟩

/-- For a date from year 1 on, before the last two years that a C `int` holds, on a day that its year
has. -/
theorem design_writtenTime {clock : Int} {text : List Char} {date r : Time}
    (hd : dateIn text = some date) (h : parseDate clock text = some r) (h1 : 1 ≤ date.year)
    (hl : date.year + 1 < lastYear) (hday : date.day ≤ yearDays date.year) :
    designWrittenTime (readOf clock text date r) := by
  obtain ⟨d, hd', h0, _, h2⟩ := parseDate_cases h
  rw [hd] at hd'; cases hd'
  simp only [designWrittenTime, readOf]
  rcases h2 with ⟨hn, rfl⟩ | ⟨t, ht, hp⟩
  · refine ⟨by omega, by omega, ?_, ?_⟩
    · intro rest e; rw [hn] at e; cases e
    · intro _ _ _ rest _ _ _ _ e; rw [hn] at e; cases e
  obtain ⟨s, o, hsec, _, _, hr⟩ := parseTime_cases hp
  have hb := parseSeconds_bounds hsec
  refine ⟨?_, ?_, ?_, ?_⟩
  · rcases hr with ⟨_, rfl⟩ | ⟨_, rfl⟩
    · simp [addDays]
    · exact hb.1
  · rcases hr with ⟨_, rfl⟩ | ⟨_, rfl⟩
    · simp [addDays]
    · simp only; omega
  · intro rest e
    rw [ht] at e; cases e
    have h24 : s = 86400 := by
      have hf : ∃ n, scanFields [⟨[], anyWidth⟩, ⟨[':'], anyWidth⟩, ⟨[':'], anyWidth⟩]
          ("24:00:00".toList ++ rest) = [24, 0, n] := by
        have hlast : ∃ n q, scanUnsigned anyWidth ('0' :: '0' :: rest) = some (n, q) := by
          have e : ('0' :: '0' :: rest).take anyWidth = '0' :: '0' :: rest.take 999998 := rfl
          have : ∃ x, scanUnsigned anyWidth ('0' :: '0' :: rest) = some x := by
            simp [scanUnsigned, splitSign, isCSpace, e]
          exact ⟨this.choose.1, this.choose.2, this.choose_spec⟩
        obtain ⟨n, q, hq⟩ := hlast
        refine ⟨n, ?_⟩
        have i24 : IsNum ['2', '4'] 24 := ⟨by simp, by simp, by decide, by decide⟩
        have i0 : IsNum ['0', '0'] 0 := ⟨by simp, by simp, by decide, by decide⟩
        have s1 := scan_num i24 (rest := ':' :: '0' :: '0' :: ':' :: '0' :: '0' :: rest)
          (noDigit_cons (by decide)) (w := anyWidth) (by decide)
        have s2 := scan_num i0 (rest := ':' :: '0' :: '0' :: rest)
          (noDigit_cons (by decide)) (w := anyWidth) (by decide)
        simp only [List.cons_append, List.nil_append] at s1 s2
        simp [scanFields, s1, s2, hq]
      obtain ⟨n, hn⟩ := hf
      simp only [parseSeconds, hn, hourSeconds] at hsec
      by_cases hn0 : n = 0
      · subst hn0; simpa using hsec.symm
      · simp [hn0] at hsec
    rcases hr with ⟨_, rfl⟩ | ⟨hne, _⟩
    · refine ⟨rfl, ?_⟩
      simp only [addDays, show (1 : Int) > 0 by decide, ↓reduceIte, decide_eq_true_eq]
      have e1 : dayNumber date.year (date.day + 1) = dayNumber date.year date.day + 1 := by
        simp only [dayNumber]; omega
      have e2 := dayNumber_next date.year (date.day + 1) h1
      by_cases hlast : date.day + 1 ≤ yearDays date.year
      · rw [normalizeUp]
        simp only [show ¬ date.day + 1 > yearDays date.year by omega, ↓reduceIte]
        omega
      · rw [normalizeUp]
        have hb := yearDays_bounds (date.year + 1)
        simp only [show date.day + 1 > yearDays date.year by omega,
          show ¬ date.year + 1 > lastYear by omega, ↓reduceIte]
        rw [normalizeUp]
        simp only [show ¬ date.day + 1 - yearDays date.year > yearDays (date.year + 1) by omega, ↓reduceIte]
        omega
    · exact absurd h24 hne
  · intro h' m s' rest hh hm hs' hrest e
    rw [ht] at e; cases e
    have hn : NoDigit rest := fun c hc => by simpa using hrest c hc
    have := parseSeconds_three (isNum_two h' (by omega)) (isNum_two m (by omega))
      (isNum_two s' (by omega)) hn hh hm hs'
    have e : (twoDigits h' ++ ":" ++ twoDigits m ++ ":" ++ twoDigits s').toList ++ rest =
        (twoDigits h').toList ++ ':' :: ((twoDigits m).toList ++
          ':' :: ((twoDigits s').toList ++ rest)) := by
      simp only [String.toList_append, List.append_assoc]; rfl
    rw [e, this] at hsec
    simp only [Option.some.injEq] at hsec
    rcases hr with ⟨h86, _⟩ | ⟨_, rfl⟩
    · omega
    · exact ⟨hsec.symm, by simp only [decide_eq_false_iff_not]; omega⟩

end PcmkVerif.Proofs.Date
