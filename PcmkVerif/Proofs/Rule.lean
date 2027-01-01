-- SPDX-License-Identifier: GPL-2.0-or-later
import PcmkVerif.Spec.Rule
import PcmkVerif.Model.Rule
import PcmkVerif.Model.Rule.Expect
import PcmkVerif.Proofs.Score
import PcmkVerif.Proofs.DateRead

/-!
# Rules: comparing with a start and an end

How the model's evaluation of `gt`, `lt` and `in_range`, and the re-check that it asks for, relate to the
specification (`PcmkVerif.Spec.Rule`) and to our expectation (`PcmkVerif.Model.Rule.Expect`). They agree
unless a time comes to 24:00:00 in UTC or is not in the years 2 to 9999 (`passes_iff` says which times);
where one comes to 24:00:00, examples show that they do not.
-/

namespace PcmkVerif.Proofs.Rule

open PcmkVerif.Model PcmkVerif.Model.Date PcmkVerif.Model.Rule
open PcmkVerif.Model.Date.Design (clock InScope Added designAddDays designAddSeconds)
open PcmkVerif.Proofs.Date
open PcmkVerif.Spec.Rule (TimeExpression IsInteger IsTimeEvaluator IsRecheckScheduler ImpliesMidnight
  lastInstant)

/-! ## The model, as the specification speaks of it -/

/-- An amount as the configuration has it. -/
def amountText (n : Int) : Attr := some (toString n).toList

/-- A duration as the configuration has it. -/
def durationElement (d : Spec.Rule.Duration) : DurationElement where
  weeks := amountText d.weeks
  days := amountText d.days
  hours := amountText d.hours
  minutes := amountText d.minutes
  seconds := amountText d.seconds

/-- The evaluation of an expression whose times were read, with no other condition before it. -/
def evaluate (e : TimeExpression Time) (now : Time) : Outcome × Option Time :=
  match e with
  | .gt start => evaluateGt (some start) now none
  | .lt stop => evaluateLt (some stop) now none
  | .inRange start stop d => evaluateInRange start stop (d.map durationElement) now none

/-- Whether an expression passes. -/
def passes (e : TimeExpression Time) (now : Time) : Bool := (evaluate e now).1.passes

/-- The re-check that is asked for after the evaluation of an expression. -/
def scheduled (e : TimeExpression Time) (now : Time) : Option Int :=
  let by_ := recheckAfter now (evaluate e now).2 0
  if by_ = 0 then none else some by_

/-! ## Durations -/

theorem readAmount_text (n : Int) (h : IsInteger n) : readAmount (amountText n) = n := by
  obtain ⟨h1, h2⟩ := h
  have hs : scanLL (toString n).toList = .ok n := by
    cases n with
    | ofNat m =>
      have e : (toString (Int.ofNat m)).toList = Nat.toDigits 10 m := by
        show (Nat.repr m).toList = _
        simp [Nat.repr]
      rw [e, scanLL_digits m (by simp only [Int.ofNat_eq_natCast] at h2; omega)]; rfl
    | negSucc m =>
      have e : (toString (Int.negSucc m)).toList = '-' :: Nat.toDigits 10 (m + 1) := by
        show ("-" ++ Nat.repr (m + 1)).toList = _
        simp [Nat.repr, String.toList_append]
      rw [e, scanLL_minus_digits (m + 1) (by omega)]
      congr 1
  simp only [readAmount, amountText, hs]
  simp [h1, h2]

/-- The times on the way from a start to the end of a duration, the end being the last. -/
def steps (d : Spec.Rule.Duration) (start : Time) : List Time :=
  let t₁ := addAmount addWeeks start d.weeks
  let t₂ := addAmount addDays t₁ d.days
  let t₃ := addAmount addHours t₂ d.hours
  let t₄ := addAmount addMinutes t₃ d.minutes
  [t₁, t₂, t₃, t₄, addAmount addSeconds t₄ d.seconds]

/-- The end of a duration. -/
def durationEnd (d : Spec.Rule.Duration) (start : Time) : Time := unpackDuration (durationElement d) start

theorem durationEnd_eq (d : Spec.Rule.Duration) (hd : d.Valid) (start : Time) :
    (steps d start).getLast? = some (durationEnd d start) := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := hd
  simp only [durationEnd, unpackDuration, durationElement, readAmount_text _ h1, readAmount_text _ h2,
    readAmount_text _ h3, readAmount_text _ h4, readAmount_text _ h5]
  simp [steps, readAmount, addAmount]

theorem inScope_of (t : Time) (h : Ordinary t) : InScope t := by
  obtain ⟨h1, h2, h3, h4, h5, h6, _, _⟩ := h
  have e : ((t.year.toNat : Nat) : Int) = t.year := by omega
  refine ⟨h1, h2, h3, ?_, h5, by omega⟩
  rw [← yearDays_eq, e]; exact h4

theorem addAmount_instant (add : Time → Int → Time) (k : Int)
    (hadd : ∀ t n, InScope t → InScope (add t n) →
      clock (add t n) = clock t + k * n ∧ (add t n).offset = t.offset)
    (t : Time) (n : Int) (ht : Ordinary t) (h : Ordinary (addAmount add t n)) :
    instantOf (addAmount add t n) = instantOf t + k * n := by
  by_cases h0 : n = 0
  · simp [addAmount, h0]
  · simp only [addAmount, h0, ↓reduceIte] at h ⊢
    have := hadd t n (inScope_of _ ht) (inScope_of _ h)
    simp only [instantOf, this.1, this.2]; omega

/-- **The end of a duration is its length after the start**, if all times on the way are ordinary. -/
theorem durationEnd_instant (d : Spec.Rule.Duration) (hd : d.Valid) (start : Time) (hs : Ordinary start)
    (h : ∀ t ∈ steps d start, Ordinary t) :
    Ordinary (durationEnd d start) ∧ instantOf (durationEnd d start) = instantOf start + d.length := by
  have hsec : ∀ t n, InScope t → InScope (addSeconds t n) →
      clock (addSeconds t n) = clock t + 1 * n ∧ (addSeconds t n).offset = t.offset := by
    intro t n h1 h2
    have := design_addSeconds t n h1 h2
    exact ⟨by rw [this.1]; simp, this.2⟩
  have hday : ∀ t n, InScope t → InScope (addDays t n) →
      clock (addDays t n) = clock t + 86400 * n ∧ (addDays t n).offset = t.offset := by
    intro t n h1 h2
    have := design_addDays t n h1 h2
    exact ⟨this.1, this.2.2⟩
  have e := durationEnd_eq d hd start
  simp only [steps, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at h
  obtain ⟨o1, o2, o3, o4, o5⟩ := h
  have e' : durationEnd d start = addAmount addSeconds (addAmount addMinutes (addAmount addHours
      (addAmount addDays (addAmount addWeeks start d.weeks) d.days) d.hours) d.minutes) d.seconds := by
    simpa [steps] using e.symm
  rw [e']
  refine ⟨o5, ?_⟩
  rw [addAmount_instant addSeconds 1 hsec _ _ o4 o5,
    addAmount_instant addMinutes 60 (fun t n h1 h2 => by
      have := hsec t (n * 60) h1 h2; exact ⟨by rw [addMinutes, this.1]; omega, this.2⟩) _ _ o3 o4,
    addAmount_instant addHours 3600 (fun t n h1 h2 => by
      have := hsec t (n * hourSeconds) h1 h2
      exact ⟨by rw [addHours, this.1]; simp only [hourSeconds]; omega, this.2⟩) _ _ o2 o3,
    addAmount_instant addDays 86400 hday _ _ o1 o2,
    addAmount_instant addWeeks 604800 (fun t n h1 h2 => by
      have := hday t (n * 7) h1 h2; exact ⟨by rw [addWeeks, this.1]; omega, this.2⟩) _ _ hs o1]
  simp only [Spec.Rule.Duration.length]; omega

/-! ## Passing -/

/-- A date/time that does not come to 24:00:00 in UTC. -/
def Clear (t : Time) : Prop := Ordinary t ∧ (toUtc t).seconds < 86400

/-- The start and the end of an expression do not come to 24:00:00 in UTC, the end of a duration
included, and the times on the way to that end stay within the years 2 to 9999, too. (An addition does not
go below year 1, so one that would do so on the way ends elsewhere than the length says.) -/
def ClearTimes : TimeExpression Time → Prop
  | .gt start => Clear start
  | .lt stop => Clear stop
  | .inRange start stop d =>
    (∀ s ∈ start, Clear s) ∧ (∀ e ∈ stop, Clear e) ∧
    ∀ s ∈ start, ∀ x ∈ d, stop = none →
      (∀ t ∈ steps x s, Ordinary t) ∧ (toUtc (durationEnd x s)).seconds < 86400

theorem compare_epoch (a b : Time) (ha : Clear a) (hb : Clear b) :
    (compareTimes a b < 0 ↔ sinceEpoch a < sinceEpoch b) ∧
      (compareTimes a b > 0 ↔ sinceEpoch b < sinceEpoch a) := by
  have h := compare_instants a b ha.1 hb.1 ha.2 hb.2
  rw [sinceEpoch_eq a ha.1, sinceEpoch_eq b hb.1]
  omega

/-- The end that counts for an `in_range`. -/
def lastTime (start stop : Option Time) (d : Option Spec.Rule.Duration) : Option Time :=
  match stop, start, d with
  | some e, _, _ => some e
  | none, some s, some x => some (durationEnd x s)
  | _, _, _ => none

theorem lastTime_spec (start stop : Option Time) (d : Option Spec.Rule.Duration)
    (hd : ∀ x ∈ d, x.Valid) (h : ClearTimes (.inRange start stop d)) :
    lastInstant sinceEpoch start stop d = (lastTime start stop d).map sinceEpoch ∧
      ∀ e ∈ lastTime start stop d, Clear e := by
  obtain ⟨h1, h2, h3⟩ := h
  rcases stop with _ | e
  · rcases start with _ | s
    · simp [lastInstant, lastTime]
    · rcases d with _ | x
      · simp [lastInstant, lastTime]
      · obtain ⟨ho, hu⟩ := h3 s rfl x rfl rfl
        have := durationEnd_instant x (hd x rfl) s (h1 s rfl).1 ho
        simp only [lastInstant, lastTime, Option.map_some, Option.mem_some_iff, forall_eq']
        refine ⟨?_, this.1, hu⟩
        rw [sinceEpoch_eq _ this.1, sinceEpoch_eq _ (h1 s rfl).1, this.2]
        congr 1; omega
  · simp only [lastInstant, lastTime, Option.map_some, Option.mem_some_iff, forall_eq', true_and]
    exact h2 e rfl

/-- The evaluation of `in_range` by cases. -/
theorem evaluateInRange_eq (start stop : Option Time) (d : Option Spec.Rule.Duration) (now : Time)
    (h : start ≠ none ∨ stop ≠ none) :
    evaluateInRange start stop (d.map durationElement) now none =
      let upToEnd : Outcome × Option Time := match lastTime start stop d with
        | none => (.within, none)
        | some e => if compareTimes now e > 0 then (.after, none) else (.within, some (addSeconds e 1))
      match start with
      | none => upToEnd
      | some s => if compareTimes now s < 0 then (.before, some s) else upToEnd := by
  rcases start with _ | s <;> rcases stop with _ | e <;> rcases d with _ | x <;>
    first
    | (exfalso; simp at h; done)
    | simp_all [evaluateInRange, lastTime, setIfEarlier, durationEnd]

/-- **`gt`, `lt` and `in_range` pass when the specification says so**, as long as neither the current time
nor the start or the end comes to 24:00:00 in UTC, and all times, those on the way to the end of a duration
included, are in the years 2 to 9999. -/
theorem passes_iff (e : TimeExpression Time) (now : Time) (hv : e.Valid Ordinary sinceEpoch)
    (hn : Clear now) (hc : ClearTimes e) :
    passes e now = true ↔ e.SatisfiedAt sinceEpoch (sinceEpoch now) := by
  cases e with
  | gt s =>
    have := compare_epoch now s hn hc
    simp only [passes, evaluate, evaluateGt, TimeExpression.SatisfiedAt, ← this.2]
    split <;> simp_all [Outcome.passes]
  | lt s =>
    have := compare_epoch now s hn hc
    simp only [passes, evaluate, evaluateLt, TimeExpression.SatisfiedAt, ← this.1]
    split <;> simp_all [Outcome.passes]
  | inRange start stop d =>
    obtain ⟨hne, _, _, hd, _⟩ := hv
    obtain ⟨hl, hlc⟩ := lastTime_spec start stop d hd hc
    simp only [passes, evaluate, evaluateInRange_eq start stop d now hne, TimeExpression.SatisfiedAt, hl]
    have hend : ∀ l, lastTime start stop d = some l →
        (compareTimes now l > 0 ↔ sinceEpoch l < sinceEpoch now) :=
      fun l h => (compare_epoch now l hn (hlc l h)).2
    have hstart : ∀ s, start = some s → (compareTimes now s < 0 ↔ sinceEpoch now < sinceEpoch s) :=
      fun s h => (compare_epoch now s hn (hc.1 s h)).1
    generalize lastTime start stop d = l at *
    rcases start with _ | s <;> rcases l with _ | l <;>
      simp only [Option.map_none, Option.map_some, Option.mem_def, Option.some.injEq, forall_eq', reduceCtorEq,
        false_implies, implies_true, true_and, and_true] at * <;>
      (repeat' split) <;> simp_all [Outcome.passes] <;> omega

/-! ## The next change -/

/-- The end of the second `t`, as the code adds one, is a second later. -/
theorem sinceEpoch_next (t : Time) (ht : Ordinary t) (h : Ordinary (addSeconds t 1)) :
    sinceEpoch (addSeconds t 1) = sinceEpoch t + 1 := by
  have := design_addSeconds t 1 (inScope_of _ ht) (inScope_of _ h)
  simp only at this
  rw [sinceEpoch_eq _ h, sinceEpoch_eq _ ht]
  simp only [instantOf, this.1, this.2]; omega

theorem recheckAfter_later (now t : Time) (h0 : 0 ≤ sinceEpoch now) (h : sinceEpoch now < sinceEpoch t) :
    recheckAfter now (some t) 0 = sinceEpoch t ∧ sinceEpoch t ≠ 0 :=
  ⟨by simp [recheckAfter, updateRecheck, h], by omega⟩

/-- **The re-check that is asked for is when the expression next changes**, under the conditions of
`passes_iff`, from 1970 on, and if the time offered is in the years 2 to 9999, too. -/
theorem scheduled_next (e : TimeExpression Time) (now : Time) (T : Int) (hv : e.Valid Ordinary sinceEpoch)
    (hn : Clear now) (hc : ClearTimes e) (h0 : 0 ≤ sinceEpoch now)
    (hl : ∀ t ∈ (evaluate e now).2, Ordinary t) (hT : e.NextChange sinceEpoch (sinceEpoch now) T) :
    scheduled e now = some T := by
  obtain ⟨hlt, hchange, hfirst⟩ := hT
  have main : ∀ t, (evaluate e now).2 = some t → sinceEpoch t = T → scheduled e now = some T := by
    intro t ht he
    obtain ⟨a, b⟩ := recheckAfter_later now t h0 (by omega)
    rw [he] at a b
    simp [scheduled, ht, a, b]
  cases e with
  | gt s =>
    have hs := compare_epoch now s hn hc
    simp only [TimeExpression.SatisfiedAt] at hchange hfirst
    have hnot : ¬ compareTimes now s > 0 := by rw [hs.2]; omega
    have he : (evaluate (.gt s) now).2 = some (addSeconds s 1) := by
      simp [evaluate, evaluateGt, hnot, setIfEarlier]
    have h1 := sinceEpoch_next s hc.1 (hl _ he)
    have := hfirst (sinceEpoch s + 1)
    exact main _ he (by omega)
  | lt s =>
    have hs := compare_epoch now s hn hc
    simp only [TimeExpression.SatisfiedAt] at hchange hfirst
    have hyes : compareTimes now s < 0 := by rw [hs.1]; omega
    have he : (evaluate (.lt s) now).2 = some s := by simp [evaluate, evaluateLt, hyes, setIfEarlier]
    have := hfirst (sinceEpoch s)
    exact main _ he (by omega)
  | inRange start stop d =>
    obtain ⟨hne, _, _, hd, _⟩ := hv
    obtain ⟨hlast, hlc⟩ := lastTime_spec start stop d hd hc
    simp only [TimeExpression.SatisfiedAt, hlast] at hchange hfirst
    have heq := evaluateInRange_eq start stop d now hne
    have hstart : ∀ s, start = some s → (compareTimes now s < 0 ↔ sinceEpoch now < sinceEpoch s) :=
      fun s h => (compare_epoch now s hn (hc.1 s h)).1
    have hend : ∀ l, lastTime start stop d = some l →
        (compareTimes now l > 0 ↔ sinceEpoch l < sinceEpoch now) :=
      fun l h => (compare_epoch now l hn (hlc l h)).2
    simp only [evaluate] at hl main
    rw [heq] at hl main
    generalize lastTime start stop d = l at *
    rcases start with _ | s <;> rcases l with _ | l <;>
      simp only [Option.map_none, Option.map_some, Option.mem_def, Option.some.injEq, forall_eq', reduceCtorEq,
        false_implies, implies_true, true_and, and_true] at *
    · exact absurd trivial (by simp at hchange)
    · have hnot : ¬ compareTimes now l > 0 := by rw [hend]; omega
      simp only [hnot, ↓reduceIte, Option.some.injEq, forall_eq'] at hl main
      have h1 := sinceEpoch_next l hlc.1 hl
      have := hfirst (sinceEpoch l + 1)
      exact main (by omega)
    · have hyes : compareTimes now s < 0 := by rw [hstart]; omega
      simp only [hyes, ↓reduceIte, Option.some.injEq, forall_eq'] at main
      have := hfirst (sinceEpoch s)
      exact main (by omega)
    · by_cases hb : compareTimes now s < 0
      · simp only [hb, ↓reduceIte, Option.some.injEq, forall_eq'] at main
        have := hfirst (sinceEpoch s)
        rw [hstart] at hb
        exact main (by omega)
      · have hb' := hb
        rw [hstart] at hb'
        have hnot : ¬ compareTimes now l > 0 := by rw [hend]; omega
        simp only [hb, hnot, ↓reduceIte, Option.some.injEq, forall_eq'] at hl main
        have h1 := sinceEpoch_next l hlc.1 hl
        have := hfirst (sinceEpoch l + 1)
        exact main (by omega)

/-! ## The conditions can be met -/

/-- 1 March 2024 in UTC, at a second of the day. -/
def marchFirst (seconds : Int) : Time := { year := 2024, day := 61, seconds := seconds, offset := 0 }

theorem marchFirst_clear (s : Int) (h0 : 0 ≤ s) (h1 : s < 86400) : Clear (marchFirst s) := by
  have hy : yearDays 2024 = 366 := by decide
  refine ⟨?_, by simpa [toUtc, marchFirst] using h1⟩
  simp only [Ordinary, marchFirst, hy]; omega

/-- From 09:00:00 to 17:00:00. -/
example : ClearTimes (.inRange (some (marchFirst 32400)) (some (marchFirst 61200)) none) :=
  ⟨by simpa using marchFirst_clear 32400 (by decide) (by decide),
    by simpa using marchFirst_clear 61200 (by decide) (by decide), by simp⟩

/-- From 09:00:00, for eight hours. -/
example : ClearTimes (.inRange (some (marchFirst 32400)) none (some { hours := 8 })) := by
  have hy : yearDays 2024 = 366 := by decide
  have h9 := marchFirst_clear 32400 (by decide) (by decide)
  have h17 := marchFirst_clear 61200 (by decide) (by decide)
  have hs : steps { hours := 8 } (marchFirst 32400) =
      [marchFirst 32400, marchFirst 32400, marchFirst 61200, marchFirst 61200, marchFirst 61200] := by
    decide +kernel
  have he : durationEnd { hours := 8 } (marchFirst 32400) = marchFirst 61200 := by
    have := durationEnd_eq { hours := 8 } (by simp [Spec.Rule.Duration.Valid, IsInteger]) (marchFirst 32400)
    rw [hs] at this; simpa using this.symm
  refine ⟨by simpa using h9, by simp, ?_⟩
  intro s hs' x hx _
  simp only [Option.mem_def, Option.some.injEq] at hs' hx
  subst hs' hx
  rw [hs, he]
  exact ⟨by simpa using ⟨h9.1, h17.1⟩, h17.2⟩

/-! ## Midnight UTC -/

/-- Midnight UTC at the start of 2 March 2024. -/
def windowStart : Time := { year := 2024, day := 62, seconds := 0, offset := 0 }

/-- The same instant on a clock five hours behind UTC. -/
def windowNow : Time := { year := 2024, day := 61, seconds := 68400, offset := -18000 }

/-- **At the very start of a window that begins at midnight UTC, a node west of UTC finds that it has not
begun, and asks for no re-check.** -/
theorem window_missed :
    Ordinary windowStart ∧ Ordinary windowNow ∧ sinceEpoch windowNow = sinceEpoch windowStart ∧
      passes (.inRange (some windowStart) none none) windowNow = false ∧
      scheduled (.inRange (some windowStart) none none) windowNow = none := by
  have hy : yearDays 2024 = 366 := by decide
  have h1 : Ordinary windowStart := by simp only [Ordinary, windowStart, hy]; omega
  have h2 : Ordinary windowNow := by simp only [Ordinary, windowNow, hy]; omega
  have he : sinceEpoch windowNow = sinceEpoch windowStart := by
    rw [sinceEpoch_eq _ h1, sinceEpoch_eq _ h2]
    simp only [instantOf, clock, windowStart, windowNow]; omega
  have hc : compareTimes windowNow windowStart < 0 := by
    have : compareTimes windowNow windowStart = -1 := by
      simp [windowNow, windowStart, compareTimes, toUtc, addSeconds, addDays, daySeconds, sign, Int.tmod, Int.tdiv]
    omega
  refine ⟨h1, h2, he, ?_, ?_⟩
  · simp [passes, evaluate, evaluateInRange, hc, Outcome.passes]
  · simp [scheduled, evaluate, evaluateInRange, hc, setIfEarlier, recheckAfter, updateRecheck, he]

/-- The window of `window_missed` is one that the documentation speaks of. -/
theorem window_valid : TimeExpression.Valid Ordinary sinceEpoch (.inRange (some windowStart) none none) := by
  refine ⟨.inl (by simp), ?_, by simp, by simp, by simp [lastInstant]⟩
  intro s hs
  simp only [Option.mem_def, Option.some.injEq] at hs
  exact hs ▸ window_missed.1

/-- **So the model, like Pacemaker, does not evaluate `in_range` as documented.** -/
theorem not_isTimeEvaluator : ¬ IsTimeEvaluator Ordinary sinceEpoch passes := by
  intro h
  obtain ⟨_, h2, he, hp, _⟩ := window_missed
  have := (h _ _ window_valid h2).2 (by simp [TimeExpression.SatisfiedAt, lastInstant, he])
  rw [hp] at this
  exact absurd this (by decide)

/-- **The expectation that a window is not missed is violated, too.** -/
theorem expect_notMissed_violated : ¬ Expect.expectNotMissed Ordinary sinceEpoch passes scheduled := by
  intro h
  obtain ⟨_, h2, he, hp, hs⟩ := window_missed
  obtain ⟨T, hT, _⟩ := h _ _ window_valid h2 (by
    rw [hp]; simp [TimeExpression.SatisfiedAt, lastInstant, he])
  rw [hs] at hT
  exact absurd hT (by simp)

/-- **Nor is the re-check always asked for when the expression changes**: here for the end of the window,
midnight UTC of 2 March to the same instant, which the node takes for one that has not begun. -/
theorem not_isRecheckScheduler : ¬ IsRecheckScheduler Ordinary sinceEpoch scheduled := by
  intro h
  obtain ⟨h1, h2, he, _, _⟩ := window_missed
  have hc : compareTimes windowNow windowStart < 0 := by
    have : compareTimes windowNow windowStart = -1 := by
      simp [windowNow, windowStart, compareTimes, toUtc, addSeconds, addDays, daySeconds, sign, Int.tmod, Int.tdiv]
    omega
  have hs : scheduled (.inRange (some windowStart) (some windowStart) none) windowNow = none := by
    simp [scheduled, evaluate, evaluateInRange, hc, setIfEarlier, recheckAfter, updateRecheck, he]
  have := h (.inRange (some windowStart) (some windowStart) none) windowNow (sinceEpoch windowStart + 1)
    ⟨.inl (by simp), by simpa using h1, by simpa using h1, by simp,
      by simpa [lastInstant] using ⟨windowStart, h1, rfl⟩⟩ h2
    ⟨by omega, by simp only [TimeExpression.SatisfiedAt, lastInstant, Option.mem_def, Option.some.injEq,
        forall_eq']; omega, by intro t; omega⟩
  rw [hs] at this
  exact absurd this (by simp)

/-! ## A date without a time -/

/-- **A date without a time is not the date at 00:00:00**: on a node five hours behind UTC, `2024-03-02` is
midnight UTC, and `2024-03-02T00:00:00` five hours later. -/
theorem not_impliesMidnight : ¬ ImpliesMidnight readInstant := by
  intro h
  obtain ⟨i, h1, h2⟩ := h (-18000)
    { year := 2024, month := 3, day := 2, hour := 0, minute := 0, second := 0 }
    (by simp [Spec.Date.DateTime.Valid, Spec.Date.daysInMonth]) (by decide) (by decide)
  have e1 : readInstant (-18000) (Spec.Rule.writeDate
      { year := 2024, month := 3, day := 2, hour := 0, minute := 0, second := 0 }) = some 1709337600 := by
    decide +kernel
  have e2 : readInstant (-18000) (Spec.Rule.writeDate
      { year := 2024, month := 3, day := 2, hour := 0, minute := 0, second := 0 } ++ "T00:00:00") =
      some 1709355600 := by
    decide +kernel
  rw [e1] at h1
  rw [e2] at h2
  simp only [Option.some.injEq] at h1 h2
  omega

end PcmkVerif.Proofs.Rule
