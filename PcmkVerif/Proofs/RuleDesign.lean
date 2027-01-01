-- SPDX-License-Identifier: GPL-2.0-or-later
import PcmkVerif.Model.Rule
import PcmkVerif.Model.Rule.Design
import PcmkVerif.Proofs.RuleSpec

/-!
# Rules: the model has the design properties

The model of conditions on the date and time has the properties that were read from the C code
(`PcmkVerif.Model.Rule.Design`).
-/

namespace PcmkVerif.Proofs.Rule

open PcmkVerif.Model PcmkVerif.Model.Date PcmkVerif.Model.Rule PcmkVerif.Model.Rule.Design
open PcmkVerif.Proofs.Date

/-! ## The operation -/

/-- The operation that an attribute chooses. -/
def chosen : Attr → Option Operation
  | none => some .inRange
  | some t =>
    if strEqCasei t "in_range".toList then some .inRange
    else if strEqCasei t "date_spec".toList then some .dateSpec
    else if strEqCasei t "gt".toList then some .gt
    else if strEqCasei t "lt".toList then some .lt
    else none

/-- The expression is evaluated by the operation chosen. -/
theorem evaluate_chosen (clock : Int) (e : DateExpression) (now : Time) (next : Option Time) :
    evaluateDateExpression clock e now next =
      match chosen e.operation with
      | some .inRange => evaluateInRange (readTime clock e.start) (readTime clock e.stop) e.duration now next
      | some .dateSpec => match e.dateSpec with
        | none => (.undetermined, next)
        | some s => (evaluateDateSpec s now, next)
      | some .gt => evaluateGt (readTime clock e.start) now next
      | some .lt => evaluateLt (readTime clock e.stop) now next
      | none => (.undetermined, next) := by
  simp only [evaluateDateExpression, chosen]
  rcases e.operation with _ | t
  · simp
  · simp only [Option.any_some, reduceCtorEq, false_or]
    (repeat' split) <;> simp_all

theorem chosen_iff (t : List Char) (o : Operation) :
    chosen (some t) = some o ↔ t.map Char.toLower = o.name.toList := by
  have h1 : "in_range".toList.map Char.toLower = "in_range".toList := by decide
  have h2 : "date_spec".toList.map Char.toLower = "date_spec".toList := by decide
  have h3 : "gt".toList.map Char.toLower = "gt".toList := by decide
  have h4 : "lt".toList.map Char.toLower = "lt".toList := by decide
  simp only [chosen, strEqCasei, h1, h2, h3, h4, beq_iff_eq]
  generalize t.map Char.toLower = u
  by_cases a : u = "in_range".toList
  · subst a; cases o <;> simp [Operation.name]
  by_cases b : u = "date_spec".toList
  · subst b; cases o <;> simp [Operation.name]
  by_cases c : u = "gt".toList
  · subst c; cases o <;> simp [Operation.name]
  by_cases d : u = "lt".toList
  · subst d; cases o <;> simp [Operation.name]
  simp only [a, b, c, d, ↓reduceIte, reduceCtorEq, false_iff]
  cases o <;> assumption

theorem design_operation (clock : Int) (e : DateExpression) (now : Time) (next : Option Time) :
    designOperation ⟨e.operation, chosen e.operation, e.dateSpec.isSome,
      (evaluateDateExpression clock e now next).1⟩ := by
  refine ⟨fun h => ?_, fun t o h => ?_, fun h => ?_⟩
  · simp only at h ⊢; rw [h]; rfl
  · simp only at h ⊢; rw [h]; exact chosen_iff t o
  · simp only at h ⊢
    rw [evaluate_chosen]
    rcases h with h | ⟨h, h'⟩
    · simp [h]
    · rw [h]; cases hs : e.dateSpec <;> simp_all

/-! ## Comparing with a start and an end -/

/-- An attribute as the design properties speak of it. -/
def attributeOf (clock : Int) (a : Attr) : Attribute :=
  match a with
  | none => .missing
  | some _ => match readTime clock a with
    | none => .refused
    | some t => .read t

theorem attributeOf_read (clock : Int) (a : Attr) (t : Time) :
    attributeOf clock a = .read t ↔ readTime clock a = some t := by
  rcases a with _ | a
  · simp [attributeOf, readTime]
  · simp only [attributeOf]; cases readTime clock (some a) <;> simp

/-- The date/time that was read, if one was. -/
def timeOf : Attribute → Option Time
  | .read t => some t
  | _ => none

theorem timeOf_attributeOf (clock : Int) (a : Attr) : timeOf (attributeOf clock a) = readTime clock a := by
  rcases a with _ | a
  · rfl
  · simp only [attributeOf]; cases readTime clock (some a) <;> rfl

/-- What a start plus a duration comes to. -/
def durationOf : Option Time → Option DurationElement → Option Time
  | some s, some d => some (unpackDuration d s)
  | _, _ => none

/-- How the current time compares with a time, 0 if there is none. -/
def versus (now : Time) : Option Time → Int
  | none => 0
  | some t => compareTimes now t

/-- What the operation `o` comes to, and the change that it offers, if it compares times. -/
def evaluateCompared (o : Operation) (start stop : Option Time) (d : Option DurationElement) (now : Time) :
    Outcome × Option Time :=
  match o with
  | .gt => evaluateGt start now none
  | .lt => evaluateLt stop now none
  | .inRange => evaluateInRange start stop d now none
  | .dateSpec => (.undetermined, none)

/-- An evaluation of the model as the design properties speak of it, with no change offered before. -/
def comparedOf (o : Operation) (start stop : Attribute) (d : Option DurationElement) (now : Time) :
    Compared where
  operation := o
  start := start
  stop := stop
  durationEnd := durationOf (timeOf start) d
  vsStart := versus now (timeOf start)
  vsEnd := versus now (match timeOf stop with | some t => some t | none => durationOf (timeOf start) d)
  outcome := (evaluateCompared o (timeOf start) (timeOf stop) d now).1
  candidate := (evaluateCompared o (timeOf start) (timeOf stop) d now).2

/-- **What `comparedOf` describes is what the model makes of an expression** whose operation compares
times. -/
theorem comparedOf_evaluate (clock : Int) (e : DateExpression) (now : Time) (o : Operation)
    (h : chosen e.operation = some o) (ho : o ≠ .dateSpec) :
    let c := comparedOf o (attributeOf clock e.start) (attributeOf clock e.stop) e.duration now
    (c.outcome, c.candidate) = evaluateDateExpression clock e now none := by
  simp only [comparedOf, timeOf_attributeOf]
  rw [evaluate_chosen, h]
  cases o <;> first | rfl | exact absurd rfl ho

theorem design_strict (o : Operation) (start stop : Attribute) (d : Option DurationElement) (now : Time) :
    designStrict (comparedOf o start stop d now) := by
  refine ⟨fun ho => ?_, fun ho => ?_⟩ <;> simp only [comparedOf] at ho ⊢ <;> subst ho
  · cases start <;> simp only [timeOf, evaluateCompared, evaluateGt, versus]
    split <;> rename_i h <;> simp only [h, ↓reduceIte]
  · cases stop <;> simp only [timeOf, evaluateCompared, evaluateLt, versus]
    split <;> rename_i h <;> simp only [h, ↓reduceIte]

theorem design_inRange (o : Operation) (start stop : Attribute) (d : Option DurationElement) (now : Time) :
    designInRange (comparedOf o start stop d now) := by
  intro ho
  simp only [comparedOf] at ho
  subst ho
  have split3 : ∀ (c : Int) (x y : Outcome × Option Time), (if c > 0 then x else y).1 =
      if c > 0 then x.1 else y.1 := by intro c x y; split <;> rfl
  cases start <;> cases stop <;> rcases d with _ | d <;>
    simp [comparedOf, Compared.last, timeOf, durationOf, versus, evaluateCompared, evaluateInRange, split3] <;>
    (try constructor) <;> intro h <;> simp [h, Int.not_lt.2, split3]

theorem secondLater_addSeconds (t : Time) (h0 : 0 ≤ t.seconds) (h1 : t.seconds ≤ 86400) (hy : 1 ≤ t.year)
    (hy' : t.year < 2147483646) (hd : 1 ≤ t.day) (hd' : t.day ≤ 366) : SecondLater t (addSeconds t 1) := by
  have hl : ((Spec.Date.daysInYear t.year.toNat : Nat) : Int) = yearDays t.year := by
    rw [← yearDays_eq, Int.toNat_of_nonneg (by omega)]
  have hb := yearDays_bounds t.year
  have hb' := yearDays_bounds (t.year + 1)
  have e1 : (1 : Int).tmod 86400 = 1 := by decide
  have e2 : (1 : Int).tdiv 86400 = 0 := by decide
  simp only [SecondLater, hl]
  by_cases h : t.seconds = 86400
  · have hadd : addSeconds t 1 = addDays { t with seconds := 1 } 1 := by
      simp [addSeconds, daySeconds, e1, e2, h]
    rw [hadd]
    by_cases hlast : t.day + 1 ≤ yearDays t.year
    · have : addDays { t with seconds := 1 } 1 = { t with seconds := 1, day := t.day + 1 } := by
        simp only [addDays, Int.zero_lt_one, ↓reduceIte]
        rw [normalizeUp]
        simp [show ¬ yearDays t.year < t.day + 1 by omega]
      rw [this]
      exact ⟨rfl, fun _ => by omega, fun _ => ⟨rfl, fun _ => ⟨rfl, rfl⟩, fun _ => by omega⟩⟩
    · have : addDays { t with seconds := 1 } 1 =
          { t with seconds := 1, year := t.year + 1, day := t.day + 1 - yearDays t.year } := by
        simp only [addDays, Int.zero_lt_one, ↓reduceIte]
        rw [normalizeUp]
        simp only [show yearDays t.year < t.day + 1 by omega, ↓reduceIte, lastYear_eq,
          show ¬ 2147483647 < t.year + 1 by omega]
        rw [normalizeUp]
        simp [show ¬ yearDays (t.year + 1) < t.day + 1 - yearDays t.year by omega]
      rw [this]
      exact ⟨rfl, fun _ => by omega, fun _ => ⟨rfl, fun _ => by omega, fun _ => ⟨rfl, rfl⟩⟩⟩
  · have : addSeconds t 1 = { t with seconds := t.seconds + 1 } := by
      simp only [addSeconds, daySeconds, e1, e2, show ¬ t.seconds + 1 > 86400 by omega,
        show ¬ t.seconds + 1 < 0 by omega, ↓reduceIte]
      simp [addDays]
    rw [this]
    exact ⟨rfl, fun _ => rfl, fun h' => absurd h' h⟩

/-- A date/time that the code can go on from: also day 366 of a year that has 365. -/
def Sound (t : Time) : Prop :=
  0 ≤ t.seconds ∧ t.seconds ≤ 86400 ∧ 1 ≤ t.year ∧ t.year < 2147483646 ∧ 1 ≤ t.day ∧ t.day ≤ 366

/-- For a start and an end that the code can go on from. -/
theorem design_candidate (o : Operation) (start stop : Attribute) (d : Option DurationElement) (now : Time)
    (hs : ∀ t, start = .read t → Sound t)
    (hl : ∀ t, (comparedOf o start stop d now).last = some t → Sound t) :
    designCandidate (comparedOf o start stop d now) := by
  have later : ∀ t, Sound t → SecondLater t (addSeconds t 1) :=
    fun t ⟨a, b, c, d, f, g⟩ => secondLater_addSeconds t a b c d f g
  cases o with
  | gt =>
    cases start with
    | read s =>
      by_cases hc : compareTimes now s > 0 <;>
        simp [designCandidate, comparedOf, timeOf, evaluateCompared, evaluateGt, setIfEarlier, hc]
      exact later s (hs s rfl)
    | _ => simp [designCandidate, comparedOf, timeOf, evaluateCompared, evaluateGt]
  | lt =>
    cases stop with
    | read s =>
      by_cases hc : compareTimes now s < 0 <;>
        simp [designCandidate, comparedOf, timeOf, evaluateCompared, evaluateLt, setIfEarlier, hc]
    | _ => simp [designCandidate, comparedOf, timeOf, evaluateCompared, evaluateLt]
  | dateSpec => simp [designCandidate, comparedOf, evaluateCompared]
  | inRange =>
    have key : ∀ (st : Option Time) (l : Time), Sound l →
        (∀ s, st = some s → start = .read s) →
        (comparedOf .inRange start stop d now).last = some l →
        evaluateCompared .inRange (timeOf start) (timeOf stop) d now =
          (match st with
            | none => if compareTimes now l > 0 then (.after, none) else (.within, some (addSeconds l 1))
            | some s => if compareTimes now s < 0 then (.before, some s) else
              if compareTimes now l > 0 then (.after, none) else (.within, some (addSeconds l 1))) →
        designCandidate (comparedOf .inRange start stop d now) := by
      intro st l hS hst hlast he
      have h1 : (comparedOf .inRange start stop d now).outcome = (evaluateCompared .inRange (timeOf start)
        (timeOf stop) d now).1 := rfl
      have h2 : (comparedOf .inRange start stop d now).candidate = (evaluateCompared .inRange (timeOf start)
        (timeOf stop) d now).2 := rfl
      have h3 : (comparedOf .inRange start stop d now).operation = .inRange := rfl
      have h4 : (comparedOf .inRange start stop d now).start = start := rfl
      rw [he] at h1 h2
      simp only [designCandidate, h1, h2, h3, h4, hlast]
      rcases st with _ | s
      · by_cases hc : compareTimes now l > 0 <;> simp [hc]
        exact later l hS
      · by_cases hb : compareTimes now s < 0
        · simp [hb, hst s rfl]
        · by_cases hc : compareTimes now l > 0 <;> simp [hb, hc]
          exact later l hS
    cases start with
    | read s =>
      cases stop with
      | read t =>
        exact key (some s) t (hl t rfl) (by simp) rfl
          (by simp [evaluateCompared, timeOf, evaluateInRange, setIfEarlier])
      | _ =>
        rcases d with _ | d
        · by_cases hb : compareTimes now s < 0 <;>
            simp [designCandidate, comparedOf, Compared.last, timeOf, durationOf, evaluateCompared,
              evaluateInRange, setIfEarlier, hb]
        · exact key (some s) _ (hl _ rfl) (by simp) rfl
            (by simp [evaluateCompared, timeOf, evaluateInRange, setIfEarlier])
    | _ =>
      cases stop with
      | read t =>
        exact key none t (hl t rfl) (by simp) rfl
          (by simp [evaluateCompared, timeOf, evaluateInRange, setIfEarlier])
      | _ => simp [designCandidate, comparedOf, timeOf, evaluateCompared, evaluateInRange]

/-! ## The next re-check -/

theorem design_earliest (held : Option Time) (t : Time) :
    designEarliest ⟨held, t, held.any (compareTimes t · < 0), setIfEarlier held t⟩ := by
  rcases held with _ | h
  · simp [designEarliest, setIfEarlier]
  · simp [designEarliest, setIfEarlier]

theorem design_recheck (now change before : Int) :
    designRecheck ⟨now, change, before, updateRecheck now change before⟩ := rfl

/-- What a change offered makes of the one that is held. -/
def offer (held offered : Option Time) : Option Time :=
  match offered with
  | none => held
  | some t => setIfEarlier held t

/-- **A change that other conditions gave before is replaced only by an earlier one** (`design_earliest`), and
does not matter for the outcome. -/
theorem evaluate_offer (clock : Int) (e : DateExpression) (now : Time) (next : Option Time) :
    evaluateDateExpression clock e now next =
      ((evaluateDateExpression clock e now none).1, offer next (evaluateDateExpression clock e now none).2) := by
  rw [evaluate_chosen, evaluate_chosen]
  generalize readTime clock e.start = start
  generalize readTime clock e.stop = stop
  rcases chosen e.operation with _ | o
  · rfl
  · cases o with
    | dateSpec => cases e.dateSpec <;> rfl
    | _ =>
      cases start <;> cases stop <;> cases e.duration <;>
        simp only [evaluateGt, evaluateLt, evaluateInRange, offer] <;>
        (repeat' split) <;> simp_all [setIfEarlier]

/-! ## Durations -/

/-- The number that is read from an attribute, as `designInteger` speaks of it. -/
def readNumber (a : Attr) : Option (Option Int) :=
  a.map fun text => match scanLL text with
    | .ok n => some n
    | _ => none

/-- The amount of an attribute, as the design properties speak of it. -/
def amountOf : Attr → Amount
  | none => .nothing
  | some text => match scanLL text with
    | .ok n => if n < -2147483648 ∨ 2147483647 < n then .refused else if n = 0 then .nothing else .some n
    | _ => .refused

theorem design_amount (a : Attr) : designAmount (readNumber a) (amountOf a) := by
  rcases a with _ | text
  · rfl
  · cases hs : scanLL text <;> simp [designAmount, amountOf, readNumber, hs]

/-- **What `amountOf` describes is what the model adds.** -/
theorem addAmount_amountOf (add : Time → Int → Time) (t : Time) (a : Attr) :
    addAmount add t (readAmount a) = match amountOf a with | .some n => add t n | _ => t := by
  rcases a with _ | text
  · rfl
  · cases hs : scanLL text with
    | ok n =>
      simp only [addAmount, amountOf, readAmount, hs]
      by_cases h1 : n < -2147483648 ∨ 2147483647 < n
      · rw [ite_eq_right (show ¬ (-2147483648 ≤ n ∧ n ≤ 2147483647) by omega)]; simp [h1]
      · rw [ite_eq_left (show -2147483648 ≤ n ∧ n ≤ 2147483647 by omega)]
        by_cases h2 : n = 0 <;> simp [h1, h2]
    | _ => simp [addAmount, amountOf, readAmount, hs]

/-- Adding an amount of the unit with a number, as `Unpacked` counts them. -/
def addUnit : Nat → Time → Int → Time
  | 0 => addYears
  | 1 => addMonths
  | 2 => addWeeks
  | 3 => addDays
  | 4 => addHours
  | 5 => addMinutes
  | _ => addSeconds

/-- The times on the way to the end of a duration, the start and the end included. -/
def unpackTimes (d : DurationElement) (t₀ : Time) : List Time :=
  let t₁ := addAmount addYears t₀ (readAmount d.years)
  let t₂ := addAmount addMonths t₁ (readAmount d.months)
  let t₃ := addAmount addWeeks t₂ (readAmount d.weeks)
  let t₄ := addAmount addDays t₃ (readAmount d.days)
  let t₅ := addAmount addHours t₄ (readAmount d.hours)
  let t₆ := addAmount addMinutes t₅ (readAmount d.minutes)
  [t₀, t₁, t₂, t₃, t₄, t₅, t₆, addAmount addSeconds t₆ (readAmount d.seconds)]

theorem design_unpack (d : DurationElement) (start : Time) :
    (unpackTimes d start).getLast? = some (unpackDuration d start) ∧
    designUnpack ⟨[amountOf d.years, amountOf d.months, amountOf d.weeks, amountOf d.days,
      amountOf d.hours, amountOf d.minutes, amountOf d.seconds], unpackTimes d start, addUnit⟩ := by
  have gen : ∀ (x : Amount) (f : Time → Int → Time) (t : Time),
      (match x with | .some n => f t n | _ => t) =
        match some x with | some (.some n) => f t n | _ => t := by
    intro x f t; cases x <;> rfl
  refine ⟨rfl, rfl, rfl, fun i hi => ?_⟩
  have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 := by omega
  rcases this with h | h | h | h | h | h | h <;> subst h <;>
    exact ⟨_, _, rfl, rfl, by rw [addAmount_amountOf]; exact gen _ _ _⟩

/-- The integer at the start of a text: white space, a sign, digits, and then something that is no digit. If
there is no sign or there are no digits, the text has to be read that way: what follows begins neither with white space nor with a sign. -/
theorem design_integer (space : List Char) (sign : Option Char) (digits rest : List Char)
    (hr : NoDigit rest)
    (hs : sign = none → digits = [] → ∀ c ∈ rest.head?, isCSpace c = false ∧ c ≠ '-' ∧ c ≠ '+') :
    designInteger space sign digits
      (match scanLL (space ++ (sign.toList ++ (digits ++ rest))) with | .ok n => some n | _ => none) := by
  intro hspace hsign hdigits
  have hsp : ∀ c ∈ space, isCSpace c = true := by
    intro c hc
    have := hspace c hc
    simp only [List.mem_cons, List.not_mem_nil, or_false] at this
    rcases this with h | h | h | h | h | h <;> subst h <;> decide
  have hdrop : ∀ l : List Char, (∀ c ∈ l.head?, isCSpace c = false) → l.dropWhile isCSpace = l := by
    intro l hl
    cases l with
    | nil => rfl
    | cons c l => exact List.dropWhile_cons_of_neg (by simp [hl c (by simp)])
  have hscan : ∀ neg, scanDigits neg digits =
      if digits = [] then .einval
      else if (if neg then -((Nat.ofDigitChars 10 digits 0 : Nat) : Int) else (Nat.ofDigitChars 10 digits 0 : Nat)) <
          llongMin ∨ (if neg then -((Nat.ofDigitChars 10 digits 0 : Nat) : Int) else
          (Nat.ofDigitChars 10 digits 0 : Nat)) > llongMax then .erange
      else .ok (if neg then -((Nat.ofDigitChars 10 digits 0 : Nat) : Int) else (Nat.ofDigitChars 10 digits 0 : Nat)) := by
    intro neg; cases digits <;> rfl
  have finish : ∀ neg, (match scanDigits neg digits with | .ok n => some n | _ => none) =
      (if digits = [] ∨ (if neg then -((Nat.ofDigitChars 10 digits 0 : Nat) : Int) else
          (Nat.ofDigitChars 10 digits 0 : Nat)) < -(2 ^ 63) ∨
        2 ^ 63 ≤ (if neg then -((Nat.ofDigitChars 10 digits 0 : Nat) : Int) else
          (Nat.ofDigitChars 10 digits 0 : Nat)) then none
      else some (if neg then -((Nat.ofDigitChars 10 digits 0 : Nat) : Int) else
          ((Nat.ofDigitChars 10 digits 0 : Nat) : Int))) := by
    intro neg
    rw [hscan]
    generalize (if neg then -((Nat.ofDigitChars 10 digits 0 : Nat) : Int) else
      ((Nat.ofDigitChars 10 digits 0 : Nat) : Int)) = v
    have e1 : llongMin = -(2 ^ 63) := rfl
    have e2 : llongMax = 2 ^ 63 - 1 := rfl
    by_cases h : digits = []
    · simp [h]
    · simp only [h, false_or, ↓reduceIte, e1, e2]
      by_cases hv : v < -(2 ^ 63) ∨ 2 ^ 63 ≤ v
      · rw [ite_eq_left (by omega), ite_eq_left hv]
      · rw [ite_eq_right (by omega), ite_eq_right hv]
  have htake := takeWhile_num hdigits hr
  simp only [scanLL, List.dropWhile_append_of_pos hsp]
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hsign
  rcases hsign with h | h | h <;> subst h
  · have hns : ∀ c ∈ (digits ++ rest).head?, isCSpace c = false ∧ c ≠ '-' ∧ c ≠ '+' := by
      cases digits with
      | nil => exact hs rfl rfl
      | cons c ds =>
        intro x hx
        simp only [List.cons_append, List.head?_cons, Option.mem_def, Option.some.injEq] at hx
        subst hx
        have := digit_facts (hdigits c (by simp))
        exact ⟨this.1, this.2.1, this.2.2.1⟩
    have hsg : splitSign (digits ++ rest) = (false, digits ++ rest) := by
      generalize digits ++ rest = l at hns
      cases l with
      | nil => rfl
      | cons c l =>
        have := hns c (by simp)
        unfold splitSign; split <;> simp_all
    simp only [Option.toList, List.nil_append]
    rw [hdrop _ (fun c hc => (hns c hc).1), hsg, htake]
    simpa using finish false
  · simp only [Option.toList, List.cons_append, List.nil_append]
    rw [hdrop _ (by simp; decide)]
    simp only [splitSign, htake]
    simpa using finish false
  · simp only [Option.toList, List.cons_append, List.nil_append]
    rw [hdrop _ (by simp; decide)]
    simp only [splitSign, htake]
    simpa using finish true

/-! ## Date specifications -/

/-- What a text is read as, as the design properties speak of it. -/
def rangeOf (text : List Char) : ReadRange :=
  match readRange text with
  | none => .refused
  | some (low, high) => .limits (limit low) (limit high)

theorem mem_takeWhile {p : Char → Bool} : ∀ {l : List Char}, ∀ c ∈ l.takeWhile p, p c = true
  | [], _, h => by simp at h
  | x :: l, c, h => by
    rw [List.takeWhile_cons] at h
    split at h
    · rcases List.mem_cons.1 h with h | h
      · subst h; assumption
      · exact mem_takeWhile c h
    · simp at h

theorem all_of_dropWhile {p : Char → Bool} : ∀ {l : List Char}, l.dropWhile p = [] → ∀ c ∈ l, p c = true
  | [], _, _, h => by simp at h
  | x :: l, h, c, hc => by
    rw [List.dropWhile_cons] at h
    split at h
    · rcases List.mem_cons.1 hc with hc | hc
      · subst hc; assumption
      · exact all_of_dropWhile h c hc
    · simp at h

theorem scan_ne_dash (text : List Char) (n : Int) (h : wholeInteger text = some n) :
    scanLL text = .ok n ∧ afterInteger text = [] := by
  simp only [wholeInteger] at h
  split at h
  · split at h <;> simp_all
  · simp at h

theorem whole_ne_nil (text : List Char) (n : Int) (h : wholeInteger text = some n) :
    text ≠ [] ∧ text ≠ ['-'] := by
  have h1 : wholeInteger [] = none := by decide
  have h2 : wholeInteger ['-'] = none := by decide
  constructor <;> intro e <;> subst e <;> simp_all

/-- What follows the digits does not change what is read, if it does not begin with one. -/
theorem scan_append (a rest : List Char) (n : Int) (h : wholeInteger a = some n) (hr : NoDigit rest) :
    scanLL (a ++ rest) = .ok n ∧ afterInteger (a ++ rest) = rest := by
  obtain ⟨h1, h2⟩ := scan_ne_dash a n h
  simp only [scanLL, afterInteger] at h1 h2 ⊢
  have hne : a.dropWhile isCSpace ≠ [] := by
    intro e; rw [e] at h1; exact absurd h1 (by simp [splitSign, scanDigits])
  have hd : (a ++ rest).dropWhile isCSpace = a.dropWhile isCSpace ++ rest := by
    rw [List.dropWhile_append]; simp [hne]
  rw [hd]
  generalize a.dropWhile isCSpace = b at *
  have hsg : splitSign (b ++ rest) = ((splitSign b).1, (splitSign b).2 ++ rest) := by
    cases b with
    | nil => exact absurd rfl hne
    | cons c b =>
      by_cases c1 : c = '-'
      · subst c1; rfl
      · by_cases c2 : c = '+'
        · subst c2; rfl
        · simp only [List.cons_append]; unfold splitSign; simp [c1, c2]
  rw [hsg]
  generalize splitSign b = sg at *
  have hall : ∀ c ∈ sg.2, c.isDigit = true := all_of_dropWhile h2
  have e : sg.2.takeWhile Char.isDigit = sg.2 := by
    have := takeWhile_num (rest := []) hall (by simp [NoDigit]); simpa using this
  rw [e] at h1
  refine ⟨by rw [takeWhile_num hall hr]; exact h1, ?_⟩
  simp only
  rw [List.dropWhile_append_of_pos hall]
  cases rest with
  | nil => rfl
  | cons x xs => exact List.dropWhile_cons_of_neg (by simp [hr x (by simp)])

/-- A text with an integer at its start is that integer, as a whole text, and what follows it. -/
theorem scan_split (text : List Char) (n : Int) (h : scanLL text = .ok n) :
    ∃ a, text = a ++ afterInteger text ∧ wholeInteger a = some n := by
  let lead := text.takeWhile isCSpace
  let b := text.dropWhile isCSpace
  have hlead : ∀ c ∈ lead, isCSpace c = true := fun c hc => mem_takeWhile c hc
  have htext : text = lead ++ b := (List.takeWhile_append_dropWhile).symm
  let ds := (splitSign b).2.takeWhile Char.isDigit
  have hds : ∀ c ∈ ds, c.isDigit = true := fun c hc => mem_takeWhile c hc
  have hscan : scanDigits (splitSign b).1 ds = .ok n := h
  have hne : ds ≠ [] := by intro e; rw [e] at hscan; exact absurd hscan (by simp [scanDigits])
  obtain ⟨sg, hsg, hb⟩ : ∃ sg : List Char, (∀ r, (r ≠ [] → ∀ c ∈ r.head?, c.isDigit = true) → r ≠ [] →
      (sg ++ r).dropWhile isCSpace = sg ++ r ∧ splitSign (sg ++ r) = ((splitSign b).1, r)) ∧
      b = sg ++ (splitSign b).2 := by
    have plain : ∀ r : List Char, (r ≠ [] → ∀ c ∈ r.head?, c.isDigit = true) → r ≠ [] →
        r.dropWhile isCSpace = r ∧ splitSign r = (false, r) := by
      intro r hr hr'
      cases r with
      | nil => exact absurd rfl hr'
      | cons c r =>
        have f := digit_facts (hr hr' c (by simp))
        refine ⟨List.dropWhile_cons_of_neg (by simp [f.1]), ?_⟩
        unfold splitSign; simp [f.2.1, f.2.2.1]
    generalize b = b
    unfold splitSign
    split
    · exact ⟨['-'], fun r _ _ => ⟨List.dropWhile_cons_of_neg (by decide), rfl⟩, rfl⟩
    · exact ⟨['+'], fun r _ _ => ⟨List.dropWhile_cons_of_neg (by decide), rfl⟩, rfl⟩
    · exact ⟨[], fun r h1 h2 => plain r h1 h2, rfl⟩
  have hhead : ds ≠ [] → ∀ c ∈ ds.head?, c.isDigit = true := by
    intro _ c hc; exact hds c (List.mem_of_mem_head? hc)
  obtain ⟨g1, g2⟩ := hsg ds hhead hne
  refine ⟨lead ++ (sg ++ ds), ?_, ?_⟩
  · have : (splitSign b).2 = ds ++ (splitSign b).2.dropWhile Char.isDigit :=
      (List.takeWhile_append_dropWhile).symm
    show text = lead ++ (sg ++ ds) ++ (splitSign b).2.dropWhile Char.isDigit
    rw [List.append_assoc, List.append_assoc, ← this, ← hb]; exact htext
  · have e1 : ds.takeWhile Char.isDigit = ds := by
      have := takeWhile_num (rest := []) hds (by simp [NoDigit]); simpa using this
    have e2 : ds.dropWhile Char.isDigit = [] := by
      have := List.dropWhile_append_of_pos (l₂ := []) hds; simpa using this
    simp only [wholeInteger, scanLL, afterInteger, List.dropWhile_append_of_pos hlead, g1, g2, e1, e2, hscan,
      ↓reduceIte]

theorem readRange_other (text : List Char) (h0 : text ≠ []) (h : text.head? ≠ some '-') :
    readRange text =
      match scanLL text with
      | .ok low =>
        match afterInteger text with
        | [] => some (low, low)
        | ['-'] => some (low, noLimit)
        | '-' :: rest => (wholeInteger rest).map (low, ·)
        | _ => none
      | _ => none :=
  readRange.eq_3 _ h0 (by intro r e; subst e; simp at h)

theorem design_readRange (text : List Char) :
    designReadRange (fun t n => wholeInteger t = some n) text (rangeOf text) := by
  have dash : ∀ r, NoDigit ('-' :: r) := fun r => noDigit_cons (by decide)
  have hl : limit noLimit = none := rfl
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro h; rcases h with h | h <;> subst h <;> decide
  · intro rest n h hn
    subst h
    simp [rangeOf, readRange, hn, hl]
  · intro n h hn
    obtain ⟨h1, h2⟩ := scan_ne_dash _ _ hn
    simp [rangeOf, readRange_other text (whole_ne_nil _ _ hn).1 h, h1, h2]
  · intro a n h hn ht
    subst ht
    obtain ⟨h1, h2⟩ := scan_append a ['-'] n hn (dash _)
    have ha := (whole_ne_nil _ _ hn).1
    have hh : (a ++ ['-']).head? ≠ some '-' := by cases a <;> simp_all
    simp [rangeOf, readRange_other _ (by simp) hh, h1, h2, hl]
  · intro a b m n h hm hn ht
    subst ht
    obtain ⟨h1, h2⟩ := scan_append a ('-' :: b) m hm (dash _)
    have ha := (whole_ne_nil _ _ hm).1
    have hb := (whole_ne_nil _ _ hn).1
    have hh : (a ++ '-' :: b).head? ≠ some '-' := by cases a <;> simp_all
    rw [rangeOf, readRange_other _ (by simp) hh, h1, h2]
    cases b with
    | nil => exact absurd rfl hb
    | cons c b => simp [hn]
  · intro h
    by_cases hd : text.head? = some '-'
    · left
      cases text with
      | nil => simp at hd
      | cons c rest =>
        simp only [List.head?_cons, Option.some.injEq] at hd
        subst hd
        cases hw : wholeInteger rest with
        | none => exact absurd (by simp [rangeOf, readRange, hw]) h
        | some n => exact ⟨rest, n, rfl, hw⟩
    · right
      refine ⟨hd, ?_⟩
      have h0 : text ≠ [] := by intro e; subst e; exact h (by decide)
      rw [rangeOf, readRange_other text h0 hd] at h
      cases hs : scanLL text with
      | ok n =>
        obtain ⟨a, ha, hw⟩ := scan_split text n hs
        rw [hs] at h
        generalize afterInteger text = r at *
        match r with
        | [] => rw [List.append_nil] at ha; subst ha; exact .inl ⟨n, hw⟩
        | ['-'] => exact .inr (.inl ⟨a, n, hw, ha⟩)
        | '-' :: c :: b =>
          cases hb : wholeInteger (c :: b) with
          | none => exact absurd (by simp [hb]) h
          | some m => exact .inr (.inr ⟨a, c :: b, n, m, hw, hb, ha⟩)
        | x :: b =>
          by_cases hx : x = '-'
          · subst hx
            cases b with
            | nil => exact .inr (.inl ⟨a, n, hw, ha⟩)
            | cons c b =>
              cases hb : wholeInteger (c :: b) with
              | none => exact absurd (by simp [hb]) h
              | some m => exact .inr (.inr ⟨a, c :: b, n, m, hw, hb, ha⟩)
          · exact absurd (by simp [hx]) h
      | _ => rw [hs] at h; exact absurd rfl h

/-- The checks of a date specification as the design properties speak of them. -/
def checkOf (c : Attr × Int) : Option ReadRange × Int := (c.1.map rangeOf, c.2)

theorem checkRange_cases (c : Attr × Int) :
    (checkRange c.1 c.2 = .ok ↔ ¬ Below (checkOf c) ∧ ¬ Above (checkOf c)) ∧
      (Below (checkOf c) → checkRange c.1 c.2 = .before) ∧ (Above (checkOf c) → checkRange c.1 c.2 = .after) := by
  obtain ⟨a, v⟩ := c
  rcases a with _ | text
  · simp [checkRange, checkOf, Below, Above]
  · simp only [checkRange, checkOf, Option.map_some, Option.bind_some, rangeOf]
    rcases readRange text with _ | ⟨low, high⟩
    · simp [Below, Above]
    · have hn : noLimit = -1 := rfl
      by_cases h1 : low = -1 <;> by_cases h2 : high = -1 <;>
        simp only [limit, h1, h2, hn, ↓reduceIte, Below, Above, ne_eq, not_true_eq_false, not_false_eq_true,
          false_and, true_and, and_true, and_false] <;>
        (repeat' split) <;> simp_all <;> omega

theorem firstFailure_split (before after : List (Attr × Int)) (c : Attr × Int)
    (h : ∀ b ∈ before, checkRange b.1 b.2 = .ok) (hc : checkRange c.1 c.2 ≠ .ok) :
    firstFailure (before ++ c :: after) = checkRange c.1 c.2 := by
  induction before with
  | nil =>
    simp only [List.nil_append, firstFailure]
  | cons b bs ih =>
    simp only [List.cons_append, firstFailure, h b (by simp)]
    exact ih fun x hx => h x (by simp [hx])

theorem design_dateSpec (clock : Int) (e : DateExpression) (s : DateSpecElement) (now : Time)
    (next : Option Time) (ho : chosen e.operation = some .dateSpec) (hs : e.dateSpec = some s) :
    designDateSpec ⟨(specChecks s now).map checkOf, (evaluateDateExpression clock e now next).1, next,
      (evaluateDateExpression clock e now next).2⟩ := by
  rw [evaluate_chosen, ho, hs]
  refine ⟨?_, ?_, rfl⟩
  · simp only [evaluateDateSpec, firstFailure_ok, List.mem_map, forall_exists_index, and_imp,
      forall_apply_eq_imp_iff₂]
    exact ⟨fun h c hc => (checkRange_cases c).1.1 (h c hc), fun h c hc => (checkRange_cases c).1.2 (h c hc)⟩
  · intro before c after h hb
    simp only at h ⊢
    obtain ⟨b', r', h0, h1, h2⟩ := List.map_eq_append_iff.1 h
    obtain ⟨c', a', h3, h4, h5⟩ := List.map_eq_cons_iff.1 h2
    subst h1 h4 h3
    have hok : ∀ x ∈ b', checkRange x.1 x.2 = .ok :=
      fun x hx => (checkRange_cases x).1.2 (hb _ (List.mem_map_of_mem hx))
    have hc' := checkRange_cases c'
    simp only [evaluateDateSpec, h0]
    exact ⟨fun h => by rw [firstFailure_split _ _ _ hok (by rw [hc'.2.1 h]; decide)]; exact hc'.2.1 h,
      fun h => by rw [firstFailure_split _ _ _ hok (by rw [hc'.2.2 h]; decide)]; exact hc'.2.2 h⟩

end PcmkVerif.Proofs.Rule
