-- SPDX-License-Identifier: GPL-2.0-or-later
import PcmkVerif.Spec.Date

/-!
# Rules: conditions on the date and time

What *Pacemaker Explained* (2.1.11) says about the element `date_expression`, in "Rules",
"Date/Time Expressions", and about the types of its attributes, in "Configuration Value Types":

* `gt`: "The expression is satisfied if the current date/time is after `start` (which is required)";
  `lt`: "... is before `end` (which is required)"; `in_range`: "... is greater than or equal to `start`
  (if specified) and less than or equal to either `end` (if specified) or `start` plus the value of the
  `duration` element (if one is contained in the `date_expression`)", with "At least one of `start` or
  `end` must be specified" and "If both `end` and `duration` are specified, `duration` is ignored";
* `date_spec`: the expression is satisfied if the current date/time "matches the specification given in
  the contained `date_spec` element", and for each attribute of that, "If this is set, the expression is
  satisfied only if the current time's second is within this range. Allowed integers: 0 to 59", and
  likewise for the others;
* `range`: "a single nonnegative integer or a dash-separated range of nonnegative integers. Either the
  first or last value may be omitted to leave the range open-ended. Examples: `0`, `3-`, `-5`, `4-6`";
* "Pacemaker can calculate when evaluation of a `date_expression` with an `operation` of `gt`, `lt`, or
  `in_range` will next change, and schedule a cluster re-check for that time. However, it does not do
  this for `date_spec`"; and in "Cluster Options", that it "looks ahead to know when to recheck the
  cluster for failure-timeout settings and most time-based rules";
* of `start="2005-03-01" end="2005-04-01"`: "Because no time is specified with the above dates, 00:00:00
  is implied."

Times are instants here, in whole seconds since the epoch (`PcmkVerif.Spec.Date.instant`). That
"after" and "before" are meant of instants, whatever time zones the times are written in, is **our
reading**. How a text is read as an instant is the matter of `PcmkVerif.Spec.Date.IsDateReader`.

Left open: the years and months of a `duration`, because the documentation does not say how long they
are (its example "Satisfied if the current year is 2005" has one year from 1 January, and gives
`years="2005"` of a `date_spec` as equivalent, which it is not at the first second of 2006, since the end
belongs to an `in_range`); `weeks` and `weekyears`, because what it says of them ("ordinal week of the year", "year in which
the week started (according to the ISO 8601 standard)") does not settle how weeks are counted; `moon`,
which is deprecated; and values that do not have the documented type or are not
among the documented "allowed integers", and ranges whose first value is greater than the last: what these
mean, or whether they are refused, is not documented.
-/

namespace PcmkVerif.Spec.Rule

open PcmkVerif.Spec.Date (DateTime daysBeforeYear daysBeforeMonth twoDigits)

/-! ## Before, after and between -/

/-- The `duration` element, without years and months. -/
structure Duration where
  weeks : Int := 0
  days : Int := 0
  hours : Int := 0
  minutes : Int := 0
  seconds : Int := 0

/-- The length of a duration. A day is 24 hours: that a day is meant to be longer or shorter when
clocks are changed is not documented, and that it is not is our reading. -/
def Duration.length (d : Duration) : Int :=
  604800 * d.weeks + 86400 * d.days + 3600 * d.hours + 60 * d.minutes + d.seconds

/-- A 32-bit signed integer, the documented type `integer`. -/
def IsInteger (n : Int) : Prop := -2147483648 ≤ n ∧ n ≤ 2147483647

/-- Each attribute has the documented type. -/
def Duration.Valid (d : Duration) : Prop :=
  IsInteger d.weeks ∧ IsInteger d.days ∧ IsInteger d.hours ∧ IsInteger d.minutes ∧ IsInteger d.seconds

/-- A `date_expression` that compares the current time with others: `gt`, `lt` and `in_range`. `Moment`
is some representation of dates and times. -/
inductive TimeExpression (Moment : Type) where
  | gt (start : Moment)
  | lt (stop : Moment)
  | inRange (start stop : Option Moment) (duration : Option Duration)

/-- The last instant of an `in_range`, if there is one: `end` if that is given, or else `start` plus the
duration. -/
def lastInstant {Moment : Type} (instant : Moment → Int) :
    (start stop : Option Moment) → Option Duration → Option Int
  | _, some stop, _ => some (instant stop)
  | some start, none, some d => some (instant start + d.length)
  | _, none, _ => none

/-- Whether the expression is satisfied at an instant. Both ends of an `in_range` belong to it. -/
def TimeExpression.SatisfiedAt {Moment : Type} (instant : Moment → Int) (now : Int) :
    TimeExpression Moment → Prop
  | .gt start => instant start < now
  | .lt stop => now < instant stop
  | .inRange start stop d =>
    (∀ s ∈ start, instant s ≤ now) ∧ (∀ e ∈ lastInstant instant start stop d, now ≤ e)

/-- The expression is one that the documentation speaks of: its times are real, an `in_range` has a
`start` or an `end`, and the duration has the documented type and ends at a real time. `real` says
which times exist (for example, those of the years 1583 to 9999). -/
def TimeExpression.Valid {Moment : Type} (real : Moment → Prop) (instant : Moment → Int) :
    TimeExpression Moment → Prop
  | .gt start => real start
  | .lt stop => real stop
  | .inRange start stop d =>
    (start ≠ none ∨ stop ≠ none) ∧ (∀ s ∈ start, real s) ∧ (∀ e ∈ stop, real e) ∧
    (∀ x ∈ d, x.Valid) ∧ ∀ e ∈ lastInstant instant start stop d, ∃ m, real m ∧ instant m = e

/-- `eval` evaluates `gt`, `lt` and `in_range` as documented: `eval e now` is whether `e` is satisfied
when the current time is `now`.

It allows an `in_range` from 09:00:00 to 17:00:00 to be satisfied at 09:00:00 and at 17:00:00, and not at
17:00:01. It forbids that it is not satisfied at 09:00:00, also when the current time is written in
another time zone than the start. -/
def IsTimeEvaluator {Moment : Type} (real : Moment → Prop) (instant : Moment → Int)
    (eval : TimeExpression Moment → Moment → Bool) : Prop :=
  ∀ e now, e.Valid real instant → real now → (eval e now = true ↔ e.SatisfiedAt instant (instant now))

/-- `T` is the first instant after `now` at which the expression is satisfied and was not at `now`, or
the other way around. -/
def TimeExpression.NextChange {Moment : Type} (instant : Moment → Int) (e : TimeExpression Moment)
    (now T : Int) : Prop :=
  now < T ∧ ¬ (e.SatisfiedAt instant T ↔ e.SatisfiedAt instant now) ∧
  ∀ t, now < t → t < T → (e.SatisfiedAt instant t ↔ e.SatisfiedAt instant now)

/-- `schedule e now` is the instant for which a re-check of the cluster is scheduled when only `e` is
evaluated, and `now` is the current time: **if the expression will change, it is when it next does**.
Nothing is asked if it never will. (That a re-check is scheduled always, and not only can be, is our
reading.)

It allows, at 08:00:00, for an `in_range` from 09:00:00 to 17:00:00, a re-check at 09:00:00, and at
09:00:00 one at 17:00:01. It forbids that none is scheduled at 09:00:00, and also an earlier one than
these: "for that time" is taken literally. -/
def IsRecheckScheduler {Moment : Type} (real : Moment → Prop) (instant : Moment → Int)
    (schedule : TimeExpression Moment → Moment → Option Int) : Prop :=
  ∀ e now T, e.Valid real instant → real now → e.NextChange instant (instant now) T →
    schedule e now = some T

/-! ## Date specifications -/

/-- A range of numbers, in the four forms of the documentation's examples. -/
inductive Range where
  | single (n : Nat)
  | atLeast (low : Nat)
  | atMost (high : Nat)
  | between (low high : Nat)

/-- The numbers are integers from `least` to `greatest`, in order. -/
def Range.Valid (least greatest : Nat) : Range → Prop
  | .single n | .atLeast n | .atMost n => least ≤ n ∧ n ≤ greatest
  | .between low high => least ≤ low ∧ low ≤ high ∧ high ≤ greatest

/-- A range as the configuration has it: `0`, `3-`, `-5`, `4-6`. -/
def Range.write : Range → String
  | .single n => toString n
  | .atLeast low => toString low ++ "-"
  | .atMost high => "-" ++ toString high
  | .between low high => toString low ++ "-" ++ toString high

/-- Whether a number is within a range; the ends belong to it. -/
def Range.Contains (n : Nat) : Range → Prop
  | .single m => n = m
  | .atLeast low => low ≤ n
  | .atMost high => n ≤ high
  | .between low high => low ≤ n ∧ n ≤ high

/-- The day of the year, 1 for 1 January. -/
def yearDay (t : DateTime) : Nat := daysBeforeMonth t.year t.month + t.day

/-- The day of the week, 1 for Monday to 7 for Sunday. (1 January of year 1 is a Monday in the Gregorian
calendar, reckoned backwards.) -/
def weekDay (t : DateTime) : Nat := (daysBeforeYear t.year + yearDay t - 1) % 7 + 1

/-- A `date_spec` element, without its `weeks`, `weekyears` and `moon`. Its attributes are ranges, or the
texts that are written for them. -/
structure DateSpec (Attribute : Type) where
  seconds : Option Attribute := none
  minutes : Option Attribute := none
  hours : Option Attribute := none
  monthdays : Option Attribute := none
  weekdays : Option Attribute := none
  yeardays : Option Attribute := none
  months : Option Attribute := none
  years : Option Attribute := none

/-- Every range that is set has the documented "allowed integers". For years none are documented; they
have the type `nonnegative integer`, which has 32 bits. -/
def DateSpec.Valid (s : DateSpec Range) : Prop :=
  (∀ r ∈ s.seconds, r.Valid 0 59) ∧ (∀ r ∈ s.minutes, r.Valid 0 59) ∧ (∀ r ∈ s.hours, r.Valid 0 23) ∧
  (∀ r ∈ s.monthdays, r.Valid 1 31) ∧ (∀ r ∈ s.weekdays, r.Valid 1 7) ∧
  (∀ r ∈ s.yeardays, r.Valid 1 366) ∧ (∀ r ∈ s.months, r.Valid 1 12) ∧
  (∀ r ∈ s.years, r.Valid 0 2147483647)

/-- The element as the configuration has it, with texts for ranges. -/
def DateSpec.write (s : DateSpec Range) : DateSpec String where
  seconds := s.seconds.map Range.write
  minutes := s.minutes.map Range.write
  hours := s.hours.map Range.write
  monthdays := s.monthdays.map Range.write
  weekdays := s.weekdays.map Range.write
  yeardays := s.yeardays.map Range.write
  months := s.months.map Range.write
  years := s.years.map Range.write

/-- Whether a date and time of day is within every range that is set. -/
def DateSpec.Satisfied (s : DateSpec Range) (t : DateTime) : Prop :=
  (∀ r ∈ s.seconds, r.Contains t.second) ∧ (∀ r ∈ s.minutes, r.Contains t.minute) ∧
  (∀ r ∈ s.hours, r.Contains t.hour) ∧ (∀ r ∈ s.monthdays, r.Contains t.day) ∧
  (∀ r ∈ s.weekdays, r.Contains (weekDay t)) ∧ (∀ r ∈ s.yeardays, r.Contains (yearDay t)) ∧
  (∀ r ∈ s.months, r.Contains t.month) ∧ (∀ r ∈ s.years, r.Contains t.year)

/-- `eval` evaluates a `date_spec` as documented: `eval s t` is whether the element with the texts `s` is
satisfied when the current date and time, as the clock that is used shows it, is `t`. Which clock that is (the time zone of which
node) the documentation does not say, and neither does this.

It allows `hours="9-16" weekdays="1-5"` to be satisfied on a Friday at 16:59:59, as the documentation's
example says, and forbids it at 17:00:00. -/
def IsDateSpecEvaluator (eval : DateSpec String → DateTime → Bool) : Prop :=
  ∀ (s : DateSpec Range) (t : DateTime), s.Valid → t.Valid → (eval s.write t = true ↔ s.Satisfied t)

/-! ## Dates without a time -/

/-- A date without a time of day, for example `2005-03-01`. -/
def writeDate (t : DateTime) : String :=
  toString t.year ++ "-" ++ twoDigits t.month ++ "-" ++ twoDigits t.day

/-- **In a date without a time, 00:00:00 is implied**: it is read, and as the same instant as the date with
that time, in the form in which the documentation has a time without a distance from UTC
(`2005-03-31T23:59:59`). `read localOffset s` is as in `PcmkVerif.Spec.Date.IsDateReader`. The
documentation does not say in which time zone either is meant; that it is the same for both is our
reading of "implied". Which instant it is, is left open.

It allows reading `2005-03-01` and `2005-03-01T00:00:00` both as midnight in the time zone of the node, or
both as midnight UTC. It forbids reading the first in UTC and the second in the time zone of the node, and
refusing either. -/
def ImpliesMidnight (read : Int → String → Option Int) : Prop :=
  ∀ localOffset t, t.Valid → -86400 < localOffset → localOffset < 86400 →
    ∃ i, read localOffset (writeDate t) = some i ∧
      read localOffset (writeDate t ++ "T00:00:00") = some i

end PcmkVerif.Spec.Rule
