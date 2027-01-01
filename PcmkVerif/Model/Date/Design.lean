-- SPDX-License-Identifier: GPL-2.0-or-later
import PcmkVerif.Spec.Date
import PcmkVerif.Model.Date.Types

/-!
# Dates and times: design properties

Statements of what the C code of dates does (`lib/common/iso8601.c`), read from the code and written
without a procedure: each relates what goes in to what comes out. They are our reading of the
implementation, **not** what Pacemaker should do ("Design properties" in `docs/METHODOLOGY.md`);
some of them say things that the specification (`PcmkVerif.Spec.Date`) or our expectations
(`PcmkVerif.Model.Date.Expect`) do not allow.

They exist to find errors of the model of dates, which this module does not import. The calendar
(how many days a year and a month have) is that of `PcmkVerif.Spec.Date`.
`coverage/design/dates.json` lists how each property is checked. The properties are the definitions
with the prefix `design`.

Scope, but for `designYearOne`: dates from year 2 to 9999, before and after an operation. At the ends of
the range that the C code can hold it cuts off, and at the lower end the result, the first day of year
1, looks like any other, so year 1 is left out. Amounts for which no C `int` overflows; ASCII texts
that have a date: not those that begin with `T` or have `:` as their third character, which are a time
of the current date.
-/

namespace PcmkVerif.Model.Date.Design

open PcmkVerif.Spec.Date (daysInYear daysInMonth daysBeforeYear daysBeforeMonth Zone)

/-- A date/time inside the scope: a day that its year has, and a time of day that may be the very
end of the day, 24:00:00, which additions can leave behind (`designDayEnd`).

upstream: lib/common/iso8601.c:crm_time_check @ Pacemaker-2.1.11 (but for the end of the day, which
it refuses) -/
def InScope (t : Time) : Prop :=
  2 ≤ t.year ∧ t.year ≤ 9999 ∧ 1 ≤ t.day ∧ t.day ≤ daysInYear t.year.toNat ∧
  0 ≤ t.seconds ∧ t.seconds ≤ 86400

/-- The seconds from the start of year 1 to a date/time, both on the clock that shows it.

upstream: lib/common/iso8601.c:crm_time_get_seconds @ Pacemaker-2.1.11 (before it converts to UTC) -/
def clock (t : Time) : Int := 86400 * (daysBeforeYear t.year.toNat + (t.day - 1)) + t.seconds

/-- Something added to a date/time: `amount` of a unit that the property names.

upstream: lib/common/iso8601.c:crm_time_add_seconds @ Pacemaker-2.1.11 (and its siblings) -/
structure Added where
  before : Time
  amount : Int
  after : Time

/-- **Adding seconds moves the clock by exactly that much**, in either direction, and leaves the
distance from UTC.

upstream: lib/common/iso8601.c:crm_time_add_seconds @ Pacemaker-2.1.11 -/
def designAddSeconds (a : Added) : Prop :=
  InScope a.before → InScope a.after →
    clock a.after = clock a.before + a.amount ∧ a.after.offset = a.before.offset

/-- **An addition of seconds that ends exactly at midnight, coming from before it, stays on the old
day**, at 24:00:00, and no other addition to an ordinary time of day does. "Coming from before it"
is in terms of what is left of the amount when whole days are taken out.

upstream: lib/common/iso8601.c:crm_time_add_seconds @ Pacemaker-2.1.11 (its `>` comparison) -/
def designDayEnd (a : Added) : Prop :=
  InScope a.before → a.before.seconds < 86400 →
    (a.after.seconds = 86400 ↔ a.before.seconds + a.amount.tmod 86400 = 86400)

/-- **Adding days moves the date by exactly that many**, over the ends of years, and keeps the time
of day and the distance from UTC.

upstream: lib/common/iso8601.c:crm_time_add_days @ Pacemaker-2.1.11 -/
def designAddDays (a : Added) : Prop :=
  InScope a.before → InScope a.after →
    clock a.after = clock a.before + 86400 * a.amount ∧ a.after.seconds = a.before.seconds ∧
    a.after.offset = a.before.offset

/-- **There is no date before year 1**: days that lead there lead to its first day instead.

upstream: lib/common/iso8601.c:crm_time_add_days @ Pacemaker-2.1.11 ("no BCE") -/
def designYearOne (a : Added) : Prop :=
  1 ≤ a.before.year → 1 ≤ a.before.day →
    daysBeforeYear a.before.year.toNat + (a.before.day - 1) + a.amount < 0 →
    a.after = { a.before with year := 1, day := 1 }

/-- The day of the year `t.day` is day `d` of month `m`.

upstream: lib/common/iso8601.c:crm_time_get_gregorian @ Pacemaker-2.1.11 -/
def IsDate (t : Time) (m d : Nat) : Prop :=
  1 ≤ m ∧ m ≤ 12 ∧ 1 ≤ d ∧ d ≤ daysInMonth t.year.toNat m ∧
  t.day = daysBeforeMonth t.year.toNat m + d

/-- **Adding months counts months of the calendar and keeps the day of the month**, or takes the
last day of a month that is too short for it.

upstream: lib/common/iso8601.c:crm_time_add_months @ Pacemaker-2.1.11 -/
def designAddMonths (a : Added) : Prop :=
  ∀ m d, InScope a.before → InScope a.after → IsDate a.before m d →
    ∃ m' : Nat, 12 * a.after.year + m' = 12 * a.before.year + m + a.amount ∧
      IsDate a.after m' (min d (daysInMonth a.after.year.toNat m')) ∧
      a.after.seconds = a.before.seconds ∧ a.after.offset = a.before.offset

/-- **Adding years keeps the day of the year**, a number, and not the month and day: after February
the date moves by a day when one of the two years is a leap year and the other is not, and day 366
is kept in a year that has no such day.

upstream: lib/common/iso8601.c:crm_time_add_years @ Pacemaker-2.1.11 -/
def designAddYears (a : Added) : Prop :=
  1 ≤ a.before.year → 1 ≤ a.before.year + a.amount → a.before.year + a.amount ≤ 9999 →
    a.after = { a.before with year := a.before.year + a.amount }

/-- Two date/times compared.

* `a`, `b`: as given; `utcA`, `utcB`: each after its distance from UTC was subtracted as seconds;
* `result`: -1, 0 or 1.

upstream: lib/common/iso8601.c:crm_time_compare @ Pacemaker-2.1.11 -/
structure Compared where
  a : Time
  b : Time
  utcA : Time
  utcB : Time
  result : Int

/-- **Times are compared in UTC, by year, then day, then seconds**, without regard to 24:00:00 of a
day being 00:00:00 of the next.

upstream: lib/common/iso8601.c:crm_time_compare @ Pacemaker-2.1.11 -/
def designCompare (c : Compared) : Prop :=
  designAddSeconds ⟨c.a, -c.a.offset, { c.utcA with offset := c.a.offset }⟩ ∧
  designAddSeconds ⟨c.b, -c.b.offset, { c.utcB with offset := c.b.offset }⟩ ∧
  (c.result = -1 ↔ c.utcA.year < c.utcB.year ∨ (c.utcA.year = c.utcB.year ∧
    (c.utcA.day < c.utcB.day ∨ (c.utcA.day = c.utcB.day ∧ c.utcA.seconds < c.utcB.seconds)))) ∧
  (c.result = 0 ↔ c.utcA.year = c.utcB.year ∧ c.utcA.day = c.utcB.day ∧
    c.utcA.seconds = c.utcB.seconds) ∧
  (c.result = -1 ∨ c.result = 0 ∨ c.result = 1)

/-- A date and time read from a text that is accepted.

* `time`: what the code takes for the time: what follows the leading digits, dashes and `W`s of the
  text if they end at a `T` or a space, without that character; `none` if they end otherwise, and for a
  text that begins with `epoch`. (So for a text that begins with a space it is all the rest of it.)
* `localOffset`: the distance from UTC of the clock of the node, in seconds;
* `offset`: the distance from UTC that the result has;
* `seconds`, `dayAdded`: the time of day of the result, and whether its date is the day after the
  one written.

upstream: lib/common/iso8601.c:parse_date @ Pacemaker-2.1.11 -/
structure Read where
  time : Option (List Char)
  localOffset : Int
  offset : Int
  seconds : Int
  dayAdded : Bool

/-- **Without a time the result is midnight UTC**, not midnight of the node's time zone.

upstream: lib/common/iso8601.c:parse_date @ Pacemaker-2.1.11 (it leaves the members 0) -/
def designDateOnly (r : Read) : Prop :=
  r.time = none → r.seconds = 0 ∧ r.offset = 0 ∧ r.dayAdded = false

/-- **With a time, `Z` anywhere in it means UTC; without one, a distance from UTC is seen only after
a space.** A space after which, and after any more white space, no sign, digit or `Z` follows means
UTC too, also at the end of the text. Without a `Z` or a space, a time gets the node's distance
(`designLocalOffset`), also one with a distance right after it (`00:00:00+09:00`).

upstream: lib/common/iso8601.c:crm_time_parse @ Pacemaker-2.1.11 -/
def designZone (r : Read) : Prop :=
  ∀ t, r.time = some t →
    ('Z' ∈ t → r.offset = 0) ∧
    (∀ p (z : Zone), z.Valid → 'Z' ∉ t → ' ' ∉ p → t = p ++ ' ' :: z.write.toList → r.offset = z.seconds) ∧
    (∀ p q, 'Z' ∉ t → ' ' ∉ p → t = p ++ ' ' :: q →
      (∀ c ∈ q.head?, ¬ c.isDigit ∧ c ≠ '+' ∧ c ≠ '-' ∧ ¬ c.isWhitespace ∧ c ≠ '\x0B' ∧ c ≠ '\x0C') →
      r.offset = 0)

/-- **West of UTC, the minutes of the node's distance are counted the wrong way**: the distance that
a time without one gets is the whole hours, with the rest of minutes added instead of subtracted
(-03:30 becomes -02:30). It is right for whole hours, for less than an hour, and east of UTC. (For a
node whose distance has seconds, which are dropped, nothing is said.)

upstream: lib/common/iso8601.c:crm_time_parse_offset @ Pacemaker-2.1.11 (for no `offset_str`) -/
def designLocalOffset (r : Read) : Prop :=
  ∀ t, r.time = some t → 'Z' ∉ t → ' ' ∉ t → ∀ h m : Nat, m < 60 →
    (r.localOffset = 3600 * h + 60 * m → r.offset = 3600 * h + 60 * m) ∧
    (r.localOffset = -(3600 * h + 60 * m) → 0 < h → r.offset = -(3600 * h) + 60 * m) ∧
    (r.localOffset = -(60 * m) → r.offset = -(60 * m))

/-- **A time 24:00:00 that is written is the start of the next day**, and an ordinary time is that time
of the day that is written. So a text never leaves 24:00:00. Stated for times that begin with hours,
minutes and seconds in two digits each.

upstream: lib/common/iso8601.c:crm_time_parse @ Pacemaker-2.1.11 (with `crm_time_parse_sec`) -/
def designWrittenTime (r : Read) : Prop :=
  0 ≤ r.seconds ∧ r.seconds < 86400 ∧
  (∀ rest, r.time = some ("24:00:00".toList ++ rest) → r.seconds = 0 ∧ r.dayAdded = true) ∧
  ∀ (h m s : Nat) rest, h < 24 → m < 60 → s < 60 → (∀ c ∈ rest.head?, ¬ c.isDigit) →
    r.time = some ((Spec.Date.twoDigits h ++ ":" ++ Spec.Date.twoDigits m ++ ":" ++
      Spec.Date.twoDigits s).toList ++ rest) →
    r.seconds = 3600 * h + 60 * m + s ∧ r.dayAdded = false

/-- The units of a duration as written: `M` is months before a `T` and minutes after one.

upstream: lib/common/iso8601.c:crm_time_parse_duration @ Pacemaker-2.1.11 -/
inductive DurationUnit where
  | years | months | weeks | days | hours | minutes | seconds
  deriving DecidableEq, Repr

/-- A duration read from a text that is accepted: the amounts with their units in the order of the
text, up to the first slash or white space (what follows is ignored), and the result.

upstream: lib/common/iso8601.c:crm_time_parse_duration @ Pacemaker-2.1.11 -/
structure ReadDuration where
  parts : List (Int × DurationUnit)
  result : Duration

/-- The sum of the amounts given for a unit.

upstream: lib/common/iso8601.c:crm_time_parse_duration @ Pacemaker-2.1.11 -/
def total (parts : List (Int × DurationUnit)) (u : DurationUnit) : Int :=
  ((parts.filter (·.2 = u)).map (·.1)).sum

/-- The last amount given for a unit, 0 without one.

upstream: lib/common/iso8601.c:crm_time_parse_duration @ Pacemaker-2.1.11 -/
def last (parts : List (Int × DurationUnit)) (u : DurationUnit) : Int :=
  ((parts.filter (·.2 = u)).map (·.1)).getLastD 0

/-- **Weeks count as days, and hours and minutes as seconds, and these add up; years and months are
kept apart, and the last amount of each counts** when a text gives one twice.

upstream: lib/common/iso8601.c:crm_time_parse_duration @ Pacemaker-2.1.11 -/
def designDuration (r : ReadDuration) : Prop :=
  r.result = {
    years := last r.parts .years
    months := last r.parts .months
    days := 7 * total r.parts .weeks + total r.parts .days
    seconds := 3600 * total r.parts .hours + 60 * total r.parts .minutes + total r.parts .seconds }

end PcmkVerif.Model.Date.Design
