-- SPDX-License-Identifier: GPL-2.0-or-later
import PcmkVerif.Model.Date.Types

/-!
# Dates and times: the calendar

Leap years, months and ISO weeks, as `lib/common/iso8601.c` computes them. Years are C `int`s
upstream; the remainders and quotients are C's, which round towards zero.
-/

namespace PcmkVerif.Model.Date

/-- Whether a year has a 29 February.

upstream: lib/common/iso8601.c:crm_time_leapyear @ Pacemaker-2.1.11 -/
def leapYear (year : Int) : Bool :=
  year.tmod 4 = 0 && !(year.tmod 100 = 0 && year.tmod 400 ≠ 0)

/-- The number of days of a year.

upstream: lib/common/iso8601.c:year_days @ Pacemaker-2.1.11 (and the macro `ydays`) -/
def yearDays (year : Int) : Int := if leapYear year then 366 else 365

/-- The number of days of a month, 0 for an invalid month or a year before 1.

upstream: lib/common/iso8601.c:crm_time_days_in_month @ Pacemaker-2.1.11 (and `month_days`) -/
def monthDays (month : Nat) (year : Int) : Int :=
  if year < 1 then 0 else
  match month with
  | 1 | 3 | 5 | 7 | 8 | 10 | 12 => 31
  | 4 | 6 | 9 | 11 => 30
  | 2 => if leapYear year then 29 else 28
  | _ => 0

/-- The sum of the days of the first `n` months of a year.

upstream: lib/common/iso8601.c:get_ordinal_days @ Pacemaker-2.1.11 (its loop) -/
def monthStart (year : Int) : Nat → Int
  | 0 => 0
  | n + 1 => monthStart year n + monthDays (n + 1) year

/-- The day of the year of a date, 0 if the arguments are refused (`CRM_CHECK`).

upstream: lib/common/iso8601.c:get_ordinal_days @ Pacemaker-2.1.11 -/
def ordinalDay (year : Int) (month : Nat) (day : Int) : Int :=
  if 0 < year ∧ 1 ≤ month ∧ month ≤ 12 ∧ 1 ≤ day ∧ day ≤ 31 then
    day + monthStart year (month - 1)
  else 0

/-- Take whole months off `days`, from `month` on, until it is in the month; month 13 when it is in
none of the `left` ones.

upstream: lib/common/iso8601.c:crm_time_get_gregorian @ Pacemaker-2.1.11 (its loop) -/
def splitMonths (year : Int) : (left month : Nat) → (days : Int) → Nat × Int
  | 0, month, days => (month, days)
  | left + 1, month, days =>
    if days ≤ 0 then (month, days)
    else if days ≤ monthDays month year then (month, days)
    else splitMonths year left (month + 1) (days - monthDays month year)

/-- The month and day of the month of a day of the year. (Month 13 for a day the year does not
have. For year 0, which no date has, upstream leaves the day as it is.)

upstream: lib/common/iso8601.c:crm_time_get_gregorian @ Pacemaker-2.1.11 -/
def gregorian (year day : Int) : Nat × Int :=
  if year = 0 then (0, day) else splitMonths year 12 1 day

/-- The weekday of 1 January, from 1 for Monday to 7 for Sunday.

upstream: lib/common/iso8601.c:crm_time_january1_weekday @ Pacemaker-2.1.11 -/
def january1Weekday (year : Int) : Int :=
  let yy := (year - 1).tmod 100
  let c := (year - 1) - yy
  let g := yy + yy.tdiv 4
  1 + ((((c.tdiv 100).tmod 4) * 5) + g).tmod 7

/-- The number of ISO weeks of a year.

upstream: lib/common/iso8601.c:crm_time_weeks_in_year @ Pacemaker-2.1.11 -/
def weeksInYear (year : Int) : Int :=
  if january1Weekday year = 4 ∨ january1Weekday (year + 1) = 5 then 53 else 52

/-- The ISO year, week and weekday of a day of the year (from 1; upstream refuses others).

upstream: lib/common/iso8601.c:crm_time_get_isoweek @ Pacemaker-2.1.11 -/
def isoWeek (year day : Int) : Int × Int × Int :=
  let jan1 := january1Weekday year
  let weekday := 1 + (day + jan1 - 2).tmod 7
  if day ≤ 8 - jan1 ∧ jan1 > 4 then (year - 1, weeksInYear (year - 1), weekday)
  else if yearDays year - day < 4 - weekday then (year + 1, 1, weekday)
  else
    let week := (day + (7 - weekday) + (jan1 - 1)).tdiv 7
    (year, if jan1 > 4 then week - 1 else week, weekday)

end PcmkVerif.Model.Date
