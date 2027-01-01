-- SPDX-License-Identifier: GPL-2.0-or-later
import PcmkVerif.Model.Date.Calendar

/-!
# Dates and times: adding and comparing

The additions of `lib/common/iso8601.c` to a date/time, and the comparison of two. Upstream computes
in C `int`s and cuts years off at `INT_MAX`; these functions compute with integers, and
`pcmk-model` answers `unsupported` where an `int` would overflow.
-/

namespace PcmkVerif.Model.Date

/-- The largest C `int`, the last year that upstream can hold.

upstream: C library `INT_MAX` -/
def lastYear : Int := 2147483647

/-- Every year has days, so that the loops over years end.

upstream: none (for the termination of `normalizeUp` and `normalizeDown`) -/
theorem yearDays_pos (y : Int) : 0 < yearDays y := by unfold yearDays; split <;> decide

/-- Go to later years while day `day` is beyond the end of `year`; in the last year there is, stop
at its last day.

upstream: lib/common/iso8601.c:crm_time_add_days @ Pacemaker-2.1.11 (its first loop, where `day` is
`a_time->days + extra`) -/
def normalizeUp (year day : Int) : Int × Int :=
  if day > yearDays year then
    if year + 1 > lastYear then (year, yearDays year)
    else normalizeUp (year + 1) (day - yearDays year)
  else (year, day)
termination_by day.toNat
decreasing_by have := yearDays_pos year; omega

/-- Go to earlier years while day `day` is before the start of `year`; in year 1, stop at its
first day.

upstream: lib/common/iso8601.c:crm_time_add_days @ Pacemaker-2.1.11 (its second loop, where `day` is
`a_time->days + extra`, for a date/time and not a duration) -/
def normalizeDown (year day : Int) : Int × Int :=
  if day < 1 then
    if year - 1 < 1 then (year, 1)
    else normalizeDown (year - 1) (day + yearDays (year - 1))
  else (year, day)
termination_by (1 - day).toNat
decreasing_by have := yearDays_pos (year - 1); omega

/-- Add days.

upstream: lib/common/iso8601.c:crm_time_add_days @ Pacemaker-2.1.11 -/
def addDays (t : Time) (extra : Int) : Time :=
  let r :=
    if extra > 0 then normalizeUp t.year (t.day + extra)
    else if extra < 0 then normalizeDown t.year (t.day + extra)
    else (t.year, t.day)
  { t with year := r.1, day := r.2 }

/-- Add seconds. A sum of exactly a day stays 24:00:00 of the same day.

upstream: lib/common/iso8601.c:crm_time_add_seconds @ Pacemaker-2.1.11 -/
def addSeconds (t : Time) (extra : Int) : Time :=
  let days := extra.tdiv daySeconds
  let sum := t.seconds + extra.tmod daySeconds
  if sum > daySeconds then addDays { t with seconds := sum - daySeconds } (days + 1)
  else if sum < 0 then addDays { t with seconds := sum + daySeconds } (days - 1)
  else addDays { t with seconds := sum } days

/-- Add minutes.

upstream: lib/common/iso8601.c:crm_time_add_minutes @ Pacemaker-2.1.11 -/
def addMinutes (t : Time) (extra : Int) : Time := addSeconds t (extra * 60)

/-- Add hours.

upstream: lib/common/iso8601.c:crm_time_add_hours @ Pacemaker-2.1.11 -/
def addHours (t : Time) (extra : Int) : Time := addSeconds t (extra * hourSeconds)

/-- Add weeks.

upstream: lib/common/iso8601.c:crm_time_add_weeks @ Pacemaker-2.1.11 -/
def addWeeks (t : Time) (extra : Int) : Time := addDays t (extra * 7)

/-- Add years: the day of the year stays, whatever day of a month that is.

upstream: lib/common/iso8601.c:crm_time_add_years @ Pacemaker-2.1.11 -/
def addYears (t : Time) (extra : Int) : Time :=
  let year :=
    if extra > 0 ∧ t.year + extra > lastYear then lastYear
    else if extra < 0 ∧ t.year + extra < 1 then 1
    else t.year + extra
  { t with year := year }

/-- The year and month `extra` months after a month. Month 13, which `gregorian` gives for a day that
the year does not have, is followed by month 14: upstream starts a new year where it gets to 13 by
adding one.

upstream: lib/common/iso8601.c:crm_time_add_months @ Pacemaker-2.1.11 (its loops) -/
def shiftMonths (year : Int) (month : Nat) (extra : Int) : Int × Nat :=
  if month = 13 ∧ 0 ≤ extra then (year, month + extra.toNat)
  else
    let months := 12 * year + (month - 1 : Int) + extra
    (months.fdiv 12, (months.fmod 12).toNat + 1)

/-- Add months: the day of the month stays, or becomes the last one of a shorter month.

upstream: lib/common/iso8601.c:crm_time_add_months @ Pacemaker-2.1.11 -/
def addMonths (t : Time) (extra : Int) : Time :=
  let date := gregorian t.year t.day
  let target := shiftMonths t.year date.1 extra
  let day := min date.2 (monthDays target.2 target.1)
  { t with year := target.1, day := ordinalDay target.1 target.2 day }

/-- Add a duration: its years, then months, days and seconds.

upstream: lib/common/iso8601.c:crm_time_add @ Pacemaker-2.1.11 -/
def addDuration (t : Time) (d : Duration) : Time :=
  addSeconds (addDays (addMonths (addYears t d.years) d.months) d.days) d.seconds

/-- Subtract a duration: its years, then months (if it has any), days and seconds.

upstream: lib/common/iso8601.c:crm_time_subtract @ Pacemaker-2.1.11 -/
def subtractDuration (t : Time) (d : Duration) : Time :=
  let years := addYears t (-d.years)
  let months := if d.months ≠ 0 then addMonths years (-d.months) else years
  addSeconds (addDays months (-d.days)) (-d.seconds)

/-- The same time in UTC.

upstream: lib/common/iso8601.c:crm_get_utc_time @ Pacemaker-2.1.11 (for a date/time) -/
def toUtc (t : Time) : Time :=
  if t.offset = 0 then t else addSeconds { t with offset := 0 } (-t.offset)

/-- -1, 0 or 1 as `a` is less than, equal to or greater than `b`.

upstream: lib/common/iso8601.c:do_cmp_field @ Pacemaker-2.1.11 (for one member) -/
def sign (a b : Int) : Int := if a > b then 1 else if a < b then -1 else 0

/-- Compare two times in UTC: by year, then day, then seconds.

upstream: lib/common/iso8601.c:crm_time_compare @ Pacemaker-2.1.11 -/
def compareTimes (a b : Time) : Int :=
  let a := toUtc a
  let b := toUtc b
  if a.year ≠ b.year then sign a.year b.year
  else if a.day ≠ b.day then sign a.day b.day
  else sign a.seconds b.seconds

/-- Whether a date/time is sensible: a day that its year has, and seconds of a day (24:00:00 is
refused).

upstream: lib/common/iso8601.c:crm_time_check @ Pacemaker-2.1.11 -/
def isSensible (t : Time) : Bool :=
  0 < t.day && t.day ≤ yearDays t.year && 0 ≤ t.seconds && t.seconds < daySeconds

/-- The days of the years from 1 to `n`.

upstream: lib/common/iso8601.c:crm_time_get_seconds @ Pacemaker-2.1.11 (its loop) -/
def yearsStart : Nat → Int
  | 0 => 0
  | n + 1 => yearsStart n + yearDays (n + 1)

/-- The seconds of a date/time since the Unix epoch.

upstream: lib/common/iso8601.c:crm_time_get_seconds_since_epoch @ Pacemaker-2.1.11 (with
`crm_time_get_seconds` and `EPOCH_SECONDS`) -/
def sinceEpoch (t : Time) : Int :=
  let u := toUtc t
  daySeconds * yearsStart (u.year - 1).toNat + (if u.day > 0 then daySeconds * (u.day - 1) else 0)
    + u.seconds - 62135596800

end PcmkVerif.Model.Date
