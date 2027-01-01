-- SPDX-License-Identifier: GPL-2.0-or-later
import PcmkVerif.Model.Date
import PcmkVerif.Model.Rule.Range

/-!
# Rules: reading an interval
-/

namespace PcmkVerif.Model.Rule

open PcmkVerif.Model.Date

/-- The largest C `unsigned int`.

upstream: C library `UINT_MAX` -/
def uintMax : Int := 4294967295

/-- The microseconds of the unit that begins a text, `none` if it begins with none.

upstream: lib/common/strings.c:crm_get_msec @ Pacemaker-2.1.11 (its comparisons of `units`) -/
def unitMicroseconds (text : List Char) : Option Int :=
  match text.map Char.toLower with
  | [] => some 1000000
  | 's' :: _ => some 1000000
  | 'm' :: 's' :: _ => some 1000
  | 'u' :: 's' :: _ => some 1
  | 'm' :: _ => some 60000000
  | 'h' :: _ => some 3600000000
  | _ => none

/-- What follows the number of a timeout: further digits and dots, and white space, are skipped.

upstream: lib/common/strings.c:crm_get_msec @ Pacemaker-2.1.11 (its `units`) -/
def timeoutUnit (text : List Char) : List Char :=
  ((afterInteger text).dropWhile fun c => c.isDigit || c = '.').dropWhile isCSpace

/-- Read a number with a unit as milliseconds, which may be more than an interval can be; `none` if it is refused.

upstream: lib/common/strings.c:crm_get_msec @ Pacemaker-2.1.11 (without its limit `LLONG_MAX`, which is beyond
that of an interval) -/
def readTimeout (text : List Char) : Option Int :=
  let amount : Option Int := match scanLL text with
    | .ok n => if n < 0 then none else some n
    | .einval => none
    | .erange => if (splitSign (text.dropWhile isCSpace)).1 then none else some llongMax
  amount.bind fun n => (unitMicroseconds (timeoutUnit text)).map fun us => n * us / 1000

/-- The seconds of a duration as the code counts them: those of a date/time with its numbers, so that a year and
a day are counted from 1, and 30 days for each month.

upstream: lib/common/iso8601.c:crm_time_get_seconds @ Pacemaker-2.1.11 (for a duration) -/
def durationSeconds (d : Duration) : Int :=
  daySeconds * yearsStart (d.years - 1).toNat + (if d.months > 0 then daySeconds * 30 * d.months else 0)
    + (if d.days > 0 then daySeconds * (d.days - 1) else 0) + d.seconds

/-- Read an interval as milliseconds, `none` if it is refused; one that is missing is 0.

upstream: lib/common/strings.c:pcmk_parse_interval_spec @ Pacemaker-2.1.11 -/
def readInterval : Option (List Char) → Option Int
  | none => some 0
  | some text =>
    let milliseconds : Option Int :=
      if text.head? = some 'P' then
        (parseDuration text).map fun d => min (durationSeconds d) (uintMax / 1000) * 1000
      else readTimeout text
    milliseconds.bind fun ms => if ms < 0 then none else some (min ms uintMax)

end PcmkVerif.Model.Rule
