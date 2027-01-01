-- SPDX-License-Identifier: GPL-2.0-or-later
import PcmkVerif.Model.Date
import PcmkVerif.Model.Rule.Types
import PcmkVerif.Model.Rule.Range

/-!
# Rules: conditions on the date and time

The evaluation of a `date_expression` (`lib/common/rules.c`), when its result changes next, and the
re-check that the scheduler asks for. Attributes are texts, lists of characters, `none` where they are
missing. As in `PcmkVerif.Model.Date.Arith` the additions compute with integers, and `pcmk-model`
answers `unsupported` where a C `int` would overflow.
-/

namespace PcmkVerif.Model.Rule

open PcmkVerif.Model.Date

/-- An attribute of an XML element: its text, if it is there.

upstream: lib/common/nvpair.c:crm_element_value @ Pacemaker-2.1.11 (its result) -/
abbrev Attr := Option (List Char)

/-- The element `duration`.

upstream: lib/common/rules.c:pcmk__unpack_duration @ Pacemaker-2.1.11 (the attributes it reads) -/
structure DurationElement where
  years : Attr := none
  months : Attr := none
  weeks : Attr := none
  days : Attr := none
  hours : Attr := none
  minutes : Attr := none
  seconds : Attr := none

/-- The element `date_spec`.

upstream: lib/common/rules.c:pcmk__evaluate_date_spec @ Pacemaker-2.1.11 (the attributes it reads) -/
structure DateSpecElement where
  years : Attr := none
  months : Attr := none
  monthdays : Attr := none
  hours : Attr := none
  minutes : Attr := none
  seconds : Attr := none
  yeardays : Attr := none
  weekyears : Attr := none
  weeks : Attr := none
  weekdays : Attr := none
  moon : Attr := none

/-- The element `date_expression`, with its first `duration` and its first `date_spec`.

upstream: lib/common/rules.c:pcmk__evaluate_date_expression @ Pacemaker-2.1.11 (what it reads) -/
structure DateExpression where
  operation : Attr := none
  start : Attr := none
  stop : Attr := none
  duration : Option DurationElement := none
  dateSpec : Option DateSpecElement := none

/-! ## The time of the next change -/

/-- Keep the earlier of two times; anything is earlier than none.

upstream: lib/common/iso8601.c:pcmk__set_time_if_earlier @ Pacemaker-2.1.11 -/
def setIfEarlier (held : Option Time) (t : Time) : Option Time :=
  match held with
  | none => some t
  | some h => if compareTimes t h < 0 then some t else some h

/-- The re-check that is asked for, in seconds since the epoch, 0 for none: `change` if it is later than
`now` and earlier than what was asked for before.

upstream: lib/pengine/utils.c:pe__update_recheck_time @ Pacemaker-2.1.11 -/
def updateRecheck (now change before : Int) : Int :=
  if change > now ∧ (before = 0 ∨ before > change) then change else before

/-- The re-check after conditions were evaluated that gave `next` as the time of the next change.

upstream: lib/pengine/utils.c:pe__unpack_dataset_nvpairs @ Pacemaker-2.1.11 (and likewise
`pcmk__unpack_location` and `evaluate_lifetime`) -/
def recheckAfter (now : Time) (next : Option Time) (before : Int) : Int :=
  match next with
  | none => before
  | some t => updateRecheck (sinceEpoch now) (sinceEpoch t) before

/-! ## Before, after and between -/

/-- Read a date/time attribute; `none` if it is missing or refused.

upstream: lib/common/nvpair.c:pcmk__xe_get_datetime @ Pacemaker-2.1.11 -/
def readTime (clock : Int) (a : Attr) : Option Time := a.bind (parseDate clock)

/-- The amount that an attribute of a duration adds: 0 if it is missing or refused.

upstream: lib/common/iso8601.c:pcmk__add_time_from_xml @ Pacemaker-2.1.11 (what it reads) -/
def readAmount : Attr → Int
  | none => 0
  | some text =>
    match scanLL text with
    | .ok n => if -2147483648 ≤ n ∧ n ≤ 2147483647 then n else 0
    | _ => 0

/-- Add an amount of a unit, unless it is 0.

upstream: lib/common/iso8601.c:pcmk__add_time_from_xml @ Pacemaker-2.1.11 -/
def addAmount (add : Time → Int → Time) (t : Time) (n : Int) : Time := if n = 0 then t else add t n

/-- The end of a duration that begins at `start`.

upstream: lib/common/rules.c:pcmk__unpack_duration @ Pacemaker-2.1.11 -/
def unpackDuration (d : DurationElement) (start : Time) : Time :=
  let t := addAmount addYears start (readAmount d.years)
  let t := addAmount addMonths t (readAmount d.months)
  let t := addAmount addWeeks t (readAmount d.weeks)
  let t := addAmount addDays t (readAmount d.days)
  let t := addAmount addHours t (readAmount d.hours)
  let t := addAmount addMinutes t (readAmount d.minutes)
  addAmount addSeconds t (readAmount d.seconds)

/-- Evaluate `in_range`, given what its start and end were read as: what it comes to, and the time of
the next change.

upstream: lib/common/rules.c:evaluate_in_range @ Pacemaker-2.1.11 -/
def evaluateInRange (start stop : Option Time) (duration : Option DurationElement) (now : Time)
    (next : Option Time) : Outcome × Option Time :=
  if start = none ∧ stop = none then (.undetermined, next)
  else
    let last := match stop, start, duration with
      | some e, _, _ => some e
      | none, some s, some d => some (unpackDuration d s)
      | _, _, _ => none
    let upToEnd : Outcome × Option Time := match last with
      | none => (.within, next)
      | some e => if compareTimes now e > 0 then (.after, next) else (.within, setIfEarlier next (addSeconds e 1))
    match start with
    | none => upToEnd
    | some s => if compareTimes now s < 0 then (.before, setIfEarlier next s) else upToEnd

/-- Evaluate `gt`, given what its start was read as.

upstream: lib/common/rules.c:evaluate_gt @ Pacemaker-2.1.11 -/
def evaluateGt (start : Option Time) (now : Time) (next : Option Time) : Outcome × Option Time :=
  match start with
  | none => (.undetermined, next)
  | some s => if compareTimes now s > 0 then (.within, next) else (.before, setIfEarlier next (addSeconds s 1))

/-- Evaluate `lt`, given what its end was read as.

upstream: lib/common/rules.c:evaluate_lt @ Pacemaker-2.1.11 -/
def evaluateLt (stop : Option Time) (now : Time) (next : Option Time) : Outcome × Option Time :=
  match stop with
  | none => (.undetermined, next)
  | some e => if compareTimes now e < 0 then (.within, setIfEarlier next e) else (.after, next)

/-! ## Date specifications -/

/-- The phase of the moon, from 0 to 7.

upstream: lib/common/rules.c:phase_of_the_moon @ Pacemaker-2.1.11 -/
def moonPhase (year day : Int) : Int :=
  let golden := year.tmod 19 + 1
  let epact := (11 * golden + 18).tmod 30
  let epact := if (epact = 25 ∧ golden > 11) ∨ epact = 24 then epact + 1 else epact
  ((((day + epact) * 6 + 11).tmod 177).tdiv 22).tmod 8

/-- Check a value against the range of an attribute. One that is missing or refused passes.

upstream: lib/common/rules.c:check_range @ Pacemaker-2.1.11 -/
def checkRange (range : Attr) (value : Int) : Outcome :=
  match range.bind readRange with
  | none => .ok
  | some (low, high) =>
    if low ≠ noLimit ∧ value < low then .before
    else if high ≠ noLimit ∧ value > high then .after
    else .ok

/-- The ranges of a date specification with the values that the current time has for them, in the order
in which they are checked.

upstream: lib/common/rules.c:pcmk__evaluate_date_spec @ Pacemaker-2.1.11 (its `ranges`) -/
def specChecks (s : DateSpecElement) (now : Time) : List (Attr × Int) :=
  let date := gregorian now.year now.day
  let week := isoWeek now.year now.day
  [(s.years, now.year), (s.months, date.1), (s.monthdays, date.2),
   (s.hours, now.seconds.tdiv hourSeconds), (s.minutes, (now.seconds.tmod hourSeconds).tdiv 60),
   (s.seconds, now.seconds.tmod 60), (s.yeardays, now.day), (s.weekyears, week.1),
   (s.weeks, week.2.1), (s.weekdays, week.2.2), (s.moon, moonPhase now.year now.day)]

/-- The first check that does not pass decides.

upstream: lib/common/rules.c:pcmk__evaluate_date_spec @ Pacemaker-2.1.11 (its loop) -/
def firstFailure : List (Attr × Int) → Outcome
  | [] => .ok
  | (range, value) :: rest =>
    match checkRange range value with
    | .ok => firstFailure rest
    | failed => failed

/-- Evaluate a date specification.

upstream: lib/common/rules.c:pcmk__evaluate_date_spec @ Pacemaker-2.1.11 -/
def evaluateDateSpec (s : DateSpecElement) (now : Time) : Outcome := firstFailure (specChecks s now)

/-! ## The expression -/

/-- Evaluate a `date_expression` on a node whose clock is `clock` seconds ahead of UTC: what it comes to,
and the time of the next change, of which `next` is what other conditions gave.

upstream: lib/common/rules.c:pcmk__evaluate_date_expression @ Pacemaker-2.1.11 -/
def evaluateDateExpression (clock : Int) (e : DateExpression) (now : Time) (next : Option Time) :
    Outcome × Option Time :=
  let is (op : Attr) (name : String) : Bool := op.any (strEqCasei · name.toList)
  if e.operation = none ∨ is e.operation "in_range" then
    evaluateInRange (readTime clock e.start) (readTime clock e.stop) e.duration now next
  else if is e.operation "date_spec" then
    match e.dateSpec with
    | none => (.undetermined, next)
    | some s => (evaluateDateSpec s now, next)
  else if is e.operation "gt" then evaluateGt (readTime clock e.start) now next
  else if is e.operation "lt" then evaluateLt (readTime clock e.stop) now next
  else (.undetermined, next)

/-- Whether the condition passes, for the rule that it is in.

upstream: lib/common/rules.c:pcmk__evaluate_condition @ Pacemaker-2.1.11 (for a date/time) -/
def Outcome.passes (o : Outcome) : Bool := o = .ok || o = .within

end PcmkVerif.Model.Rule
