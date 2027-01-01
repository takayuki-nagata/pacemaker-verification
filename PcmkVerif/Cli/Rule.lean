-- SPDX-License-Identifier: GPL-2.0-or-later
import PcmkVerif.Cli.Date
import PcmkVerif.Model.Rule

/-!
# `pcmk-model`: the requests of rules

Operations (`PcmkVerif.Model.Rule`):

    rule_date     {"expression": E, "now": T, "clock": int, "next": T|null}
                                       -> {"outcome": string, "next": T|null}
    rule_range    {"text": string}     -> {"low": int, "high": int} | null
    rule_recheck  {"now": T, "next": T|null, "recheck_by": int}  -> int

where `T` and `clock` are as in `PcmkVerif.Cli.Date`, and `E` is `{"operation", "start", "end",
"duration", "date_spec"}`. The first three are attributes, a string or `null`; the others are `null` or
objects whose members are attributes: `years`, `months`, `weeks`, `days`, `hours`, `minutes` and
`seconds` of a duration, and `years`, `months`, `monthdays`, `hours`, `minutes`, `seconds`, `yeardays`,
`weekyears`, `weeks`, `weekdays` and `moon` of a date specification. Outcomes are `"ok"`, `"within"`,
`"before"`, `"after"` and `"undetermined"`. `next` is the time of the next change, before and after;
`recheck_by` and the answer of `rule_recheck` are seconds since the epoch, 0 for none.

`unsupported`: what is so for dates (`PcmkVerif.Cli.Date`): a text that is not ASCII without NUL, a
start or an end, if it is looked at, that is a time without a date or has a number of 2147483647 or more,
and a duration, if it is looked at, whose amounts overflow a C `int`.
-/

namespace PcmkVerif.Cli

open Lean (Json)
open PcmkVerif.Model.Date
open PcmkVerif.Model.Rule

/-- An attribute: a text or `null`. -/
def attrArg (j : Json) (k : String) : Handler Attr := return (← strArg j k).map String.toList

/-- An object, or `none` for `null`. -/
def nullableArg {α : Type} (j : Json) (k : String) (read : Json → Handler α) : Handler (Option α) := do
  match ← field j k with
  | .null => pure none
  | e => some <$> read e

def durationElement (j : Json) : Handler DurationElement := do
  let a := attrArg j
  pure { years := ← a "years", months := ← a "months", weeks := ← a "weeks", days := ← a "days",
         hours := ← a "hours", minutes := ← a "minutes", seconds := ← a "seconds" }

def dateSpecElement (j : Json) : Handler DateSpecElement := do
  let a := attrArg j
  pure { years := ← a "years", months := ← a "months", monthdays := ← a "monthdays", hours := ← a "hours",
         minutes := ← a "minutes", seconds := ← a "seconds", yeardays := ← a "yeardays",
         weekyears := ← a "weekyears", weeks := ← a "weeks", weekdays := ← a "weekdays", moon := ← a "moon" }

def expressionArg (j : Json) (k : String) : Handler DateExpression := do
  let e ← field j k
  pure { operation := ← attrArg e "operation", start := ← attrArg e "start", stop := ← attrArg e "end",
         duration := ← nullableArg e "duration" durationElement,
         dateSpec := ← nullableArg e "date_spec" dateSpecElement }

/-- Whether the model of dates covers an attribute that holds one. -/
def requireDate (a : Attr) (k : String) : Handler Unit := do
  if let some text := a then
    requireSupported (!isTimeOnly text) s!"{k}: a time without a date"
    requireSupported (numbersFit text) s!"{k}: a number beyond a C int"

/-- Add the amounts of a duration one after the other, to see whether each addition is supported. -/
def requireDuration (d : DurationElement) (start : Time) : Handler Unit := do
  let mut t := start
  for (unit, a) in [("years", d.years), ("months", d.months), ("weeks", d.weeks), ("days", d.days),
      ("hours", d.hours), ("minutes", d.minutes), ("seconds", d.seconds)] do
    let n := readAmount a
    if n ≠ 0 then
      requireSupported (unit ≠ "months" || monthsFit t.year n) "a year beyond a C int"
      t ← addOp t unit n

/-- Run one operation on rules on its input. -/
def ruleOp (op : String) (input : Json) : Handler Json := do
  match op with
  | "rule_date" =>
    let e ← expressionArg input "expression"
    let now ← timeArg input "now"
    let clock ← intArg input "clock"
    requireSupported (clock.natAbs < 86400) "clock: a day or more from UTC"
    let next ← nullableArg input "next" fun _ => timeArg input "next"
    let is (name : String) : Bool := e.operation.any (PcmkVerif.Model.strEqCasei · name.toList)
    let inRange := e.operation = none || is "in_range"
    if inRange || is "gt" then requireDate e.start "start"
    if inRange || is "lt" then requireDate e.stop "end"
    if let (true, some s, none, some d) := (inRange, readTime clock e.start, readTime clock e.stop, e.duration) then
      requireDuration d s
    let (outcome, next) := evaluateDateExpression clock e now next
    let name := match outcome with
      | .ok => "ok" | .within => "within" | .before => "before" | .after => "after"
      | .undetermined => "undetermined"
    pure (Json.mkObj [("outcome", Json.str name), ("next", next.elim .null timeJson)])
  | "rule_range" =>
    pure ((readRange (← textArg input "text")).elim .null fun r =>
      Json.mkObj [("low", Json.num r.1), ("high", Json.num r.2)])
  | "rule_recheck" =>
    let now ← timeArg input "now"
    let next ← nullableArg input "next" fun _ => timeArg input "next"
    pure (Json.num (recheckAfter now next (← intArg input "recheck_by")))
  | _ => throw (.unsupported s!"unknown operation: {op}")

end PcmkVerif.Cli
