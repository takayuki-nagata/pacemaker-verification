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
    rule_evaluate {"rules": [C], "input": I, "clock": int, "next": T|null}
                                       -> {"passes": bool, "next": T|null}
    rule_blocks   {"blocks": [B], "wanted": string|null, "first": string|null, "overwrite": bool, "table": object,
                   "input": I, "clock": int, "next": T|null}  -> {"table": object, "next": T|null}
    rule_submatches {"text": string, "id": string|null, "submatches": [[int, int]]}  -> string
    rule_interval {"text": string|null}              -> int | null
    rule_version  {"a": string, "b": string}         -> -1 | 0 | 1 | null

where `T` and `clock` are as in `PcmkVerif.Cli.Date`, and `E` is `{"operation", "start", "end",
"duration", "date_spec"}`. The first three are attributes, a string or `null`; the others are `null` or
objects whose members are attributes: `years`, `months`, `weeks`, `days`, `hours`, `minutes` and
`seconds` of a duration, and `years`, `months`, `monthdays`, `hours`, `minutes`, `seconds`, `yeardays`,
`weekyears`, `weeks`, `weekdays` and `moon` of a date specification. Outcomes are `"ok"`, `"within"`,
`"before"`, `"after"` and `"undetermined"`. `next` is the time of the next change, before and after;
`recheck_by` and the answer of `rule_recheck` are seconds since the epoch, 0 for none.

`C` is a condition, an object with one member: `"rule"`, an object with the attribute `combine` and the list
`conditions`; `"expression"`, with the attributes `attribute`, `operation`, `type`, `value-source` and `value`;
`"date_expression"`, which is an `E`; `"rsc_expression"`, with `class`, `provider` and `type`;
`"op_expression"`, with `name` and `interval`; or `"other"`, the name of an element of no known kind. `rules` are
of the first kind. `I` is `{"now", "class", "provider", "type", "name", "interval", "node", "params", "meta",
"id", "submatches"}`: a `T`, four attributes, milliseconds, three objects of texts, an attribute, and pairs of the
start and the end of a submatch in `id`, the whole match first. An interval is in milliseconds, `null` if it is
refused. The answer of `rule_version` is `null` if the comparison never ends.

`B` is a block of names and values, `{"element", "id", "score", "rules", "pairs"}`: the name of the element, two
attributes, conditions of the first kind, and pairs of attributes, a name and a value. `wanted` is the element that is
asked for, `first` the ID of the block to be evaluated first; `table` has the value of each name, before and after.

`unsupported`: what is so for dates (`PcmkVerif.Cli.Date`): a text that is not ASCII without NUL, a
start or an end, if it is looked at, that is a time without a date or has a number of 2147483647 or more,
and a duration, if it is looked at, whose amounts overflow a C `int`. Of `rule_evaluate` and `rule_blocks` also, be
it looked at or not: such an expression anywhere in a rule; an `expression` whose comparison never ends, or compares
as numbers a text that is hexadecimal or one with more than 15 digits or an exponent beyond 250; rules more than 8
deep in each other; and a name in `node`, `params`, `meta` or `table` that is not ASCII. A submatch outside the ID. An
interval that is a duration of more than 9999 years.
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

/-- Whether the model covers the evaluation of a `date_expression`. -/
def requireExpression (clock : Int) (e : DateExpression) : Handler Unit := do
  let is (name : String) : Bool := isNamed e.operation name
  let inRange := e.operation = none || is "in_range"
  if inRange || is "gt" then requireDate e.start "start"
  if inRange || is "lt" then requireDate e.stop "end"
  if let (true, some s, none, some d) := (inRange, readTime clock e.start, readTime clock e.stop, e.duration) then
    requireDuration d s

def clockArg (j : Json) : Handler Int := do
  let clock ← intArg j "clock"
  requireSupported (clock.natAbs < 86400) "clock: a day or more from UTC"
  pure clock

/-- Whether the exact numbers of the model compare as doubles do. -/
def requireNumber (text : List Char) : Handler Unit := do
  let unsigned := (PcmkVerif.Model.splitSign (text.dropWhile PcmkVerif.Model.isCSpace)).2
  requireSupported ((unsigned.take 2).map Char.toLower ≠ ['0', 'x']) "a hexadecimal number"
  requireSupported (scanNumber text).Plain "a number with too many digits or too large an exponent"

def requireAttribute (e : AttributeExpression) (input : RuleInput) : Handler Unit := do
  requireSupported (evaluateAttribute e input).isSome "a comparison of versions that never ends"
  if let (some name, some op) := (e.name, readOperation e.operation) then
    if let (some actual, some reference) := (actualValue name input, referenceValue e.value e.valueSource input) then
      if readType e.type op actual reference = .number then
        requireNumber actual
        requireNumber reference

def requireInterval (a : Attr) : Handler Unit := do
  if let some d := a.bind parseDuration then
    requireSupported (d.years ≤ 9999) "a duration of too many years"

def arrayArg (j : Json) (k : String) : Handler (List Json) := do
  match ← field j k with
  | .arr a => pure a.toList
  | _ => throw (.error s!"{k}: list expected")

/-- A condition, of which everything is supported. `depth` is a bound of how deep rules are in each other. -/
def conditionOf (clock : Int) (input : RuleInput) (depth : Nat) (j : Json) : Handler Condition := do
  let member (k : String) : Option Json := (j.getObjVal? k).toOption
  if let some r := member "rule" then
    match depth with
    | 0 => throw (.unsupported "rules too deep in each other")
    | depth + 1 =>
      return .rule (← attrArg r "combine")
        (← (← arrayArg r "conditions").mapM (conditionOf clock input depth))
  else if let some e := member "expression" then
    let e : AttributeExpression := {
      name := ← attrArg e "attribute", operation := ← attrArg e "operation", type := ← attrArg e "type",
      valueSource := ← attrArg e "value-source", value := ← attrArg e "value" }
    requireAttribute e input
    return .nodeAttribute e
  else if (member "date_expression").isSome then
    let e ← expressionArg j "date_expression"
    requireExpression clock e
    return .date e
  else if let some e := member "rsc_expression" then
    return .resource { standard := ← attrArg e "class", provider := ← attrArg e "provider",
                       type := ← attrArg e "type" }
  else if let some e := member "op_expression" then
    let e : OperationExpression := { name := ← attrArg e "name", interval := ← attrArg e "interval" }
    requireInterval e.interval
    return .operation e
  else
    let name ← textArg j "other"
    if ["rule", "expression", "date_expression", "rsc_expression", "op_expression"].any (·.toList = name) then
      throw (.error "other: the name of an element of a known kind")
    return .other

/-- A table of texts. -/
def entriesArg (j : Json) (k : String) : Handler Table := do
  match ← field j k with
  | .obj members =>
    members.toList.mapM fun (name, _) => do
      requireSupported (name.toList.all fun c => c.toNat ≠ 0 && c.toNat < 128) s!"{k}: a name that is not ASCII"
      return (name.toList, ← textArg (.obj members) name)
  | _ => throw (.error s!"{k}: object expected")

/-- A table of texts, as a function of the name. -/
def tableArg (j : Json) (k : String) : Handler (List Char → Option (List Char)) := do
  let entries ← entriesArg j k
  return fun name => entries.lookup name

/-- The submatches of a pattern in an ID. -/
def submatchesArg (j : Json) (id : Attr) : Handler (List (Int × Int)) := do
  (← arrayArg j "submatches").mapM fun pair => do
    match pair with
    | .arr #[a, b] =>
      match a.getInt?, b.getInt? with
      | .ok a, .ok b =>
        requireSupported (-1 ≤ a && -1 ≤ b && a.toNat ≤ (id.getD []).length && b.toNat ≤ (id.getD []).length)
          "a submatch outside the ID"
        pure (a, b)
      | _, _ => throw (.error "submatches: integers expected")
    | _ => throw (.error "submatches: pairs expected")

def inputArg (j : Json) (k : String) : Handler RuleInput := do
  let i ← field j k
  let interval ← match (← field i "interval").getInt? with
    | .ok n => pure n
    | .error _ => throw (.error "interval: integer expected")
  requireSupported (0 ≤ interval && interval ≤ uintMax) "interval: outside the range of a C unsigned int"
  let id ← attrArg i "id"
  pure { now := ← timeArg i "now", standard := ← attrArg i "class", provider := ← attrArg i "provider",
         agent := ← attrArg i "type", operationName := ← attrArg i "name", interval,
         nodeAttributes := ← tableArg i "node", parameters := ← tableArg i "params",
         metaAttributes := ← tableArg i "meta", id, submatches := ← submatchesArg i id }

/-- Conditions that are rules. -/
def rulesArg (clock : Int) (input : RuleInput) (j : Json) : Handler (List Condition) := do
  let rules ← (← arrayArg j "rules").mapM (conditionOf clock input 8)
  unless rules.all (· matches .rule _ _) do throw (.error "rules: rules expected")
  pure rules

/-- A block of names and values. -/
def blockOf (clock : Int) (input : RuleInput) (j : Json) : Handler Block := do
  let pairs ← (← arrayArg j "pairs").mapM fun pair => do
    match pair with
    | .arr #[name, value] =>
      let pair := Json.mkObj [("name", name), ("value", value)]
      pure (← attrArg pair "name", ← attrArg pair "value")
    | _ => throw (.error "pairs: pairs expected")
  pure { element := ← textArg j "element", id := ← attrArg j "id", score := ← attrArg j "score",
         rules := ← rulesArg clock input j, pairs }

/-- Run one operation on rules on its input. -/
def ruleOp (op : String) (input : Json) : Handler Json := do
  match op with
  | "rule_date" =>
    let e ← expressionArg input "expression"
    let now ← timeArg input "now"
    let clock ← clockArg input
    let next ← nullableArg input "next" fun _ => timeArg input "next"
    requireExpression clock e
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
  | "rule_evaluate" =>
    let clock ← clockArg input
    let i ← inputArg input "input"
    let next ← nullableArg input "next" fun _ => timeArg input "next"
    let rules ← rulesArg clock i input
    match evaluateRules clock i rules next with
    | none => throw (.unsupported "an evaluation that never ends")
    | some (passes, next) => pure (Json.mkObj [("passes", Json.bool passes), ("next", next.elim .null timeJson)])
  | "rule_blocks" =>
    let clock ← clockArg input
    let i ← inputArg input "input"
    let next ← nullableArg input "next" fun _ => timeArg input "next"
    let blocks ← (← arrayArg input "blocks").mapM (blockOf clock i)
    let overwrite ← match (← field input "overwrite").getBool? with
      | .ok b => pure b
      | .error _ => throw (.error "overwrite: a truth value expected")
    let held := (← entriesArg input "table", next)
    match evaluateBlocks clock i (← attrArg input "wanted") (← attrArg input "first") overwrite blocks held with
    | none => throw (.unsupported "an evaluation that never ends")
    | some (table, next) =>
      let members := table.map fun (name, value) => (String.ofList name, Json.str (String.ofList value))
      pure (Json.mkObj [("table", Json.mkObj members), ("next", next.elim .null timeJson)])
  | "rule_submatches" =>
    let id ← attrArg input "id"
    pure (Json.str (String.ofList (replaceSubmatches (← textArg input "text") id (← submatchesArg input id))))
  | "rule_interval" =>
    let text ← attrArg input "text"
    requireInterval text
    pure ((readInterval text).elim .null (Json.num ·))
  | "rule_version" =>
    pure ((compareRests (← textArg input "a") (← textArg input "b")).elim .null (Json.num ·))
  | _ => throw (.unsupported s!"unknown operation: {op}")

end PcmkVerif.Cli
