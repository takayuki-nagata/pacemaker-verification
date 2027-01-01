-- SPDX-License-Identifier: GPL-2.0-or-later
import PcmkVerif.Model.Rule.Compare
import PcmkVerif.Model.Rule.DateExpr
import PcmkVerif.Model.Rule.Interval

/-!
# Rules: the conditions and how they are combined

The evaluation of whole rules (`pcmk_evaluate_rule`). A rule is a tree here: that `id-ref` refers to another
element is not modeled. An evaluation is `none` where the C code never comes to an end.
-/

namespace PcmkVerif.Model.Rule

open PcmkVerif.Model.Date

/-! ## The data -/

/-- The element `expression`; `name` is its `attribute`.

upstream: lib/common/rules.c:pcmk__evaluate_attr_expression @ Pacemaker-2.1.11 (the attributes it reads) -/
structure AttributeExpression where
  name : Attr := none
  operation : Attr := none
  type : Attr := none
  valueSource : Attr := none
  value : Attr := none

/-- The element `rsc_expression`; `standard` is its `class`.

upstream: lib/common/rules.c:pcmk__evaluate_rsc_expression @ Pacemaker-2.1.11 (the attributes it reads) -/
structure ResourceExpression where
  standard : Attr := none
  provider : Attr := none
  type : Attr := none

/-- The element `op_expression`.

upstream: lib/common/rules.c:pcmk__evaluate_op_expression @ Pacemaker-2.1.11 (the attributes it reads) -/
structure OperationExpression where
  name : Attr := none
  interval : Attr := none

/-- A condition of a rule: `other` is an element of no known kind, and `combine` the attribute `boolean-op`.

upstream: lib/common/rules.c:pcmk__condition_type @ Pacemaker-2.1.11 -/
inductive Condition where
  | rule (combine : Attr) (conditions : List Condition)
  | nodeAttribute (e : AttributeExpression)
  | date (e : DateExpression)
  | resource (e : ResourceExpression)
  | operation (e : OperationExpression)
  | other

/-- What rules are evaluated with. `submatches` are the starts and ends of what a pattern matched of `id`, the
whole first; a start below 0 is that of a submatch that took no part. The tables are functions of the name.

upstream: include/crm/common/rules.h:pcmk_rule_input_t @ Pacemaker-2.1.11 -/
structure RuleInput where
  now : Time
  standard : Attr := none
  provider : Attr := none
  agent : Attr := none
  operationName : Attr := none
  interval : Int := 0
  nodeAttributes : List Char → Option (List Char) := fun _ => none
  parameters : List Char → Option (List Char) := fun _ => none
  metaAttributes : List Char → Option (List Char) := fun _ => none
  id : Attr := none
  submatches : List (Int × Int) := []

/-! ## Node attributes -/

/-- A submatch: nothing if there is none of that number, or it took no part or is empty.

upstream: lib/common/rules.c:process_submatches @ Pacemaker-2.1.11 -/
def submatchText (id : List Char) (submatches : List (Int × Int)) (n : Nat) : List Char :=
  match submatches[n]? with
  | none => []
  | some (start, stop) =>
    if start < 0 ∨ stop ≤ start then [] else (id.drop start.toNat).take (stop - start).toNat

/-- Replace each `%` with a digit after it.

upstream: lib/common/rules.c:process_submatches @ Pacemaker-2.1.11 -/
def expandSubmatches (id : List Char) (submatches : List (Int × Int)) : List Char → List Char
  | '%' :: d :: rest =>
    if d.isDigit then submatchText id submatches (d.toNat - '0'.toNat) ++ expandSubmatches id submatches rest
    else '%' :: expandSubmatches id submatches (d :: rest)
  | c :: rest => c :: expandSubmatches id submatches rest
  | [] => []

/-- Replace submatches, unless there is no ID that a pattern matched.

upstream: lib/common/rules.c:pcmk__replace_submatches @ Pacemaker-2.1.11 (the text itself for its `NULL`) -/
def replaceSubmatches (text : List Char) (id : Attr) (submatches : List (Int × Int)) : List Char :=
  match id with
  | none | some [] => text
  | some id => expandSubmatches id submatches text

/-- An attribute is a name, in upper or lower case.

upstream: lib/common/strings.c:pcmk__str_eq @ Pacemaker-2.1.11 (with `pcmk__str_casei`) -/
def isNamed (a : Attr) (name : String) : Bool := a.any (strEqCasei · name.toList)

/-- The operation that is named, if it is one.

upstream: lib/common/rules.c:pcmk__parse_comparison @ Pacemaker-2.1.11 -/
def readOperation (a : Attr) : Option AttributeOperation :=
  [.defined, .notDefined, .eq, .ne, .lt, .lte, .gt, .gte].find? fun o => isNamed a o.name

/-- The type by which two values are compared.

upstream: lib/common/rules.c:pcmk__parse_type @ Pacemaker-2.1.11 -/
def readType (a : Attr) (op : AttributeOperation) (actual reference : Option (List Char)) : ComparedAs :=
  if a = none then
    match op with
    | .lt | .lte | .gt | .gte =>
      if actual.any (·.contains '.') ∨ reference.any (·.contains '.') then .number else .integer
    | _ => .string
  else if isNamed a "string" then .string
  else if isNamed a "integer" then .integer
  else if isNamed a "number" then .number
  else if isNamed a "version" then .version
  else .unknown

/-- The reference value.

upstream: lib/common/rules.c:value_from_source @ Pacemaker-2.1.11 (and `pcmk__parse_source`) -/
def referenceValue (value source : Attr) (input : RuleInput) : Option (List Char) :=
  match value with
  | none | some [] => none
  | some text =>
    if isNamed source "param" then input.parameters text
    else if isNamed source "meta" then input.metaAttributes text
    else some text

/-- Whether an operation passes for two values.

upstream: lib/common/rules.c:evaluate_attr_comparison @ Pacemaker-2.1.11 -/
def operationPasses (op : AttributeOperation) (type : ComparedAs) (actual reference : Option (List Char)) :
    Option Bool :=
  let both := actual.isSome && reference.isSome
  let order := compareByType type actual reference
  match op with
  | .defined => some actual.isSome
  | .notDefined => some actual.isNone
  | .eq => order.map fun n => n = 0
  | .ne => order.map fun n => n ≠ 0
  | .lt => order.map fun n => both && n < 0
  | .lte => order.map fun n => both && n ≤ 0
  | .gt => order.map fun n => both && n > 0
  | .gte => order.map fun n => both && n ≥ 0

/-- The value of the node attribute that an expression names.

upstream: lib/common/rules.c:pcmk__evaluate_attr_expression @ Pacemaker-2.1.11 (its `actual`) -/
def actualValue (name : List Char) (input : RuleInput) : Option (List Char) :=
  input.nodeAttributes (replaceSubmatches name input.id input.submatches)

/-- Evaluate an `expression`.

upstream: lib/common/rules.c:pcmk__evaluate_attr_expression @ Pacemaker-2.1.11 -/
def evaluateAttribute (e : AttributeExpression) (input : RuleInput) : Option Bool :=
  match e.name, readOperation e.operation with
  | some name, some op =>
    let actual := actualValue name input
    let reference := referenceValue e.value e.valueSource input
    operationPasses op (readType e.type op actual reference) actual reference
  | _, _ => some false

/-! ## Resources and operations -/

/-- Evaluate an `rsc_expression`.

upstream: lib/common/rules.c:pcmk__evaluate_rsc_expression @ Pacemaker-2.1.11 -/
def evaluateResource (e : ResourceExpression) (input : RuleInput) : Bool :=
  (e.standard = none || e.standard = input.standard) && (e.provider = none || e.provider = input.provider)
    && (e.type = none || e.type = input.agent)

/-- Evaluate an `op_expression`.

upstream: lib/common/rules.c:pcmk__evaluate_op_expression @ Pacemaker-2.1.11 -/
def evaluateOperation (e : OperationExpression) (input : RuleInput) : Bool :=
  match readInterval e.interval with
  | none => false
  | some ms => e.name ≠ none && e.name = input.operationName && (e.interval = none || ms = input.interval)

/-! ## Rules -/

mutual

/-- Evaluate a condition on a node whose clock is `clock` seconds ahead of UTC: whether it passes, and the time of
the next change, of which `next` is what other conditions gave.

upstream: lib/common/rules.c:pcmk__evaluate_condition @ Pacemaker-2.1.11 (and `pcmk_evaluate_rule`, for a rule) -/
def evaluateCondition (clock : Int) (input : RuleInput) :
    Condition → Option Time → Option (Bool × Option Time)
  | .rule combine conditions, next => evaluateConditions clock input (isNamed combine "or") conditions next
  | .nodeAttribute e, next => (evaluateAttribute e input).map (·, next)
  | .date e, next =>
    let result := evaluateDateExpression clock e input.now next
    some (result.1.passes, result.2)
  | .resource e, next => some (evaluateResource e input, next)
  | .operation e, next => some (evaluateOperation e input, next)
  | .other, next => some (false, next)

/-- Evaluate the conditions of a rule until one decides: one that passes if `any` is set, which is so for `or`, and
otherwise one that does not.

upstream: lib/common/rules.c:pcmk_evaluate_rule @ Pacemaker-2.1.11 (its loop) -/
def evaluateConditions (clock : Int) (input : RuleInput) (any : Bool) :
    List Condition → Option Time → Option (Bool × Option Time)
  | [], next => some (!any, next)
  | c :: rest, next =>
    match evaluateCondition clock input c next with
    | none => none
    | some (passes, next) => if passes = any then some (any, next) else evaluateConditions clock input any rest next

end

/-- Evaluate the rules of an element, one of which is enough; without any the element passes.

upstream: lib/common/rules.c:pcmk__evaluate_rules @ Pacemaker-2.1.11 -/
def evaluateRules (clock : Int) (input : RuleInput) (rules : List Condition) (next : Option Time) :
    Option (Bool × Option Time) :=
  if rules.isEmpty then some (true, next) else evaluateConditions clock input true rules next

end PcmkVerif.Model.Rule
