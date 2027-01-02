-- SPDX-License-Identifier: GPL-2.0-or-later
import PcmkVerif.Spec.Date
import PcmkVerif.Model.Rule.Types

/-!
# Rules: design properties

Statements of what the C code does with a rule and its conditions (`lib/common/rules.c`, with what it calls),
and with blocks of names and values that have rules (`lib/pengine/rules.c`), read from the code and written
without a procedure: each relates what goes in to what comes out. They are our reading of the implementation,
**not** what Pacemaker should do ("Design properties" in `docs/METHODOLOGY.md`); some of them say things that the
specification (`PcmkVerif.Spec.Rule`) does not allow, or does not speak of.

They exist to find errors of the model of rules, which this module does not import.
`coverage/design/rules.json` lists how each property is checked. The properties are the definitions with
the prefix `design`.

How two times compare, what a text is read as and what an addition comes to are inputs here: they are
the matter of `PcmkVerif.Model.Date.Design`. Texts are ASCII, and no addition overflows a C `int`.
-/

namespace PcmkVerif.Model.Rule.Design

open PcmkVerif.Model.Date (Time Duration)

/-! ## Comparing with a start and an end -/

/-- The operations.

upstream: lib/common/rules.c:pcmk__evaluate_date_expression @ Pacemaker-2.1.11 -/
inductive Operation where
  | gt
  | lt
  | inRange
  | dateSpec
  deriving DecidableEq, Repr

/-- The name of an operation in the configuration.

upstream: lib/common/rules.c:pcmk__evaluate_date_expression @ Pacemaker-2.1.11 -/
def Operation.name : Operation → String
  | .gt => "gt"
  | .lt => "lt"
  | .inRange => "in_range"
  | .dateSpec => "date_spec"

/-- The choice of the operation.

* `text`: the attribute `operation`, `none` if it is not there;
* `chosen`: the operation that is carried out, if any;
* `hasDateSpec`: whether the expression contains a `date_spec` element;
* `outcome`: what the evaluation comes to.

upstream: lib/common/rules.c:pcmk__evaluate_date_expression @ Pacemaker-2.1.11 -/
structure Choice where
  text : Option (List Char)
  chosen : Option Operation
  hasDateSpec : Bool
  outcome : Outcome

/-- **The operation is `in_range` if none is given, and otherwise the one whose name is given, in upper or
lower case**; with any other name, or for `date_spec` without the element, the expression does not pass.

upstream: lib/common/rules.c:pcmk__evaluate_date_expression @ Pacemaker-2.1.11 -/
def designOperation (c : Choice) : Prop :=
  (c.text = none → c.chosen = some .inRange) ∧
  (∀ t o, c.text = some t → (c.chosen = some o ↔ t.map Char.toLower = o.name.toList)) ∧
  (c.chosen = none ∨ (c.chosen = some .dateSpec ∧ c.hasDateSpec = false) → c.outcome = .undetermined)

/-- An attribute that holds a date/time: not there, there with a text that is refused, or read.

upstream: lib/common/nvpair.c:pcmk__xe_get_datetime @ Pacemaker-2.1.11 -/
inductive Attribute where
  | missing
  | refused
  | read (t : Time)
  deriving DecidableEq, Repr

/-- An evaluation of `gt`, `lt` or `in_range`.

* `start`, `stop`: the attributes `start` and `end`;
* `durationEnd`: what `start` plus the `duration` element comes to, if there are both;
* `vsStart`, `vsEnd`: how the current time compares with the start and with the end that counts
  (negative, zero or positive); they mean nothing where there is none;
* `outcome`: what the evaluation comes to;
* `candidate`: the time, if any, that it offers as the next change.

upstream: lib/common/rules.c:pcmk__evaluate_date_expression @ Pacemaker-2.1.11 -/
structure Compared where
  operation : Operation
  start : Attribute
  stop : Attribute
  durationEnd : Option Time
  vsStart : Int
  vsEnd : Int
  outcome : Outcome
  candidate : Option Time

/-- The end that counts for `in_range`: a duration is looked at only if there is no end that could be
read, be it missing or refused.

upstream: lib/common/rules.c:evaluate_in_range @ Pacemaker-2.1.11 -/
def Compared.last (c : Compared) : Option Time :=
  match c.stop with
  | .read t => some t
  | _ => c.durationEnd

/-- **`gt` passes strictly after its start, `lt` strictly before its end, and neither passes without
one** that can be read.

upstream: lib/common/rules.c:evaluate_gt @ Pacemaker-2.1.11 (and `evaluate_lt`) -/
def designStrict (c : Compared) : Prop :=
  (c.operation = .gt →
    match c.start with
    | .read _ => c.outcome = if c.vsStart > 0 then .within else .before
    | _ => c.outcome = .undetermined) ∧
  (c.operation = .lt →
    match c.stop with
    | .read _ => c.outcome = if c.vsEnd < 0 then .within else .after
    | _ => c.outcome = .undetermined)

/-- **`in_range` passes from its start to its end, both included, and a start or an end that is refused
counts as not given**: a range whose end cannot be read and that has no duration never ends. Without
either it does not pass, whether there is a duration or not. The start is looked at first: before it
the outcome is `before` also when the end has passed.

upstream: lib/common/rules.c:evaluate_in_range @ Pacemaker-2.1.11 -/
def designInRange (c : Compared) : Prop :=
  c.operation = .inRange →
    let started := ∃ t, c.start = .read t
    let ends := c.last.isSome
    ((¬ started ∧ ¬ ∃ t, c.stop = .read t) → c.outcome = .undetermined) ∧
    (started → c.vsStart < 0 → c.outcome = .before) ∧
    ((started ∧ 0 ≤ c.vsStart ∨ ¬ started ∧ ∃ t, c.stop = .read t) →
      c.outcome = if ends ∧ c.vsEnd > 0 then .after else .within)

/-- The time `t` a second later, as the code adds one: from 24:00:00, which an addition can have left, it
is the first second of the next day. Day 366 may be that of a year that has 365, which an addition of
years can leave; a second after its end is the second day of the next year.

upstream: lib/common/iso8601.c:crm_time_add_seconds @ Pacemaker-2.1.11 (for one second, before the last
year that a C `int` holds) -/
def SecondLater (t u : Time) : Prop :=
  let last : Int := Spec.Date.daysInYear t.year.toNat
  u.offset = t.offset ∧
  (t.seconds < 86400 → u = { t with seconds := t.seconds + 1 }) ∧
  (t.seconds = 86400 → u.seconds = 1 ∧
    (t.day + 1 ≤ last → u.year = t.year ∧ u.day = t.day + 1) ∧
    (last < t.day + 1 → u.year = t.year + 1 ∧ u.day = t.day + 1 - last))

/-- **The next change is the second after the start for `gt`, the end itself for `lt`, and for `in_range`
the start before it and the second after the end within it.** None is offered once the time for a change
has passed, or where there is no end to wait for.

upstream: lib/common/rules.c:evaluate_in_range @ Pacemaker-2.1.11 (and `evaluate_gt` and `evaluate_lt`) -/
def designCandidate (c : Compared) : Prop :=
  match c.outcome, c.operation with
  | .before, .gt => ∃ s u, c.start = .read s ∧ SecondLater s u ∧ c.candidate = some u
  | .before, .inRange => ∃ s, c.start = .read s ∧ c.candidate = some s
  | .within, .lt => ∃ e, c.stop = .read e ∧ c.candidate = some e
  | .within, .inRange =>
    match c.last with
    | some e => ∃ u, SecondLater e u ∧ c.candidate = some u
    | none => c.candidate = none
  | _, _ => c.candidate = none

/-! ## The next re-check -/

/-- A time is offered as the next change to a place that several conditions share.

* `held`: what it holds before, if anything; `offered`: the time offered;
* `earlier`: whether `offered` compares as earlier than `held`; it means nothing if `held` is `none`;
* `after`: what it holds then.

upstream: lib/common/iso8601.c:pcmk__set_time_if_earlier @ Pacemaker-2.1.11 -/
structure Offered where
  held : Option Time
  offered : Time
  earlier : Bool
  after : Option Time

/-- **The earliest of the times offered is kept**, and only that one: if it turns out to be no time to
wake the cluster for, the later ones are not known any more.

upstream: lib/common/iso8601.c:pcmk__set_time_if_earlier @ Pacemaker-2.1.11 -/
def designEarliest (o : Offered) : Prop :=
  o.after = if o.held = none ∨ o.earlier = true then some o.offered else o.held

/-- The time of the next change is handed to the scheduler. All are seconds since the epoch.

* `now`: the time of the evaluation; `change`: the next change;
* `before`, `after`: the re-check that is asked for, before and after; 0 is none.

upstream: lib/pengine/utils.c:pe__update_recheck_time @ Pacemaker-2.1.11 -/
structure Recheck where
  now : Int
  change : Int
  before : Int
  after : Int

/-- **A re-check is asked for only if it is later than now**, and replaces only a later one. So a change
that is due in this very second is dropped.

upstream: lib/pengine/utils.c:pe__update_recheck_time @ Pacemaker-2.1.11 -/
def designRecheck (r : Recheck) : Prop :=
  r.after = if r.now < r.change ∧ (r.before = 0 ∨ r.change < r.before) then r.change else r.before

/-! ## Durations -/

/-- An attribute of a `duration`: not there or 0 (both add nothing), refused, or an amount.

upstream: lib/common/iso8601.c:pcmk__add_time_from_xml @ Pacemaker-2.1.11 -/
inductive Amount where
  | nothing
  | refused
  | some (n : Int)
  deriving DecidableEq, Repr

/-- **An amount must fit a 32-bit integer**: one that does not is refused, as is a text without a number,
and is left out. `read` is what `designInteger` says of the text: `none` if the attribute is not there,
`some none` if its text is refused.

upstream: lib/common/iso8601.c:pcmk__add_time_from_xml @ Pacemaker-2.1.11 -/
def designAmount (read : Option (Option Int)) (a : Amount) : Prop :=
  a = match read with
    | none => .nothing
    | some none => .refused
    | some (some n) =>
      if n < -2147483648 ∨ 2147483647 < n then .refused else if n = 0 then .nothing else .some n

/-- A `duration` element added to a start.

* `amounts`: its years, months, weeks, days, hours, minutes and seconds, in this order;
* `times`: the times along the way: the start, then the time after each of the seven;
* `added i t n`: what adding `n` of the `i`-th unit to `t` comes to, of which see
  `PcmkVerif.Model.Date.Design`.

upstream: lib/common/rules.c:pcmk__unpack_duration @ Pacemaker-2.1.11 -/
structure Unpacked where
  amounts : List Amount
  times : List Time
  added : Nat → Time → Int → Time

/-- **The years are added first, then the months, weeks, days, hours, minutes and seconds, each to what
came before; one that is refused is left out**, and the others count all the same.

upstream: lib/common/rules.c:pcmk__unpack_duration @ Pacemaker-2.1.11 -/
def designUnpack (u : Unpacked) : Prop :=
  u.amounts.length = 7 ∧ u.times.length = 8 ∧
  ∀ i, i < 7 → ∃ t t', u.times[i]? = some t ∧ u.times[i + 1]? = some t' ∧
    t' = match u.amounts[i]? with
      | some (.some n) => u.added i t n
      | _ => t

/-- **An attribute of a `duration` or a range takes the integer at the start of the text**: white space
and a sign before it are allowed. A text with no digits there is refused, and so is a number that no
64-bit integer holds (of an amount, `designAmount` asks for more). What follows the digits is ignored in a `duration`.

`digits` is the longest run of digits after the white space and the sign, `value` what is read.

upstream: lib/common/strings.c:scan_ll @ Pacemaker-2.1.11 -/
def designInteger (space : List Char) (sign : Option Char) (digits : List Char) (value : Option Int) :
    Prop :=
  (∀ c ∈ space, c ∈ [' ', '\t', '\n', '\x0B', '\x0C', '\r']) → sign ∈ [none, some '+', some '-'] →
  (∀ c ∈ digits, c.isDigit) →
    let n : Int := Nat.ofDigitChars 10 digits 0
    let signed := if sign = some '-' then -n else n
    value = if digits = [] ∨ signed < -(2 ^ 63) ∨ 2 ^ 63 ≤ signed then none else some signed

/-! ## Date specifications -/

/-- What a text is read as: refused, or a range from `low` to `high`, where `none` means no limit.

upstream: lib/common/strings.c:pcmk__parse_ll_range @ Pacemaker-2.1.11 -/
inductive ReadRange where
  | refused
  | limits (low high : Option Int)
  deriving DecidableEq, Repr

/-- A limit as it is used: -1, which stands for none, cannot be told from a -1 that is written.

upstream: lib/common/rules.c:check_range @ Pacemaker-2.1.11 (and `PCMK__PARSE_INT_DEFAULT`) -/
def limit (n : Int) : Option Int := if n = -1 then none else some n

/-- **How a range is read.** A dash at the very start means that there is no lower limit, and one right
after the first number separates it from the second, which may be missing. Each number is an integer with
white space and a sign before it, so `4--6` is the range from 4 to -6, in which nothing is, and `4--1` has
no upper limit. White space anywhere else, and anything else after a number, is refused.

`Number text n`: the whole of `text` is such an integer, of value `n`.

upstream: lib/common/strings.c:pcmk__parse_ll_range @ Pacemaker-2.1.11 -/
def designReadRange (Number : List Char → Int → Prop) (text : List Char) (r : ReadRange) : Prop :=
  (text = [] ∨ text = ['-'] → r = .refused) ∧
  (∀ rest n, text = '-' :: rest → Number rest n → r = .limits none (limit n)) ∧
  (∀ n, text.head? ≠ some '-' → Number text n → r = .limits (limit n) (limit n)) ∧
  (∀ a n, a.head? ≠ some '-' → Number a n → text = a ++ ['-'] → r = .limits (limit n) none) ∧
  (∀ a b m n, a.head? ≠ some '-' → Number a m → Number b n → text = a ++ '-' :: b →
    r = .limits (limit m) (limit n)) ∧
  (r ≠ .refused →
    (∃ rest n, text = '-' :: rest ∧ Number rest n) ∨
    (text.head? ≠ some '-' ∧ ((∃ n, Number text n) ∨ (∃ a n, Number a n ∧ text = a ++ ['-']) ∨
      ∃ a b m n, Number a m ∧ Number b n ∧ text = a ++ '-' :: b)))

/-- An evaluation of a `date_spec`.

* `checks`: for each attribute, in the order years, months, monthdays, hours, minutes, seconds, yeardays,
  weekyears, weeks, weekdays, moon: what its text is read as (`none` if it is not there) and the value of
  the current time;
* `outcome`: what it comes to;
* `nextHeld`, `nextAfter`: the time of the next change, before and after.

upstream: lib/common/rules.c:pcmk__evaluate_date_spec @ Pacemaker-2.1.11 -/
structure Specified where
  checks : List (Option ReadRange × Int)
  outcome : Outcome
  nextHeld : Option Time
  nextAfter : Option Time

/-- A value is below the lower limit.

upstream: lib/common/rules.c:check_range @ Pacemaker-2.1.11 -/
def Below : Option ReadRange × Int → Prop
  | (some (.limits (some low) _), v) => v < low
  | _ => False

/-- A value is above the upper limit, and not below the lower one.

upstream: lib/common/rules.c:check_range @ Pacemaker-2.1.11 -/
def Above (c : Option ReadRange × Int) : Prop :=
  ¬ Below c ∧ match c with
    | (some (.limits _ (some high)), v) => high < v
    | _ => False

/-- **A `date_spec` passes if no attribute fails; one whose range is refused is ignored**, so that it
passes more often than with any range. The first attribute that fails, in the code's order, decides
whether the outcome is `before` or `after`. The time of the next change stays as it was.

upstream: lib/common/rules.c:pcmk__evaluate_date_spec @ Pacemaker-2.1.11 -/
def designDateSpec (s : Specified) : Prop :=
  (s.outcome = .ok ↔ ∀ c ∈ s.checks, ¬ Below c ∧ ¬ Above c) ∧
  (∀ before c after, s.checks = before ++ c :: after → (∀ b ∈ before, ¬ Below b ∧ ¬ Above b) →
    (Below c → s.outcome = .before) ∧ (Above c → s.outcome = .after)) ∧
  s.nextAfter = s.nextHeld

/-! ## Combining conditions -/

/-- A name that is compared without regard to upper and lower case.

upstream: lib/common/strings.c:pcmk__strcmp @ Pacemaker-2.1.11 (with `pcmk__str_casei`) -/
def Named (text : Option (List Char)) (name : String) : Prop :=
  ∃ t, text = some t ∧ t.map Char.toLower = name.toList

/-- The evaluation of a rule.

* `combine`: its attribute `boolean-op`;
* `passes`: for each of its conditions, in order, whether it would pass;
* `looked`: how many of them, from the first, are evaluated;
* `held`: the time of the next change before the first, and then after each that is evaluated;
* `outcome`: whether the rule passes; `nextAfter`: the time of the next change afterwards.

upstream: lib/common/rules.c:pcmk_evaluate_rule @ Pacemaker-2.1.11 -/
structure Combined where
  combine : Option (List Char)
  passes : List Bool
  looked : Nat
  held : List (Option Time)
  outcome : Bool
  nextAfter : Option Time

/-- **A rule with `or` passes if one of its conditions does, and any other if all do**, a missing or an unknown
`boolean-op` included. So one without conditions passes, unless it has `or`.

upstream: lib/common/rules.c:pcmk_evaluate_rule @ Pacemaker-2.1.11 -/
def designCombine (c : Combined) : Prop :=
  (Named c.combine "or" → (c.outcome = true ↔ true ∈ c.passes)) ∧
  (¬ Named c.combine "or" → (c.outcome = true ↔ false ∉ c.passes))

/-- **The first condition that decides is the last one evaluated**: one that passes of a rule with `or`, one
that does not of any other. The conditions after it offer no time for the next change.

upstream: lib/common/rules.c:pcmk_evaluate_rule @ Pacemaker-2.1.11 (its loop) -/
def designStopsEarly (c : Combined) : Prop :=
  ∃ decides : Bool, (decides = true ↔ Named c.combine "or") ∧
    c.looked ≤ c.passes.length ∧
    (∀ i, i + 1 < c.looked → c.passes[i]? = some (!decides)) ∧
    (c.looked < c.passes.length → 0 < c.looked ∧ c.passes[c.looked - 1]? = some decides) ∧
    c.held.length = c.looked + 1 ∧ c.held.getLast? = some c.nextAfter

/-- **Of several rules in one element one that passes is enough**, and with none the element passes.

`passes` is for each of its rules whether it passes.

upstream: lib/common/rules.c:pcmk__evaluate_rules @ Pacemaker-2.1.11 -/
def designAnyRule (passes : List Bool) (outcome : Bool) : Prop :=
  outcome = true ↔ passes = [] ∨ true ∈ passes

/-- **A condition that is an element of no known kind does not pass.**

upstream: lib/common/rules.c:pcmk__evaluate_condition @ Pacemaker-2.1.11 (and `pcmk__condition_type`) -/
def designUnknownCondition (element : String) (passes : Bool) : Prop :=
  element ∉ ["rule", "expression", "date_expression", "rsc_expression", "op_expression"] → passes = false

/-! ## Node attributes -/

/-- An evaluation of an `expression`.

* `hasAttribute`: whether the attribute `attribute` is there;
* `operationText`, `typeText`, `sourceText`, `value`: the attributes `operation`, `type`, `value-source` and
  `value`;
* `operation`: the operation that is named, if it is one of those above;
* `parameter`, `metaAttribute`: what the resource has as the parameter and as the meta-attribute of the name
  `value`, if anything;
* `reference`: the reference value; `actual`: the value of the node attribute;
* `type`: the type as which they are compared;
* `order`: how the actual value compares with the reference, by that type (negative, zero or positive); it
  means nothing unless there are both;
* `passes`: whether the expression passes.

upstream: lib/common/rules.c:pcmk__evaluate_attr_expression @ Pacemaker-2.1.11 -/
structure Tested where
  hasAttribute : Bool
  operationText : Option (List Char)
  typeText : Option (List Char)
  sourceText : Option (List Char)
  value : Option (List Char)
  operation : Option AttributeOperation
  parameter : Option (List Char)
  metaAttribute : Option (List Char)
  reference : Option (List Char)
  actual : Option (List Char)
  type : ComparedAs
  order : Int
  passes : Bool

/-- **The operation is the one named, in upper or lower case; without one, or without `attribute`, the
expression does not pass.**

upstream: lib/common/rules.c:pcmk__evaluate_attr_expression @ Pacemaker-2.1.11 (and
`pcmk__parse_comparison`) -/
def designAttributeOperation (t : Tested) : Prop :=
  (∀ o, t.operation = some o ↔ Named t.operationText o.name) ∧
  (t.hasAttribute = false ∨ t.operation = none → t.passes = false)

/-- **The reference value is that of the source named, in upper or lower case, and the text itself for any
other**, be it missing or unknown. **An empty text is no value**, whatever the source: a comparison with it is
one with nothing.

upstream: lib/common/rules.c:value_from_source @ Pacemaker-2.1.11 (and `pcmk__parse_source`) -/
def designReference (t : Tested) : Prop :=
  (t.value = none ∨ t.value = some [] → t.reference = none) ∧
  (t.value ≠ none → t.value ≠ some [] →
    (Named t.sourceText "param" → t.reference = t.parameter) ∧
    (Named t.sourceText "meta" → t.reference = t.metaAttribute) ∧
    (¬ Named t.sourceText "param" → ¬ Named t.sourceText "meta" → t.reference = t.value))

/-- **The type is the one named, in upper or lower case. Without one, `lt`, `lte`, `gt` and `gte` compare
numbers if either value has a decimal point, and integers otherwise; the others compare strings.**

upstream: lib/common/rules.c:pcmk__parse_type @ Pacemaker-2.1.11 -/
def designType (t : Tested) : Prop :=
  (t.typeText ≠ none →
    (∀ name, t.type.name = some name → Named t.typeText name) ∧
    (t.type = .unknown → ∀ k : ComparedAs, ∀ name ∈ k.name, ¬ Named t.typeText name)) ∧
  (t.typeText = none →
    (t.operation ∈ [some .lt, some .lte, some .gt, some .gte] →
      t.type = if (∃ v, t.actual = some v ∧ '.' ∈ v) ∨ ∃ v, t.reference = some v ∧ '.' ∈ v then .number
        else .integer) ∧
    (t.operation ∈ [some .eq, some .ne] → t.type = .string))

/-- **What each operation asks for.** A value that is missing is unlike any that is there, and like another that
is missing: on a node without the attribute, `ne` passes if there is a reference value, and `eq` if there is
none. `lt`, `lte`, `gt` and `gte` pass only if there are both.

upstream: lib/common/rules.c:evaluate_attr_comparison @ Pacemaker-2.1.11 (and `pcmk__cmp_by_type`, for a
value that is `NULL`) -/
def designPasses (t : Tested) : Prop :=
  t.hasAttribute = true →
    let equal := (t.actual = none ∧ t.reference = none) ∨
      (t.actual ≠ none ∧ t.reference ≠ none ∧ t.order = 0)
    let both := t.actual ≠ none ∧ t.reference ≠ none
    (t.operation = some .defined → (t.passes = true ↔ t.actual ≠ none)) ∧
    (t.operation = some .notDefined → (t.passes = true ↔ t.actual = none)) ∧
    (t.operation = some .eq → (t.passes = true ↔ equal)) ∧
    (t.operation = some .ne → (t.passes = true ↔ ¬ equal)) ∧
    (t.operation = some .lt → (t.passes = true ↔ both ∧ t.order < 0)) ∧
    (t.operation = some .lte → (t.passes = true ↔ both ∧ t.order ≤ 0)) ∧
    (t.operation = some .gt → (t.passes = true ↔ both ∧ 0 < t.order)) ∧
    (t.operation = some .gte → (t.passes = true ↔ both ∧ 0 ≤ t.order))

/-- How two values compare.

* `first`, `second`: the texts; `type`: the type;
* `integers`: what each is read as by `designInteger`, `none` if it is refused. What follows the number is
  ignored, so `12abc` is 12 and `1.9` is 1;
* `numbers`: how the numbers in double precision at the start of each compare, `none` if either is refused; 0 if
  one is not a number ("nan");
* `strings`: how they compare as strings, without regard to upper and lower case;
* `order`: how they compare by the type, `none` if the comparison never comes to an end.

upstream: lib/common/rules.c:pcmk__cmp_by_type @ Pacemaker-2.1.11 -/
structure Ordered where
  first : List Char
  second : List Char
  type : ComparedAs
  integers : Option Int × Option Int
  numbers : Option Int
  strings : Int
  order : Option Int

/-- Two comparisons have the same sign.

upstream: none (C functions like `strcasecmp` promise only the sign) -/
def SameSign (a b : Int) : Prop := (a < 0 ↔ b < 0) ∧ (0 < a ↔ 0 < b)

/-- **Strings compare without regard to case, integers and numbers as such, and as strings if either cannot be
read; by an unknown type all values are equal.**

upstream: lib/common/rules.c:pcmk__cmp_by_type @ Pacemaker-2.1.11 -/
def designOrder (o : Ordered) : Prop :=
  (o.strings = 0 ↔ o.first.map Char.toLower = o.second.map Char.toLower) ∧
  (o.type = .string → ∃ n, o.order = some n ∧ SameSign n o.strings) ∧
  (o.type = .integer → ∃ n, o.order = some n ∧
    match o.integers with
    | (some a, some b) => SameSign n (a - b)
    | _ => SameSign n o.strings) ∧
  (o.type = .number → ∃ n, o.order = some n ∧ SameSign n (o.numbers.getD o.strings)) ∧
  (o.type = .unknown → o.order = some 0)

/-- **Strings compare by the first character in which they differ**, in lower case, and one that the other
continues is less.

upstream: C library `strcasecmp` (C locale), used by lib/common/rules.c:pcmk__cmp_by_type -/
def designStrings (o : Ordered) : Prop :=
  ∀ same a b, o.first.map Char.toLower = same ++ a → o.second.map Char.toLower = same ++ b →
    (a = [] → b ≠ [] → o.strings < 0) ∧ (b = [] → a ≠ [] → 0 < o.strings) ∧
    (∀ x y a' b', a = x :: a' → b = y :: b' → x.toNat < y.toNat → o.strings < 0) ∧
    (∀ x y a' b', a = x :: a' → b = y :: b' → y.toNat < x.toNat → 0 < o.strings)

/-- **A zero that is written with anything but `0`, `.`, `e` and `E` is refused as a number**, with a sign
or white space before it, or an exponent that is not 0, for example `-0` or `0e5`: it is taken for a number too
small to be told from 0. Then the values are compared as strings.

* `text`: the text up to where the number ends; `zero`: whether its value is 0; `refused`: whether it is refused.

upstream: lib/common/strings.c:pcmk__scan_double @ Pacemaker-2.1.11 -/
def designZero (text : List Char) (zero refused : Bool) : Prop :=
  zero = true → (refused = true ↔ ∃ c ∈ text, c ∉ ['0', '.', 'e', 'E'])

/-- There is no integer at the start of a text: no digits after white space and a sign, which both may be
missing.

upstream: C library `strtol` (base 10, in the C locale; the same for `strtoll`) -/
def NoInteger (text : List Char) : Prop :=
  ∀ space sign digits after, text = space ++ sign ++ digits ++ after →
    (∀ c ∈ space, c ∈ [' ', '\t', '\n', '\x0B', '\x0C', '\r']) → sign ∈ [[], ['+'], ['-']] →
    (∀ c ∈ digits, c.isDigit) → digits = []

/-- What a step of the comparison does with one version.

* `rest`: what is left of its text, `none` once it is used up;
* `number`: the number that it counts as in this step;
* `next`: what is left for the next step.

upstream: lib/common/utils.c:compare_version @ Pacemaker-2.1.11 (its `ver1_iter` and `digit1`) -/
structure VersionPart where
  rest : Option (List Char)
  number : Int
  next : Option (List Char)

/-- What is left after a number: one dot is skipped.

upstream: lib/common/utils.c:compare_version @ Pacemaker-2.1.11 -/
def AfterPart (after : List Char) (next : Option (List Char)) : Prop :=
  (after = [] ∨ after = ['.'] → next = none) ∧
  (∀ t, t ≠ [] → after = '.' :: t → next = some t) ∧
  (after ≠ [] → after.head? ≠ some '.' → next = some after)

/-- **Each version counts as the integer at the start of what is left of it, which may have a sign**: `-1` after
`1.0` is minus one. It counts as 0 where there is none or nothing is left, and the whole text as -1 if it is empty.
Then the integer and one dot after it are skipped, and nothing else.

upstream: lib/common/utils.c:version_helper @ Pacemaker-2.1.11 (for numbers that fit a C `int`) -/
def designVersionPart (p : VersionPart) : Prop :=
  (p.rest = none → p.number = 0 ∧ p.next = none) ∧
  (p.rest = some [] → p.number = -1 ∧ p.next = none) ∧
  (∀ text, p.rest = some text → text ≠ [] → NoInteger text → p.number = 0 ∧ AfterPart text p.next) ∧
  (∀ space sign digits after, p.rest = some (space ++ sign ++ digits ++ after) →
    (∀ c ∈ space, c ∈ [' ', '\t', '\n', '\x0B', '\x0C', '\r']) → sign ∈ [[], ['+'], ['-']] →
    digits ≠ [] → (∀ c ∈ digits, c.isDigit) → (∀ c, after.head? = some c → c.isDigit = false) →
    let n : Int := Nat.ofDigitChars 10 digits 0
    n ≤ 2147483647 → p.number = (if sign = ['-'] then -n else n) ∧ AfterPart after p.next)

/-- **The first numbers that differ decide, and two versions that are used up together are equal.** So `1` and
`1.0` are equal, and `1.0-2` is less than `1.0-1`, and that less than `1.0`.

* `order`: the result for the rests `a.rest` and `b.rest`, `next` for `a.next` and `b.next`; `none` if there
  never is one.

upstream: lib/common/utils.c:compare_version @ Pacemaker-2.1.11 -/
def designVersionStep (a b : VersionPart) (next order : Option Int) : Prop :=
  (a.rest = none ∧ b.rest = none → order = some 0) ∧
  (a.rest ≠ none ∨ b.rest ≠ none →
    (a.number < b.number → order = some (-1)) ∧ (b.number < a.number → order = some 1) ∧
    (a.number = b.number → order = next))

/-- Nothing of this rest is ever skipped.

upstream: lib/common/utils.c:version_helper @ Pacemaker-2.1.11 (where `strtol` finds no digits) -/
def Stuck (rest : List Char) : Prop := rest ≠ [] ∧ rest.head? ≠ some '.' ∧ NoInteger rest

/-- **The comparison of two versions never ends once one rest is stuck and the other is stuck or used up**:
each then counts as 0, and neither moves on. So `1.0-rc1` is compared for ever with itself, and `1.0` with
`1.0a`. `order` is the result for these rests, `none` if there never is one.

upstream: lib/common/utils.c:compare_version @ Pacemaker-2.1.11 (its `while`) -/
def designVersionStuck (first second : Option (List Char)) (order : Option Int) : Prop :=
  ((∃ a, first = some a ∧ Stuck a) ∨ ∃ b, second = some b ∧ Stuck b) →
  (∀ a, first = some a → Stuck a) → (∀ b, second = some b → Stuck b) → order = none

/-- **Each `%` with a digit after it is replaced by the submatch of that number**, `%0` by all that the pattern
matched, and left out if there is no such submatch or it is empty. Any other `%` stays.

* `submatches`: what the pattern matched, then its submatches; `none` for one that took no part;
* `before`, `after`: the text before and after, in pieces: a character that stays (`inl`) or the digit after a
  `%` (`inr`).

Where the constraint has no pattern that the resource matched (`hasPattern`), nothing is replaced: `%1` stays.

upstream: lib/common/rules.c:process_submatches @ Pacemaker-2.1.11 (and `pcmk__replace_submatches`) -/
def designSubmatches (hasPattern : Bool) (submatches : List (Option (List Char)))
    (pieces : List (Char ⊕ Nat)) (before after : List Char) : Prop :=
  (∀ d, .inr d ∈ pieces → d < 10) →
  (∀ l r, pieces = l ++ .inl '%' :: r → ∀ c, r.head? = some (.inl c) → c.isDigit = false) →
  before = pieces.flatMap (fun | .inl c => [c] | .inr d => '%' :: Nat.toDigits 10 d) →
    (hasPattern = true →
      after = pieces.flatMap fun
        | .inl c => [c]
        | .inr d => (submatches[d]?.join).getD []) ∧
    (hasPattern = false → after = before)

/-! ## Resources and operations -/

/-- **A resource expression passes if each of `class`, `provider` and `type` that is there is the resource's, in
the same case.** A resource without a provider does not match any, not even an empty one.

`pairs`: for each of the three, what the expression and the resource have.

upstream: lib/common/rules.c:pcmk__evaluate_rsc_expression @ Pacemaker-2.1.11 -/
def designResource (pairs : List (Option (List Char) × Option (List Char))) (passes : Bool) : Prop :=
  passes = true ↔ ∀ p ∈ pairs, p.1 = none ∨ p.1 = p.2

/-- **An operation expression passes if the name is the operation's, in the same case, and the interval, if
one is given, can be read and is the operation's.** Without a name it does not pass.

* `name`, `interval`: the attributes, the interval as `designInterval` reads it (`some none` if it is refused);
* `actualName`, `actualInterval`: those of the operation, in milliseconds.

upstream: lib/common/rules.c:pcmk__evaluate_op_expression @ Pacemaker-2.1.11 -/
def designOperationExpression (name : Option (List Char)) (interval : Option (Option Nat))
    (actualName : Option (List Char)) (actualInterval : Nat) (passes : Bool) : Prop :=
  passes = true ↔ name ≠ none ∧ name = actualName ∧
    (interval = none ∨ interval = some (some actualInterval))

/-- The unit that begins a text, in lower case: how many microseconds it has. It is enough that the text begins
like one, so that `months` are minutes.

upstream: lib/common/strings.c:crm_get_msec @ Pacemaker-2.1.11 -/
def UnitOf (text : List Char) (microseconds : Nat) : Prop :=
  (text = [] ∧ microseconds = 1000000) ∨ (text.head? = some 's' ∧ microseconds = 1000000) ∨
  (text.take 2 = ['m', 's'] ∧ microseconds = 1000) ∨ (text.take 2 = ['u', 's'] ∧ microseconds = 1) ∨
  (text.head? = some 'm' ∧ text.take 2 ≠ ['m', 's'] ∧ microseconds = 60000000) ∨
  (text.head? = some 'h' ∧ microseconds = 3600000000)

/-- **An interval is a number with a unit, or an ISO 8601 duration if it begins with `P`.** The decimals of the
number are ignored, and one without a unit is in seconds. What is less than a millisecond is cut off, and what 32
bits cannot hold is the most that they can. Without a number or a known unit, or if it is negative, the interval is
refused.

* `text`: the interval, which does not begin with `P`;
* `number`: what `designInteger` reads at the start of it (`none` if that is refused); `unit`: what follows the
  number, any further digits and dots, and white space, in lower case;
* `result`: the milliseconds, `none` if it is refused.

A number that 64 bits cannot hold is left out here.

upstream: lib/common/strings.c:pcmk_parse_interval_spec @ Pacemaker-2.1.11 (and `crm_get_msec`) -/
def designInterval (text : List Char) (number : Option Int) (unit : List Char) (result : Option Nat) : Prop :=
  text.head? ≠ some 'P' →
    (∀ n us, number = some n → 0 ≤ n → UnitOf unit us →
      result = some (min (n.toNat * us / 1000) 4294967295)) ∧
    (∀ n, number = some n → n < 0 ∨ (¬ ∃ us, UnitOf unit us) → result = none) ∧
    (NoInteger text → result = none)

/-- **An interval that is a duration is as long as from the start of year 1 to the date that its numbers give**, as
if they were those of a date: a day less than the days in it say, and a year less than the years. So `P1D` and `P1Y`
are 0, and `P2D` is one day. Months count 30 days. One that comes to less than 0 is refused, and what 32 bits cannot
hold is the most seconds that they can.

* `d`: the numbers of the duration; `result`: the milliseconds, `none` if it is refused.

upstream: lib/common/strings.c:pcmk_parse_interval_spec @ Pacemaker-2.1.11 (and lib/common/iso8601.c:
crm_time_get_seconds) -/
def designDurationInterval (d : Duration) (result : Option Nat) : Prop :=
  let days : Int := Spec.Date.daysBeforeYear d.years.toNat + 30 * max d.months 0 + max (d.days - 1) 0
  let seconds := 86400 * days + d.seconds
  result = if seconds < 0 then none else some ((min seconds 4294967).toNat * 1000)

/-! ## Blocks of names and values -/

/-- A block among those that are to be evaluated.

* `position`: its place in the list of the blocks as configured, counted from the first;
* `id`: its ID;
* `score`: its score as it was read, `none` if it has none or one that cannot be read.

upstream: lib/pengine/rules.c:sort_pairs @ Pacemaker-2.1.11 -/
structure Placed where
  position : Nat
  id : Option (List Char)
  score : Option Int

/-- The order in which blocks are evaluated.

* `first`: the ID that the caller names as the first, if any;
* `overwrite`: whether a later value replaces an earlier one;
* `listed`: the blocks as configured; `processed`: as they are evaluated.

upstream: lib/pengine/rules.c:pe_eval_nvpairs @ Pacemaker-2.1.11 -/
structure Sequence where
  first : Option (List Char)
  overwrite : Bool
  listed : List Placed
  processed : List Placed

/-- **The block that the caller names is evaluated first, whether values are overwritten or not; the others by their
scores**, the highest first or, if values are overwritten, the lowest first. **Of equal scores the one listed last is
evaluated first.** A score that is missing or cannot be read is 0.

So if values are overwritten the named block is the one whose values are replaced by any other's. With no name given, a
block without an ID counts as the named one.

upstream: lib/pengine/rules.c:sort_pairs @ Pacemaker-2.1.11 (and `make_pairs`, which puts each block before those that it
has; `g_list_sort_with_data` keeps the order of equals) -/
def designBlockOrder (s : Sequence) : Prop :=
  s.processed.Perm s.listed ∧
  s.processed.Pairwise fun a b =>
    (a.id = s.first ∧ (b.id = s.first → b.position < a.position)) ∨
    (a.id ≠ s.first ∧ b.id ≠ s.first ∧
      ((if s.overwrite then a.score.getD 0 < b.score.getD 0 else b.score.getD 0 < a.score.getD 0) ∨
        (a.score.getD 0 = b.score.getD 0 ∧ b.position < a.position)))

/-- **Only children of the element that the caller names are blocks, or all children if it names none.**

`child` is the name of a child's element, of which an `id-ref`, if it has one, refers to something; `used` is
whether it is evaluated as a block.

upstream: lib/pengine/rules.c:make_pairs @ Pacemaker-2.1.11 -/
def designBlockElement (wanted : Option (List Char)) (child : List Char) (used : Bool) : Prop :=
  used = true ↔ wanted = none ∨ wanted = some child

/-- A name and a value that are put into the table: what each name has before and after.

upstream: lib/pengine/rules.c:populate_hash @ Pacemaker-2.1.11 (its loop) -/
structure Stored where
  overwrite : Bool
  name : Option (List Char)
  value : Option (List Char)
  before : List Char → Option (List Char)
  after : List Char → Option (List Char)

/-- **A value is stored if the name has none yet or values are overwritten; the value `#default`, in any case, removes what
the name has**, also if values are not overwritten, and is not stored. Without a name or a value nothing happens. No other
name is touched.

upstream: lib/pengine/rules.c:populate_hash @ Pacemaker-2.1.11 -/
def designStored (s : Stored) : Prop :=
  (s.name = none ∨ s.value = none → s.after = s.before) ∧
  ∀ name value, s.name = some name → s.value = some value →
    (∀ n, n ≠ name → s.after n = s.before n) ∧
    (Named s.value "#default" → s.after name = none) ∧
    (¬ Named s.value "#default" →
      (s.overwrite = true ∨ s.before name = none → s.after name = some value) ∧
      (s.overwrite = false → s.before name ≠ none → s.after name = s.before name))

/-- The evaluation of one block.

* `block`: which one it is;
* `pairs`: the names and values of its `nvpair` elements, as configured;
* `passes`: for each of its rules, whether it passes;
* `table` and `tableAfter`: what each name has before and after;
* `held` and `heldAfter`: the time of the next change before and after.

upstream: lib/pengine/rules.c:unpack_attr_set @ Pacemaker-2.1.11 -/
structure BlockStep where
  block : Placed
  pairs : List (Option (List Char) × Option (List Char))
  passes : List Bool
  table : List Char → Option (List Char)
  tableAfter : List Char → Option (List Char)
  held : Option Time
  heldAfter : Option Time

/-- **A block that has rules, none of which passes, changes no value.**

upstream: lib/pengine/rules.c:unpack_attr_set @ Pacemaker-2.1.11 -/
def designBlockSkipped (s : BlockStep) : Prop :=
  s.passes ≠ [] → true ∉ s.passes → s.tableAfter = s.table

/-- **A block without rules, or with one that passes, puts its names and values into the table one after the other, as
they are configured.** So of two values for one name in a block the first counts, or the last if
values are overwritten, unless the name had a value before or one of them is `#default`.

`tables` are what each name has before the first and after each of them.

upstream: lib/pengine/rules.c:populate_hash @ Pacemaker-2.1.11 (and `unpack_attr_set`) -/
def designBlockTaken (overwrite : Bool) (s : BlockStep) (tables : List (List Char → Option (List Char))) : Prop :=
  s.passes = [] ∨ true ∈ s.passes →
    tables.length = s.pairs.length + 1 ∧ tables.head? = some s.table ∧ tables.getLast? = some s.tableAfter ∧
    ∀ i name value before after, s.pairs[i]? = some (name, value) → tables[i]? = some before →
      tables[i + 1]? = some after → designStored { overwrite, name, value, before, after }

/-- **Every block is evaluated, in the order of `designBlockOrder`**, also one whose values are all there already, and each goes
on with the table and the time of the next change that the one before it left.

`processed` are the blocks in that order, `steps` their evaluations, and `table`, `tableAfter`, `held` and `heldAfter` are
those of the whole.

upstream: lib/pengine/rules.c:pe_eval_nvpairs @ Pacemaker-2.1.11 -/
def designEveryBlock (processed : List Placed) (steps : List BlockStep)
    (table tableAfter : List Char → Option (List Char)) (held heldAfter : Option Time) : Prop :=
  steps.map BlockStep.block = processed ∧
  (∀ i s t, steps[i]? = some s → steps[i + 1]? = some t → t.table = s.tableAfter ∧ t.held = s.heldAfter) ∧
  (∀ s, steps.head? = some s → s.table = table ∧ s.held = held) ∧
  (∀ s, steps.getLast? = some s → s.tableAfter = tableAfter ∧ s.heldAfter = heldAfter) ∧
  (steps = [] → tableAfter = table ∧ heldAfter = held)

end PcmkVerif.Model.Rule.Design
