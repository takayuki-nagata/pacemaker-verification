-- SPDX-License-Identifier: GPL-2.0-or-later
import PcmkVerif.Spec.Date
import PcmkVerif.Model.Rule.Types

/-!
# Rules, conditions on the date and time: design properties

Statements of what the C code does with a `date_expression` (`lib/common/rules.c`, with what it calls),
read from the code and written without a procedure: each relates what goes in to what comes out. They
are our reading of the implementation, **not** what Pacemaker should do ("Design properties" in
`docs/METHODOLOGY.md`); some of them say things that the specification (`PcmkVerif.Spec.Rule`) does not
allow, or does not speak of.

They exist to find errors of the model of rules, which this module does not import.
`coverage/design/rules.json` lists how each property is checked. The properties are the definitions with
the prefix `design`.

How two times compare, what a text is read as and what an addition comes to are inputs here: they are
the matter of `PcmkVerif.Model.Date.Design`. Texts are ASCII, and no addition overflows a C `int`.
-/

namespace PcmkVerif.Model.Rule.Design

open PcmkVerif.Model.Date (Time)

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

end PcmkVerif.Model.Rule.Design
