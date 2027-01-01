-- SPDX-License-Identifier: GPL-2.0-or-later
import PcmkVerif.Spec.Basic

/-!
# Rules: their other conditions, and how conditions are combined

What *Pacemaker Explained* (2.1.11) says in "Rules" about the elements `rule`, `expression`,
`rsc_expression` and `op_expression`, and in "Configuration Value Types" about the types of their
attributes. (For `date_expression` see `PcmkVerif.Spec.Rule`.)

* `boolean-op`, "How to combine conditions if this rule contains more than one", by default `and`: "`and`:
  the rule is satisfied only if all conditions are satisfied; `or`: the rule is satisfied if any condition
  is satisfied". "A `rule` element must contain one or more conditions", and a condition may be "another
  `rule` (allowing for complex combinations of conditions)";
* of an `expression`, `defined`: "satisfied if the node has the named attribute", and `not_defined`: "...
  if the node does not have the named attribute"; `lt`: "satisfied if the node attribute value is less than
  the reference value", and likewise `gt`, `lte`, `gte`, `eq` and `ne`;
* its `type`: "The default type for `lt`, `gt`, `lte`, and `gte` operations is `number` if either value
  contains a decimal point character, or `integer` otherwise. The default type for all other operations is
  `string`. If a numeric parse fails for either value, then the values are compared as type `string`."
  "`integer` truncates floating-point values if necessary before performing a 64-bit integer comparison.
  `number` performs a double-precision floating-point comparison";
* its `value-source`, by default `literal`: "`literal`: `value` contains the literal reference value to
  compare; `param`: `value` contains the name of a resource parameter to compare (valid only in the context
  of a location constraint); `meta`: `value` is the name of a resource meta-attribute to compare (valid only in
  the context of a location constraint)";
* a version is a "Version number (any combination of alphanumeric characters, dots, and dashes, starting
  with a number)";
* `rsc-pattern`: "The pattern may contain up to 9 submatches in parentheses, whose values may be used as
  `%1` through `%9` in a `rule` element's `score-attribute` or an `expression` element's `attribute`";
* of an `rsc_expression`, `class`: "If this is set, the expression is satisfied only if the resource's agent
  standard matches this value", and likewise `provider` and `type`;
* of an `op_expression`, `name`: "The expression is satisfied only if the operation's name matches this
  value (required)", and `interval`: "If this is set, the expression is satisfied only if the operation's
  interval matches this value". The interval is a `duration`, "specified either like a timeout or an ISO
  8601 duration", up to "approximately 49 days"; a timeout is "a bare number (in which case it is
  considered to be in seconds) or a number with a unit (`ms` or `msec` for milliseconds, `us` or `usec` for
  microseconds, `s` or `sec` for seconds, `m` or `min` for minutes, `h` or `hr` for hours) optionally with
  whitespace before and/or after the number".

An evaluation answers `some true` (satisfied), `some false`, or `none` if it never comes to an end. That
it has to come to an end we take for granted.

Left open, because the documentation does not say it: every comparison but `defined` and `not_defined` for
a node without the attribute, or where there is no reference value; which of two different strings is the
lesser, and whether two that differ only in upper and lower case are equal (who reads "equal" as exact will
say that they are not); what "infinity" and "not a number" are, and whether a number with other text after it
is one; how versions compare where one has more parts than the other, or where they differ after something
other than numbers and dots (`2.1.11-1` and `2.1.11-2`); `%0`, and a `%N` beyond the submatches that there are;
a rule without conditions; and a condition in a context where it is not allowed.

Left out, though the documentation says something of it, or suggests it: ISO 8601 intervals (`PT10S`);
intervals with decimals (`1.5s`), with units in upper case, and longer than 32 bits of milliseconds; numbers
with leading zeros, a plus sign, an exponent or white space; integers beyond 64 bits and numbers of more than 15
digits; numeric comparisons with a text that is empty or begins with neither a letter nor a number; versions with
a part beyond 31 bits or with leading zeros, two different ones of which one has more in it than numbers and dots
(`2.1.11-1` and `3.0.0-1`), and texts that are no versions; white space other than spaces, and microseconds that
are no whole milliseconds, in intervals; and letters that are not ASCII.
-/

namespace PcmkVerif.Spec.Rule

/-! ## Combining conditions -/

/-- How a rule combines its conditions. -/
inductive Combine where
  | and
  | or

/-- A condition: an expression, or another rule with its `boolean-op` (`none` if it is not set) and its
conditions. -/
inductive Condition (Expression : Type) where
  | expression (e : Expression)
  | rule (combine : Option Combine) (conditions : List (Condition Expression))

/-- Whether a condition is satisfied, given which expressions are. -/
def Condition.Satisfied {Expression : Type} (holds : Expression → Prop) : Condition Expression → Prop
  | .expression e => holds e
  | .rule (some .or) cs => ∃ c, ∃ _ : c ∈ cs, c.Satisfied holds
  | .rule _ cs => ∀ c, ∀ _ : c ∈ cs, c.Satisfied holds

/-- Every rule in it has a condition, and the evaluation of every expression in it comes to an end. -/
def Condition.Valid {Expression : Type} (evalExpression : Expression → Option Bool) :
    Condition Expression → Prop
  | .expression e => evalExpression e ≠ none
  | .rule _ cs => cs ≠ [] ∧ ∀ c, ∀ _ : c ∈ cs, c.Valid evalExpression

/-- `eval` combines conditions as documented, when `evalExpression` evaluates the expressions.

It allows a rule with `boolean-op="or"` to be satisfied when its first condition is not and its second is,
and forbids that of one without `boolean-op`. -/
def IsRuleEvaluator {Expression : Type} (evalExpression : Expression → Option Bool)
    (eval : Condition Expression → Option Bool) : Prop :=
  ∀ c, c.Valid evalExpression →
    ∃ b, eval c = some b ∧ (b = true ↔ c.Satisfied fun e => evalExpression e = some true)

/-! ## Comparing values -/

/-- The operations of an `expression` that compare two values. -/
inductive Comparison where
  | lt
  | gt
  | lte
  | gte
  | eq
  | ne
  deriving DecidableEq

/-- The types of values. -/
inductive ValueType where
  | string
  | integer
  | number
  | version
  deriving DecidableEq

/-- What is documented of how a value compares with the reference value; `different` is not equal, where
it is not documented which is the lesser. -/
inductive Verdict where
  | less
  | equal
  | greater
  | different

/-- Whether a comparison is satisfied, `none` where that is not documented. -/
def Comparison.decide : Comparison → Verdict → Option Bool
  | .eq, v => some (v matches .equal)
  | .ne, v => some (!(v matches .equal))
  | _, .different => none
  | .lt, v => some (v matches .less)
  | .gt, v => some (v matches .greater)
  | .lte, v => some (!(v matches .greater))
  | .gte, v => some (!(v matches .less))

/-- A number in decimal notation: its sign, the digits before the decimal point as a number, and those
after it. -/
structure Decimal where
  negative : Bool := false
  whole : Nat
  decimals : List (Fin 10) := []

/-- The number as a text, for example `-12.50`; without decimals there is no decimal point. -/
def Decimal.write (d : Decimal) : String :=
  (if d.negative then "-" else "") ++ toString d.whole ++
    (if d.decimals = [] then "" else "." ++ String.join (d.decimals.map fun x => toString x.val))

/-- The number times ten to the power of the number of its decimals. -/
def Decimal.unscaled (d : Decimal) : Int :=
  let n : Int := d.decimals.foldl (fun n x => 10 * n + x.val) d.whole
  if d.negative then -n else n

/-- The number without its decimals. -/
def Decimal.truncated (d : Decimal) : Int := if d.negative then -d.whole else d.whole

/-- An integer that 64 bits hold. -/
def FitsInteger (n : Int) : Prop := -(2 ^ 63) ≤ n ∧ n < 2 ^ 63

/-- At most 15 digits. Two such numbers that differ also differ in double precision, in the same
direction; of longer ones "a double-precision floating-point comparison" may not see a difference. -/
def Decimal.Short (d : Decimal) : Prop := (toString d.whole).length + d.decimals.length ≤ 15

/-- How two integers compare. -/
def verdict (m n : Int) : Verdict := if m < n then .less else if m = n then .equal else .greater

/-- A text for which a numeric parse fails without doubt: it begins with a letter, and not with the first
one of "infinity" or "nan" ("not a number"), which are numbers to some readers. -/
def NotNumeric (s : String) : Prop :=
  ∃ c rest, s.toList = c :: rest ∧ c.isAlpha = true ∧ c ∉ ['i', 'I', 'n', 'N']

/-- A version whose parts are numbers, for example `2.1.11`. -/
def writeVersion (parts : List Nat) : String := ".".intercalate (parts.map toString)

/-- What the documentation says of how the value `a` compares with the reference value `b`. That versions
compare by the first part in which they differ, as numbers, and that two equal texts are equal versions, is
our reading of "version number". A part has at most 31 bits: none is documented, and the bound only makes the
statement weaker. -/
inductive Compares : ValueType → (a b : String) → Verdict → Prop where
  | sameText (s : String) : Compares .string s s .equal
  | otherText (a b : String) : (∀ c ∈ a.toList ++ b.toList, c.toNat < 128) → a.toLower ≠ b.toLower →
      Compares .string a b .different
  | integers (a b : Decimal) : FitsInteger a.truncated → FitsInteger b.truncated →
      Compares .integer a.write b.write (verdict a.truncated b.truncated)
  | numbers (a b : Decimal) : a.Short → b.Short →
      Compares .number a.write b.write
        (verdict (a.unscaled * 10 ^ b.decimals.length) (b.unscaled * 10 ^ a.decimals.length))
  | notNumeric (t : ValueType) (a b : String) (v : Verdict) : t = .integer ∨ t = .number →
      NotNumeric a ∨ NotNumeric b → Compares .string a b v → Compares t a b v
  | sameVersion (n : Nat) (rest : String) : n ≤ 2147483647 →
      (∀ c ∈ rest.toList, c.isAlphanum = true ∨ c = '.' ∨ c = '-') →
      (∀ c, rest.toList.head? = some c → c.isDigit = false) →
      Compares .version (toString n ++ rest) (toString n ++ rest) .equal
  | versions (before : List Nat) (m n : Nat) (as bs : List Nat) : m ≠ n →
      (∀ x ∈ before ++ m :: n :: (as ++ bs), x ≤ 2147483647) →
      Compares .version (writeVersion (before ++ m :: as)) (writeVersion (before ++ n :: bs)) (verdict m n)

/-- The type by which two values are compared: the one that is set, or the default. -/
def typeOf (set : Option ValueType) (op : Comparison) (a b : String) : ValueType :=
  match set with
  | some t => t
  | none =>
    if op = .eq ∨ op = .ne then .string
    else if '.' ∈ a.toList ∨ '.' ∈ b.toList then .number
    else .integer

/-! ## Node attributes -/

/-- Where the reference value comes from: `literal`, `param` or `meta`. -/
inductive Source where
  | literal
  | param
  | metaAttribute

/-- The test that an `expression` makes. -/
inductive Test where
  | defined
  | notDefined
  | compare (op : Comparison) (type : Option ValueType) (value : String) (source : Option Source)

/-- The element `expression`; `name` is its `attribute`, a word of Lean's. -/
structure AttributeExpression where
  name : String
  test : Test

/-- What an `expression` is evaluated with: the attributes of a node, the parameters and meta-attributes of
a resource, and the parts of the resource's ID that the submatches of an `rsc-pattern` matched, in order
(empty where there is no such pattern). Outside a location constraint `parameter` and `metaAttribute` are
`none` for every name. -/
structure Situation where
  nodeAttribute : String → Option String
  parameter : String → Option String
  metaAttribute : String → Option String
  submatches : List String

/-- The reference value; `none` if the resource has none of that name. -/
def Situation.reference (s : Situation) (value : String) : Option Source → Option String
  | none | some .literal => some value
  | some .param => s.parameter value
  | some .metaAttribute => s.metaAttribute value

/-- A text with `%1` to `%9` replaced by the submatches; `none` if it has a `%0`, or a `%N` for which there
is no submatch. -/
def expand (submatches : List String) : List Char → Option (List Char)
  | '%' :: d :: rest =>
    if d.isDigit then do
      if d = '0' then none
      let value ← submatches[d.toNat - '1'.toNat]?
      return value.toList ++ (← expand submatches rest)
    else return '%' :: (← expand submatches (d :: rest))
  | c :: rest => return c :: (← expand submatches rest)
  | [] => some []

/-- `eval` evaluates an `expression` as documented, as far as that says what the answer is.

It allows `attribute="cpu_mips" operation="lt" value="3000"` to be satisfied on a node where the attribute is
1234, and forbids it where it is 5678 (the documentation's example), and also where it is 20000, which is
less only as a string. Of `eq` and `ne` it asks that just one is satisfied if there are two values, and so that
both evaluations come to an end, whatever the texts and the type are; also where it leaves open which
(`Web` and `web`). For an attribute whose value is the empty text it forbids that `operation="eq"
value=""` is not satisfied. It says nothing about `eq` for a node without the attribute. -/
def IsAttributeEvaluator (eval : AttributeExpression → Situation → Option Bool) : Prop :=
  ∀ (e : AttributeExpression) (s : Situation) (name : List Char),
    expand s.submatches e.name.toList = some name →
    let actual := s.nodeAttribute (String.ofList name)
    (∀ type value source a b, actual = some a → s.reference value source = some b →
      ∃ answer, eval { e with test := .compare .eq type value source } s = some answer ∧
        eval { e with test := .compare .ne type value source } s = some (!answer)) ∧
    match e.test with
    | .defined => eval e s = some actual.isSome
    | .notDefined => eval e s = some actual.isNone
    | .compare op type value source =>
      ∀ a b v answer, actual = some a → s.reference value source = some b →
        Compares (typeOf type op a b) a b v → op.decide v = some answer → eval e s = some answer

/-! ## Resources and operations -/

/-- The agent of a resource, for example `ocf:heartbeat:IPaddr2`, or `stonith:fence_xvm`, which has no
provider. -/
structure Agent where
  standard : String
  provider : Option String
  type : String

/-- The element `rsc_expression`; `class` is a word of Lean's. -/
structure ResourceExpression where
  standard : Option String := none
  provider : Option String := none
  type : Option String := none

/-- `eval` evaluates an `rsc_expression` as documented. That it is satisfied if everything that is set
matches is our reading: the documentation has only the other direction, and examples. So is that to match is
to be the same text, in the same case.

It allows `class="stonith" type="fence_xvm"` to be satisfied for `stonith:fence_xvm`, and forbids it for
`ocf:heartbeat:IPaddr2`. -/
def IsResourceEvaluator (eval : ResourceExpression → Agent → Option Bool) : Prop :=
  ∀ (e : ResourceExpression) (a : Agent), ∃ b, eval e a = some b ∧
    (b = true ↔ (∀ x ∈ e.standard, a.standard = x) ∧ (∀ x ∈ e.provider, a.provider = some x) ∧
      (∀ x ∈ e.type, a.type = x))

/-- The units of a timeout: the microseconds in one of each. -/
def units : List (String × Nat) :=
  [("", 1000000), ("s", 1000000), ("sec", 1000000), ("ms", 1000), ("msec", 1000), ("us", 1), ("usec", 1),
   ("m", 60000000), ("min", 60000000), ("h", 3600000000), ("hr", 3600000000)]

/-- The text is a timeout of so many milliseconds: a number with a unit, or none, and spaces before and
after the number. A number of microseconds that is no whole number of milliseconds is left open, as is more
than 32 bits hold ("approximately 49 days"). -/
def IsTimeout (text : String) (milliseconds : Nat) : Prop :=
  ∃ (before after n : Nat), ∃ unit ∈ units,
    text = String.ofList (List.replicate before ' ') ++ toString n ++
      String.ofList (List.replicate after ' ') ++ unit.1 ∧
    n * unit.2 = milliseconds * 1000 ∧ milliseconds < 2 ^ 32

/-- The element `op_expression`. -/
structure OperationExpression where
  name : String
  interval : Option String := none

/-- `eval e name interval` evaluates an `op_expression` as documented for an operation with that name and an
interval of so many milliseconds. Here, too, that nothing else is asked for is our reading.

It allows `name="monitor" interval="10s"` to be satisfied for a monitor every 10 seconds, also if the
interval is written `10000ms`, and forbids it for one every 20 seconds and for a start. -/
def IsOperationEvaluator (eval : OperationExpression → String → Nat → Option Bool) : Prop :=
  ∀ (e : OperationExpression) (name : String) (interval : Nat),
    (e.name ≠ name → eval e name interval = some false) ∧
    (e.name = name → e.interval = none → eval e name interval = some true) ∧
    (e.name = name → ∀ text ms, e.interval = some text → IsTimeout text ms →
      eval e name interval = some (ms == interval))

end PcmkVerif.Spec.Rule
