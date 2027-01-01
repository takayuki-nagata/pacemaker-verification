-- SPDX-License-Identifier: GPL-2.0-or-later
import PcmkVerif.Model.Rule.Range
import PcmkVerif.Model.Rule.Types

/-!
# Rules: comparing two values

How the value of a node attribute is compared with a reference value (`pcmk__cmp_by_type`): as strings,
integers, numbers or versions. A comparison gives a negative number, 0 or a positive one.

Numbers are exact here, and doubles upstream. `pcmk-model` answers `unsupported` unless both have at most 15
digits and small exponents (`Number.Plain`), which is where the two agree.
-/

namespace PcmkVerif.Model.Rule

/-- -1, 0 or 1.

upstream: lib/common/rules.c:pcmk__cmp_by_type @ Pacemaker-2.1.11 (its comparisons of two numbers) -/
def threeWay (a b : Int) : Int := if a < b then -1 else if a > b then 1 else 0

/-- Compare two texts without regard to upper and lower case.

upstream: C library `strcasecmp` (C locale; only the sign of its result) -/
def compareCasei : List Char → List Char → Int
  | [], [] => 0
  | [], _ :: _ => -1
  | _ :: _, [] => 1
  | a :: as, b :: bs =>
    let order := threeWay a.toLower.toNat b.toLower.toNat
    if order = 0 then compareCasei as bs else order

/-! ## Numbers -/

/-- What a text is read as: refused, not a number ("nan"), an infinity, or `mantissa * 10 ^ exponent`.

upstream: lib/common/strings.c:pcmk__scan_double @ Pacemaker-2.1.11 -/
inductive Number where
  | refused
  | nan
  | infinite (negative : Bool)
  | finite (mantissa exponent : Int)
  deriving Repr, DecidableEq

/-- The exponent at the start of a text, with its `e`, and its characters; 0 and none if there is none.

upstream: C library `strtod` (its exponent) -/
def readExponent : List Char → Int × List Char
  | e :: rest =>
    let signed := splitSign rest
    let digits := signed.2.takeWhile Char.isDigit
    if (e = 'e' ∨ e = 'E') ∧ digits ≠ [] then
      let n : Int := Nat.ofDigitChars 10 digits 0
      (if signed.1 then -n else n, rest.take (rest.length - signed.2.length) ++ digits)
    else (0, [])
  | [] => (0, [])

/-- The digits after a decimal point, if there is one, and what follows them.

upstream: C library `strtod` (its decimals) -/
def readDecimals : List Char → List Char × List Char
  | '.' :: rest => (rest.takeWhile Char.isDigit, rest.dropWhile Char.isDigit)
  | rest => ([], rest)

/-- Read the number at the start of a text; what follows it is ignored. A zero that is written with anything but
`0`, `.`, `e` and `E` is refused. Hexadecimal numbers are not modeled.

upstream: lib/common/strings.c:pcmk__scan_double @ Pacemaker-2.1.11 (and the C library's `strtod`) -/
def scanNumber (text : List Char) : Number :=
  let unsigned := (splitSign (text.dropWhile isCSpace)).2
  let negative := (splitSign (text.dropWhile isCSpace)).1
  let whole := unsigned.takeWhile Char.isDigit
  let decimals := (readDecimals (unsigned.dropWhile Char.isDigit)).1
  let afterNumber := (readDecimals (unsigned.dropWhile Char.isDigit)).2
  if whole = [] ∧ decimals = [] then
    let word := (unsigned.take 3).map Char.toLower
    if word = ['i', 'n', 'f'] then .infinite negative
    else if word = ['n', 'a', 'n'] then .nan
    else .refused
  else
    let exponent := readExponent afterNumber
    let mantissa : Int := Nat.ofDigitChars 10 (whole ++ decimals) 0
    if mantissa = 0 ∧ (unsigned.length ≠ text.length ∨ exponent.2.any (· ≠ '0')) then .refused
    else .finite (if negative then -mantissa else mantissa) (exponent.1 - decimals.length)

/-- Compare two numbers that were read; 0 if one is not a number.

upstream: lib/common/rules.c:pcmk__cmp_by_type @ Pacemaker-2.1.11 (the type `number`) -/
def compareNumbers : Number → Number → Int
  | .infinite a, .infinite b => threeWay (if a then -1 else 1) (if b then -1 else 1)
  | .infinite a, .finite _ _ => if a then -1 else 1
  | .finite _ _, .infinite b => if b then 1 else -1
  | .finite m e, .finite n f => threeWay (m * 10 ^ (e - min e f).toNat) (n * 10 ^ (f - min e f).toNat)
  | _, _ => 0

/-- Exact numbers like this compare as their doubles do: 15 digits, and an exponent far from the bounds.

upstream: none (the limit of what is modeled) -/
def Number.Plain : Number → Bool
  | .finite m e => m.natAbs < 10 ^ 15 && e.natAbs ≤ 250
  | _ => true

/-! ## Versions -/

/-- A 64-bit integer as a C `int`.

upstream: lib/common/utils.c:version_helper @ Pacemaker-2.1.11 (its cast, as GCC defines it) -/
def castInt (n : Int) : Int := (n + 2 ^ 31) % 2 ^ 32 - 2 ^ 31

/-- Skip one dot; a version of which nothing is left is used up.

upstream: lib/common/utils.c:compare_version @ Pacemaker-2.1.11 -/
def skipDot : List Char → Option (List Char)
  | [] | ['.'] => none
  | '.' :: rest => some rest
  | rest => some rest

/-- The number that the rest of a version counts as, and what is left after it.

upstream: lib/common/utils.c:compare_version @ Pacemaker-2.1.11 (and `version_helper`) -/
def versionPart : Option (List Char) → Int × Option (List Char)
  | none => (0, none)
  | some [] => (-1, none)
  | some text =>
    match scanLL text with
    | .ok n => (castInt n, skipDot (afterInteger text))
    | .einval => (0, skipDot text)
    | .erange => (if (splitSign (text.dropWhile isCSpace)).1 then 0 else -1, skipDot (afterInteger text))

/-- How much is left of a version.

upstream: none (for the termination of `compareRests`) -/
def restSize : Option (List Char) → Nat
  | none => 0
  | some text => text.length + 1

/-- Compare what is left of two versions; `none` if that never comes to an end, which is so once neither
version is read any further.

upstream: lib/common/utils.c:compare_version @ Pacemaker-2.1.11 (its loop) -/
def compareRests (a b : Option (List Char)) : Option Int :=
  if a = none ∧ b = none then some 0
  else if (versionPart a).1 < (versionPart b).1 then some (-1)
  else if (versionPart b).1 < (versionPart a).1 then some 1
  else if _h : restSize (versionPart a).2 + restSize (versionPart b).2 < restSize a + restSize b then
    compareRests (versionPart a).2 (versionPart b).2
  else none
termination_by restSize a + restSize b

/-! ## By type -/

/-- Compare two values by a type; `none` if that never comes to an end.

upstream: lib/common/rules.c:pcmk__cmp_by_type @ Pacemaker-2.1.11 (for values that are there) -/
def compareTexts (type : ComparedAs) (a b : List Char) : Option Int :=
  match type with
  | .string => some (compareCasei a b)
  | .integer =>
    match scanLL a, scanLL b with
    | .ok m, .ok n => some (threeWay m n)
    | _, _ => some (compareCasei a b)
  | .number =>
    if scanNumber a = .refused ∨ scanNumber b = .refused then some (compareCasei a b)
    else some (compareNumbers (scanNumber a) (scanNumber b))
  | .version => compareRests (some a) (some b)
  | .unknown => some 0

/-- Compare two values that may be missing: one that is there is greater than none.

upstream: lib/common/rules.c:pcmk__cmp_by_type @ Pacemaker-2.1.11 -/
def compareByType (type : ComparedAs) : Option (List Char) → Option (List Char) → Option Int
  | none, none => some 0
  | some _, none => some 1
  | none, some _ => some (-1)
  | some a, some b => compareTexts type a b

end PcmkVerif.Model.Rule
