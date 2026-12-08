-- SPDX-License-Identifier: GPL-2.0-or-later
import PcmkVerif.Model.Basic

/-!
# Scores

Pacemaker's score arithmetic (`lib/common/scores.c`): the bound `PCMK_SCORE_INFINITY`,
saturating addition, parsing a score from a string and displaying one.

Scores are C `int`s upstream and `Int`s here. The functions below are defined for every
`Int`; `pcmk-model` only accepts arguments in the range of a 32-bit `int`, which is where the
two agree. Strings are handled as lists of characters; `pcmk-model` only passes ASCII strings
without NUL, so that one character is one C `char`.
-/

namespace PcmkVerif.Model

/-- The score that stands for infinity.

upstream: include/crm/common/scores.h:PCMK_SCORE_INFINITY @ Pacemaker-2.1.11 -/
def scoreInfinity : Int := 1000000

/-- The integer values of the scores `red`, `yellow` and `green`. Upstream they are global
variables, 0 unless the scheduler sets them from the node health strategy.

upstream: lib/common/scores.c:pcmk__score_red @ Pacemaker-2.1.11 (and `_yellow`, `_green`) -/
structure HealthScores where
  red : Int := 0
  yellow : Int := 0
  green : Int := 0
  deriving Repr, DecidableEq, Inhabited

/-- Add two scores: `-INFINITY` wins over everything, then `INFINITY`, and a finite sum is
bounded to `±INFINITY`. Arguments beyond the bounds count as the bound.

upstream: lib/common/scores.c:pcmk__add_scores @ Pacemaker-2.1.11

The C code computes `score1 + score2` before any check, so arguments near `INT_MAX` or
`INT_MIN` (for example `INT_MAX + 1`) overflow a signed `int` there, which is undefined
behaviour in C. The sum is used only when both arguments lie strictly between the bounds,
where it cannot overflow; the model computes it exactly and follows the returned value. -/
def addScores (score1 score2 : Int) : Int :=
  let result := score1 + score2
  if score1 ≤ -scoreInfinity ∨ score2 ≤ -scoreInfinity then -scoreInfinity
  else if score1 ≥ scoreInfinity ∨ score2 ≥ scoreInfinity then scoreInfinity
  else if result ≥ scoreInfinity then scoreInfinity
  else if result ≤ -scoreInfinity then -scoreInfinity
  else result

/-- The displayable string of a score: `INFINITY`, `-INFINITY` or the decimal integer
(`%d`).

upstream: lib/common/scores.c:pcmk_readable_score @ Pacemaker-2.1.11
(also `score2char`, which returns a copy of it) -/
def readableScore (score : Int) : String :=
  if score ≥ scoreInfinity then "INFINITY"
  else if score ≤ -scoreInfinity then "-INFINITY"
  else toString score

/-- `isspace` in the C locale: space, `\t`, `\n`, `\v`, `\f`, `\r`.

upstream: C library `isspace` (C locale), used by `strtoll` and `pcmk_parse_score` -/
def isCSpace (c : Char) : Bool :=
  c = ' ' || c = '\t' || c = '\n' || c = '\x0B' || c = '\x0C' || c = '\r'

/-- The range of C's `long long` (64 bits on the platforms Pacemaker runs on).

upstream: C library `LLONG_MIN` -/
def llongMin : Int := -(2 ^ 63)
/-- The range of C's `long long` (64 bits on the platforms Pacemaker runs on).

upstream: C library `LLONG_MAX` -/
def llongMax : Int := 2 ^ 63 - 1

/-- Outcome of scanning an integer: a value, no digits (`EINVAL`) or out of the range of
`long long` (`ERANGE`, which `scan_ll` reports as `EOVERFLOW`).

upstream: lib/common/strings.c:scan_ll @ Pacemaker-2.1.11 (strtoll's `ERANGE` and end pointer) -/
inductive ScanResult where
  | ok (value : Int)
  | einval
  | erange
  deriving Repr, DecidableEq

/-- Split an optional sign off the front: whether it was `-`, and the rest.

upstream: C library `strtoll` (sign handling), used by lib/common/strings.c:scan_ll -/
def splitSign : List Char → Bool × List Char
  | '-' :: r => (true, r)
  | '+' :: r => (false, r)
  | r => (false, r)

/-- The value of a run of decimal digits after an optional minus sign: no digits is
`EINVAL`, a value beyond `long long` is `ERANGE`.

upstream: C library `strtoll` (conversion), used by lib/common/strings.c:scan_ll -/
def scanDigits (negative : Bool) (digits : List Char) : ScanResult :=
  if digits.isEmpty then .einval
  else
    let magnitude : Int := Nat.ofDigitChars 10 digits 0
    let value := if negative then -magnitude else magnitude
    if value < llongMin ∨ value > llongMax then .erange else .ok value

/-- Scan a base-10 `long long` the way `strtoll(text, &end, 10)` does in the C locale:
leading white space, an optional sign, then the longest run of decimal digits; anything
after the digits is ignored.

upstream: lib/common/strings.c:pcmk__scan_ll @ Pacemaker-2.1.11 (and `scan_ll`) -/
def scanLL (cs : List Char) : ScanResult :=
  let signed := splitSign (cs.dropWhile isCSpace)
  scanDigits signed.1 (signed.2.takeWhile Char.isDigit)

/-- Standard Pacemaker return codes that `pcmk_parse_score` can return.

upstream: include/crm/common/results.h:pcmk_rc_ok @ Pacemaker-2.1.11 (and `EINVAL`) -/
inductive Rc where
  | ok
  | einval
  deriving Repr, DecidableEq

/-- ASCII case-insensitive equality, as `strcasecmp` in the C locale.

upstream: lib/common/strings.c:pcmk__strcmp @ Pacemaker-2.1.11 (flag `pcmk__str_casei`) -/
def strEqCasei (a b : List Char) : Bool :=
  a.map Char.toLower == b.map Char.toLower

/-- Parse a score from a string (`none` stands for `NULL`), with a default for a missing or
invalid string. Returns the return code and the score.

upstream: lib/common/scores.c:pcmk_parse_score @ Pacemaker-2.1.11
(the infinity strings: lib/common/utils.c:pcmk_str_is_infinity, pcmk_str_is_minus_infinity) -/
def parseScore (health : HealthScores) (scoreS : Option String) (defaultScore : Int) :
    Rc × Int :=
  let defaultScore := max (min defaultScore scoreInfinity) (-scoreInfinity)
  match scoreS with
  | none => (.ok, defaultScore)
  | some s =>
    let cs := s.toList
    if cs = "-INFINITY".toList then (.ok, -scoreInfinity)
    else if cs = "INFINITY".toList ∨ cs = "+INFINITY".toList then (.ok, scoreInfinity)
    else if strEqCasei cs "red".toList then (.ok, health.red)
    else if strEqCasei cs "yellow".toList then (.ok, health.yellow)
    else if strEqCasei cs "green".toList then (.ok, health.green)
    else
      match scanLL cs with
      | .einval => (.einval, defaultScore)
      | .erange =>
        -- the sign of the first character after the white space decides
        match cs.dropWhile isCSpace with
        | '-' :: _ => (.ok, -scoreInfinity)
        | _ => (.ok, scoreInfinity)
      | .ok v =>
        if v > scoreInfinity then (.ok, scoreInfinity)
        else if v < -scoreInfinity then (.ok, -scoreInfinity)
        else (.ok, v)

/-- The integer value of a score string, 0 for `NULL` or an invalid string.

upstream: lib/common/scores.c:char2score @ Pacemaker-2.1.11 -/
def char2score (health : HealthScores) (score : Option String) : Int :=
  (parseScore health score 0).2

end PcmkVerif.Model
