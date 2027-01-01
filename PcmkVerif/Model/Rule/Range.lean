-- SPDX-License-Identifier: GPL-2.0-or-later
import PcmkVerif.Model.Score

/-!
# Rules: reading a range of numbers
-/

namespace PcmkVerif.Model.Rule

/-- What follows the integer that `scanLL` reads at the start of a text.

upstream: lib/common/strings.c:scan_ll @ Pacemaker-2.1.11 (its `end_text`, where it reads a number) -/
def afterInteger (cs : List Char) : List Char :=
  (splitSign (cs.dropWhile isCSpace)).2.dropWhile Char.isDigit

/-- Read a text that is an integer as a whole.

upstream: lib/common/strings.c:pcmk__parse_ll_range @ Pacemaker-2.1.11 (its calls of `scan_ll`) -/
def wholeInteger (cs : List Char) : Option Int :=
  match scanLL cs with
  | .ok n => if afterInteger cs = [] then some n else none
  | _ => none

/-- The value that stands for no limit.

upstream: include/crm/common/strings_internal.h:PCMK__PARSE_INT_DEFAULT @ Pacemaker-2.1.11 -/
def noLimit : Int := -1

/-- Read a range: its lower and upper limit, where `noLimit` is none; `none` if it is refused.

upstream: lib/common/strings.c:pcmk__parse_ll_range @ Pacemaker-2.1.11 -/
def readRange : List Char → Option (Int × Int)
  | [] => none
  | '-' :: rest => (wholeInteger rest).map (noLimit, ·)
  | text =>
    match scanLL text with
    | .ok low =>
      match afterInteger text with
      | [] => some (low, low)
      | ['-'] => some (low, noLimit)
      | '-' :: rest => (wholeInteger rest).map (low, ·)
      | _ => none
    | _ => none

end PcmkVerif.Model.Rule
