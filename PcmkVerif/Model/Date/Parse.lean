-- SPDX-License-Identifier: GPL-2.0-or-later
import PcmkVerif.Model.Score
import PcmkVerif.Model.Date.Arith

/-!
# Dates and times: reading texts

The parsers of `lib/common/iso8601.c`. They rest on `sscanf` with unsigned 32-bit numbers, which
skips white space before a number, accepts a sign, and turns a negative number around 2^32. Texts
are lists of characters; `pcmk-model` only passes ASCII text without NUL whose numbers fit a C
`int`.
-/

namespace PcmkVerif.Model.Date

/-- Read a number at the start of a text: its value and the rest, `none` if there is none. At most
`width` characters, the sign among them, are read.

upstream: C library `sscanf` (`%u` with a width, in the C locale), used by
lib/common/iso8601.c:parse_date -/
def scanUnsigned (width : Nat) (text : List Char) : Option (Nat × List Char) :=
  let text := text.dropWhile isCSpace
  let signed := splitSign text
  let width := width - (text.length - signed.2.length)
  let digits := (signed.2.take width).takeWhile Char.isDigit
  if digits.isEmpty then none
  else
    let value := Nat.ofDigitChars 10 digits 0
    some (if signed.1 then (2 ^ 32 - value) % 2 ^ 32 else value, signed.2.drop digits.length)

/-- What stands between the numbers of a format, and the width of the number after it.

upstream: C library `sscanf` (its format) -/
structure Field where
  before : List Char
  width : Nat

/-- Read numbers in a format, as far as the text has them: the numbers read.

upstream: C library `sscanf`, used by lib/common/iso8601.c:parse_date -/
def scanFields : List Field → List Char → List Nat
  | [], _ => []
  | f :: rest, text =>
    if f.before.isPrefixOf text then
      match scanUnsigned f.width (text.drop f.before.length) with
      | some (n, text) => n :: scanFields rest text
      | none => []
    else []

/-- A width that no text reaches, for a number without a width in the format.

upstream: C library `sscanf` (`%u`) -/
def anyWidth : Nat := 1000000

/-- The seconds of a time of day, `none` if it is refused. Up to 24:00:00, which gives a whole day.
Numbers that are missing are 0, and an empty text is midnight, because `sscanf` then returns `EOF`
and only 0 is taken for a failure.

upstream: lib/common/iso8601.c:crm_time_parse_sec @ Pacemaker-2.1.11 -/
def parseSeconds (text : List Char) : Option Int :=
  let colons := scanFields [⟨[], anyWidth⟩, ⟨[':'], anyWidth⟩, ⟨[':'], anyWidth⟩] text
  let fields :=
    if colons.length = 1 then scanFields [⟨[], 2⟩, ⟨[], 2⟩, ⟨[], 2⟩] text else colons
  if fields.isEmpty ∧ ¬ (text.dropWhile isCSpace).isEmpty then none
  else
    let hour := fields.getD 0 0
    let minute := fields.getD 1 0
    let second := fields.getD 2 0
    if hour ≥ 24 ∧ ¬ (hour = 24 ∧ minute = 0 ∧ second = 0) then none
    else if minute ≥ 60 ∨ second ≥ 60 then none
    else some (hour * hourSeconds + minute * 60 + second)

/-- The distance from UTC that a time without one gets, from that of the node's clock: whole hours,
and the minutes beyond them, whose sign is lost west of UTC.

upstream: lib/common/iso8601.c:crm_time_parse_offset @ Pacemaker-2.1.11 (for a null `offset_str`) -/
def localOffset (clock : Int) : Int :=
  let hours := clock.tdiv hourSeconds
  let minutes := (clock - hourSeconds * hours).tdiv 60
  hourSeconds * hours + 60 * (if hours < 0 ∧ minutes < 0 then -minutes else minutes)

/-- The distance from UTC that a text gives; 0 for one that is none, `none` if it is refused.

upstream: lib/common/iso8601.c:crm_time_parse_offset @ Pacemaker-2.1.11 (for a text) -/
def parseOffset : List Char → Option Int
  | '+' :: rest => parseSeconds rest
  | '-' :: rest => (parseSeconds rest).map (- ·)
  | c :: rest => if c.isDigit then parseSeconds (c :: rest) else some 0
  | [] => some 0

/-- Put a time of day, with or without a distance from UTC, on a date: the distance is looked for at
the first `Z`, or after the first space.

upstream: lib/common/iso8601.c:crm_time_parse @ Pacemaker-2.1.11 -/
def parseTime (clock : Int) (text : List Char) (date : Time) : Option Time := do
  let seconds ← parseSeconds text
  let offset ←
    if 'Z' ∈ text then some 0
    else if ' ' ∈ text then parseOffset ((text.dropWhile (· ≠ ' ')).dropWhile isCSpace)
    else some (localOffset clock)
  let t := { date with seconds := seconds, offset := offset }
  if seconds = daySeconds then some (addDays { t with seconds := 0 } 1) else some t

/-- A C `int` from an unsigned number below 2^32.

upstream: lib/common/iso8601.c:parse_date @ Pacemaker-2.1.11 (its conversions) -/
def toCInt (n : Nat) : Int := if n < 2 ^ 31 then n else n - 2 ^ 32

/-- The date at the start of a text, `none` if it is refused: year, month and day; or year and day
of the year; or year, week and weekday, each with dashes, the first also as eight digits. A year and
a month without a day read as a year and a day of the year.

upstream: lib/common/iso8601.c:parse_date @ Pacemaker-2.1.11 (its `sscanf`s) -/
def parseDay (text : List Char) : Option Time :=
  let dash := ['-']
  let calendar := scanFields [⟨[], anyWidth⟩, ⟨dash, anyWidth⟩, ⟨dash, anyWidth⟩] text
  let calendar :=
    if calendar.length = 1 then scanFields [⟨[], 4⟩, ⟨[], 2⟩, ⟨[], 2⟩] text else calendar
  let ordinal := scanFields [⟨[], anyWidth⟩, ⟨dash, anyWidth⟩] text
  let week := scanFields [⟨[], anyWidth⟩, ⟨['-', 'W'], anyWidth⟩, ⟨dash, anyWidth⟩] text
  match calendar, ordinal, week with
  | [y, m, d], _, _ =>
    if 1 ≤ m ∧ m ≤ 12 ∧ 1 ≤ y ∧ y < 2 ^ 31 ∧ 1 ≤ d ∧ d ≤ monthDays m y then
      some { year := y, day := ordinalDay y m d, seconds := 0, offset := 0 }
    else none
  | _, [y, d], _ =>
    if 1 ≤ y ∧ y < 2 ^ 31 ∧ 1 ≤ d ∧ d ≤ yearDays y then
      some { year := y, day := d, seconds := 0, offset := 0 }
    else none
  | _, _, [y, w, d] =>
    let year := toCInt y
    if 1 ≤ w ∧ w ≤ weeksInYear year ∧ 1 ≤ d ∧ d ≤ 7 then
      let jan1 := january1Weekday year
      let start : Time := { year := year, day := 0, seconds := 0, offset := 0 }
      let weeks := addDays start ((w - 1) * 7)
      some (addDays (addDays weeks (if jan1 ≤ 4 then 1 - jan1 else 8 - jan1)) d)
    else none
  | _, _, _ => none

/-- Whether a text is a time without a date, which means the current date.

upstream: lib/common/iso8601.c:parse_date @ Pacemaker-2.1.11 -/
def isTimeOnly (text : List Char) : Bool := text[0]? = some 'T' || text[2]? = some ':'

/-- Whether a text stands for the Unix epoch.

upstream: lib/common/iso8601.c:parse_date @ Pacemaker-2.1.11 (and `PCMK__VALUE_EPOCH`) -/
def isEpoch (text : List Char) : Bool :=
  strEqCasei (text.take 5) "epoch".toList &&
    (match text.drop 5 with | [] => true | c :: _ => c = '/' || isCSpace c)

/-- Read a date, with a time or without, on a node whose clock is `clock` seconds ahead of UTC;
`none` if it is refused. Not for a time without a date (`isTimeOnly`).

upstream: lib/common/iso8601.c:parse_date @ Pacemaker-2.1.11 -/
def parseDate (clock : Int) (text : List Char) : Option Time :=
  if isEpoch text then some { year := 1970, day := 1, seconds := 0, offset := 0 }
  else do
    let date ← parseDay text
    let rest := text.dropWhile fun c => c.isDigit || c = '-' || c = 'W'
    let t ← match rest with
      | ' ' :: time | 'T' :: time => parseTime clock time date
      | _ => some date
    if isSensible t then some t else none

/-- Read the number at the start of a text, with a sign, or a colon that means nothing: its value and
the rest. At most ten digits, and none beyond a C `int`.

upstream: lib/common/iso8601.c:parse_int @ Pacemaker-2.1.11 (without the `T`, which its caller takes) -/
def parseInt (text : List Char) : Option (Int × List Char) :=
  let signed : Bool × List Char := match text with
    | ':' :: rest => (false, rest)
    | _ => splitSign text
  let digits := (signed.2.take 10).takeWhile Char.isDigit
  let value : Int := Nat.ofDigitChars 10 digits 0
  if digits.isEmpty ∨ value > lastYear then none
  else some (if signed.1 then -value else value, signed.2.drop digits.length)

/-- Add an amount of a unit to a duration, `none` if the unit is none or the sum no C `int`.

upstream: lib/common/iso8601.c:crm_time_parse_duration @ Pacemaker-2.1.11 (its `switch`) -/
def addUnit (isTime : Bool) (d : Duration) (n : Int) (unit : Char) : Option Duration :=
  let fits (x : Int) : Bool := -2147483648 ≤ x && x ≤ 2147483647
  let days (x : Int) := if fits (d.days + x) then some { d with days := d.days + x } else none
  let seconds (x : Int) :=
    if fits (d.seconds + x) then some { d with seconds := d.seconds + x } else none
  match unit with
  | 'Y' => some { d with years := n }
  | 'M' => if isTime then seconds (n * 60) else some { d with months := n }
  | 'W' => days (n * 7)
  | 'D' => days n
  | 'H' => seconds (n * hourSeconds)
  | 'S' => seconds n
  | _ => none

/-- Read the amounts and units of a duration, to the end of the text, a slash or white space. `fuel`
is a bound of the length of the text.

upstream: lib/common/iso8601.c:crm_time_parse_duration @ Pacemaker-2.1.11 (its loop) -/
def parseUnits : (fuel : Nat) → (isTime : Bool) → Duration → List Char → Option Duration
  | 0, _, d, _ => some d
  | _, _, d, [] => some d
  | fuel + 1, isTime, d, c :: rest =>
    if c = '/' || isCSpace c then some d
    else if c = 'T' then parseUnits fuel true d rest
    else
      match parseInt (c :: rest) with
      | some (n, unit :: rest) => (addUnit isTime d n unit).bind (parseUnits fuel isTime · rest)
      | _ => none

/-- Read a duration, `none` if it is refused: one that comes to nothing at all is (`P0D`).

upstream: lib/common/iso8601.c:crm_time_parse_duration @ Pacemaker-2.1.11 -/
def parseDuration : List Char → Option Duration
  | 'P' :: rest =>
    match parseUnits (rest.length + 1) false {} rest with
    | some d => if d = {} then none else some d
    | none => none
  | _ => none

end PcmkVerif.Model.Date
