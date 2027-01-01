-- SPDX-License-Identifier: GPL-2.0-or-later
import PcmkVerif.Cli.Score
import PcmkVerif.Model.Date

/-!
# `pcmk-model`: the requests of dates and times

Operations (`PcmkVerif.Model.Date`):

    date_parse              {"text": string, "clock": int}        -> T | null
    date_duration           {"text": string}                      -> D | null
    date_add                {"time": T, "unit": U, "amount": int} -> T
    date_add_duration       {"time": T, "duration": D}            -> T
    date_subtract_duration  {"time": T, "duration": D}            -> T
    date_compare            {"a": T, "b": T}                      -> -1 | 0 | 1
    date_seconds            {"time": T}                           -> int
    date_calendar           {"time": T}
        -> {"month": int, "day": int, "week_year": int, "week": int, "weekday": int}

where `T` is `{"year", "day", "seconds", "offset"}` (the day of the year, the seconds of the day, and
the seconds ahead of UTC), `D` is `{"years", "months", "days", "seconds"}` and `U` is `"years"`,
`"months"`, `"weeks"`, `"days"`, `"hours"`, `"minutes"` or `"seconds"`. `null` is a text that is
refused. `clock` is how many seconds the clock of the node is ahead of UTC, less than a day.

`unsupported`: a text that is not ASCII without NUL; the text of a date/time that is a time without
a date, or that has a number of 2147483647 or more; a date/time in a year before 1 or after 9999, on
a day that its year does not have, with seconds beyond 24:00:00, or a day or more from UTC; an
amount beyond a C `int`, also after its conversion to days or seconds or after its sign was changed
(which the C code does to the seconds of a duration that it adds, too, to log them); more than a
million months; and months that may lead beyond the last year that a C `int` holds.
-/

namespace PcmkVerif.Cli

open Lean (Json)
open PcmkVerif.Model.Date

def requireSupported (ok : Bool) (reason : String) : Handler Unit :=
  unless ok do throw (.unsupported reason)

/-- A text argument: ASCII without NUL. -/
def textArg (j : Json) (k : String) : Handler (List Char) := do
  match ← strArg j k with
  | some s => pure s.toList
  | none => throw (.error s!"{k}: string expected")

/-- Whether every run of digits in a text is a number below `INT_MAX`. -/
def numbersFit (text : List Char) : Bool :=
  (text.splitBy fun a b => a.isDigit && b.isDigit).all fun run =>
    !(run.all Char.isDigit) || Nat.ofDigitChars 10 run 0 < 2147483647

def timeArg (j : Json) (k : String) : Handler Time := do
  let o ← field j k
  let t : Time := { year := ← intArg o "year", day := ← intArg o "day",
                    seconds := ← intArg o "seconds", offset := ← intArg o "offset" }
  requireSupported (1 ≤ t.year && t.year ≤ 9999 && 1 ≤ t.day && t.day ≤ yearDays t.year
    && 0 ≤ t.seconds && t.seconds ≤ daySeconds && t.offset.natAbs < 86400) s!"{k}: out of range"
  pure t

def durationArg (j : Json) (k : String) : Handler Duration := do
  let o ← field j k
  let d : Duration := { years := ← intArg o "years", months := ← intArg o "months",
                        days := ← intArg o "days", seconds := ← intArg o "seconds" }
  requireSupported (d.months.natAbs ≤ 1000000) s!"{k}: too many months"
  pure d

def timeJson (t : Time) : Json :=
  Json.mkObj [("year", Json.num t.year), ("day", Json.num t.day),
    ("seconds", Json.num t.seconds), ("offset", Json.num t.offset)]

def durationJson (d : Duration) : Json :=
  Json.mkObj [("years", Json.num d.years), ("months", Json.num d.months),
    ("days", Json.num d.days), ("seconds", Json.num d.seconds)]

/-- Whether `months` after `year` stay in years that a C `int` holds. -/
def monthsFit (year months : Int) : Bool := months = 0 || year + months.natAbs / 12 + 1 ≤ lastYear

def fitsInt (n : Int) : Bool := intMin ≤ n && n ≤ intMax

/-- Add an amount of a unit. -/
def addOp (t : Time) (unit : String) (n : Int) : Handler Time := do
  let scaled (f : Time → Int → Time) (by_ : Int) : Handler Time := do
    requireSupported (fitsInt (n * by_)) "the amount overflows a C int"
    pure (f t n)
  match unit with
  | "years" => pure (addYears t n)
  | "months" =>
    requireSupported (n.natAbs ≤ 1000000) "too many months"
    pure (addMonths t n)
  | "weeks" => scaled addWeeks 7
  | "days" => pure (addDays t n)
  | "hours" => scaled addHours 3600
  | "minutes" => scaled addMinutes 60
  | "seconds" => pure (addSeconds t n)
  | _ => throw (.error s!"unit: {unit} is none")

/-- Run one operation on dates and times on its input. -/
def dateOp (op : String) (input : Json) : Handler Json := do
  match op with
  | "date_parse" =>
    let text ← textArg input "text"
    let clock ← intArg input "clock"
    requireSupported (clock.natAbs < 86400) "clock: a day or more from UTC"
    requireSupported (!isTimeOnly text) "a time without a date"
    requireSupported (numbersFit text) "a number beyond a C int"
    pure ((parseDate clock text).elim .null timeJson)
  | "date_duration" =>
    pure ((parseDuration (← textArg input "text")).elim .null durationJson)
  | "date_add" =>
    let unit ← match (← field input "unit").getStr? with
      | .ok s => pure s
      | .error e => throw (.error s!"unit: {e}")
    timeJson <$> addOp (← timeArg input "time") unit (← intArg input "amount")
  | "date_add_duration" =>
    let t ← timeArg input "time"
    let d ← durationArg input "duration"
    requireSupported (d.seconds ≠ intMin) "no C int is its negation, which writes the trace log"
    requireSupported (monthsFit (addYears t d.years).year d.months) "a year beyond a C int"
    pure (timeJson (addDuration t d))
  | "date_subtract_duration" =>
    let t ← timeArg input "time"
    let d ← durationArg input "duration"
    requireSupported ([d.years, d.days, d.seconds].all (· ≠ intMin)) "no C int is its negation"
    requireSupported (monthsFit (addYears t (-d.years)).year d.months) "a year beyond a C int"
    pure (timeJson (subtractDuration t d))
  | "date_compare" =>
    pure (Json.num (compareTimes (← timeArg input "a") (← timeArg input "b")))
  | "date_seconds" => pure (Json.num (sinceEpoch (← timeArg input "time")))
  | "date_calendar" =>
    let t ← timeArg input "time"
    let (month, day) := gregorian t.year t.day
    let (weekYear, week, weekday) := isoWeek t.year t.day
    pure (Json.mkObj [("month", Json.num month), ("day", Json.num day),
      ("week_year", Json.num weekYear), ("week", Json.num week), ("weekday", Json.num weekday)])
  | _ => throw (.unsupported s!"unknown operation: {op}")

end PcmkVerif.Cli
