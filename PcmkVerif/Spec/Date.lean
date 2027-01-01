-- SPDX-License-Identifier: GPL-2.0-or-later
/-!
# Dates and times

What *Pacemaker Explained* (2.1.11) says about dates and times:

* "Configuration Value Types", `ISO 8601`: "An ISO 8601 date/time", with a link to
  <https://en.wikipedia.org/wiki/ISO_8601>;
* the same, `epoch_time`: "Time as the integer number of seconds since the Unix epoch,
  `1970-01-01 00:00:00 +0000 (UTC)`";
* "Specifying When Recurring Actions are Performed": "The value specified for `interval` and
  `interval-origin` can be any date/time conforming to the ISO8601 standard";
* "Rules", in the example "Schedule a maintenance window for 9 to 11 p.m. CDT Sept. 20, 2019":
  `start="2019-09-20 21:00:00 -05:00"`. (CDT is 5 hours behind UTC.)

Two forms are stated here, both with a calendar date, a time of day and the distance from UTC:

* as ISO 8601 writes it in full, `2024-03-01T09:30:00Z` or `2024-03-01T09:30:00+09:00`. No example in
  the documentation has this form. That it is read rests on "any date/time conforming", said of
  `interval-origin`; that this holds wherever the documentation asks for "an ISO 8601 date/time",
  also in a rule, is **our reading**;
* as the example writes it, `2024-03-01 09:30:00 +09:00`, which is not ISO 8601 (it has spaces, and
  none of the standard's forms has). The title of the example says which instant it means.

The documentation also uses dates without a time (`2005-03-01`, `2005-001`, `2021-W01-1`) and times
without the distance from UTC (`2005-03-31T23:59:59`). They are left open here, not because it does
not speak of them, but because it does not say in which time zone they are meant, so that the
instant they name is not documented.

Left open too is what the standard restricts, or has changed between its editions: years before
1583 (only by agreement between the parties), the time `24:00:00`, leap seconds (`23:59:60`), and a
distance of zero written `-00:00`.
-/

namespace PcmkVerif.Spec.Date

/-- Whether a year of the Gregorian calendar has a 29 February. -/
def isLeap (year : Nat) : Bool := year % 4 == 0 && (year % 100 != 0 || year % 400 == 0)

/-- The number of days of a year. -/
def daysInYear (year : Nat) : Nat := if isLeap year then 366 else 365

/-- The number of days of a month (1 to 12) of a year; 0 for another number. -/
def daysInMonth (year : Nat) : Nat → Nat
  | 1 | 3 | 5 | 7 | 8 | 10 | 12 => 31
  | 4 | 6 | 9 | 11 => 30
  | 2 => if isLeap year then 29 else 28
  | _ => 0

/-- The days from 1 January of year 1 to 1 January of `year`. -/
def daysBeforeYear (year : Nat) : Nat :=
  ((List.range (year - 1)).map fun i => daysInYear (i + 1)).sum

/-- The days from 1 January to the first day of a month in the same year. -/
def daysBeforeMonth (year month : Nat) : Nat :=
  ((List.range (month - 1)).map fun i => daysInMonth year (i + 1)).sum

/-- A calendar date and a time of day. -/
structure DateTime where
  year : Nat
  month : Nat
  day : Nat
  hour : Nat
  minute : Nat
  second : Nat

/-- The date exists in the Gregorian calendar, in a year that ISO 8601 writes with four digits
without an agreement, and the time of day is an ordinary one. -/
def DateTime.Valid (t : DateTime) : Prop :=
  1583 ≤ t.year ∧ t.year ≤ 9999 ∧ 1 ≤ t.month ∧ t.month ≤ 12 ∧
  1 ≤ t.day ∧ t.day ≤ daysInMonth t.year t.month ∧ t.hour < 24 ∧ t.minute < 60 ∧ t.second < 60

/-- How a date/time says its distance from UTC: `Z` for none, or hours and minutes ahead of UTC
(`+09:00`) or behind it (`-03:30`). -/
inductive Zone where
  | utc
  | ahead (hours minutes : Nat)
  | behind (hours minutes : Nat)

/-- The distance is less than a day, and a distance of zero is not written as behind UTC. -/
def Zone.Valid : Zone → Prop
  | .utc => True
  | .ahead h m => h < 24 ∧ m < 60
  | .behind h m => h < 24 ∧ m < 60 ∧ 0 < h + m

/-- The seconds that a clock at this distance is ahead of UTC. -/
def Zone.seconds : Zone → Int
  | .utc => 0
  | .ahead h m => 3600 * h + 60 * m
  | .behind h m => -(3600 * h + 60 * m)

/-- The instant a date/time names, as the documentation's `epoch_time`: the seconds since
1970-01-01 00:00:00 UTC, negative before it. Every day counts 86,400 seconds: leap seconds are not
counted, as in the time of POSIX systems. That is our reading of "the Unix epoch"; the seconds that
really passed since then are some more. -/
def instant (t : DateTime) (z : Zone) : Int :=
  86400 * ((daysBeforeYear t.year + daysBeforeMonth t.year t.month + t.day : Int)
    - (daysBeforeYear 1970 + 1))
  + 3600 * t.hour + 60 * t.minute + t.second - z.seconds

/-- A number below 100 in two digits. -/
def twoDigits (n : Nat) : String := toString (n / 10) ++ toString (n % 10)

/-- A distance from UTC as ISO 8601 writes it: `Z`, `+09:00`, `-03:30`. -/
def Zone.write : Zone → String
  | .utc => "Z"
  | .ahead h m => "+" ++ twoDigits h ++ ":" ++ twoDigits m
  | .behind h m => "-" ++ twoDigits h ++ ":" ++ twoDigits m

/-- A date/time as ISO 8601 writes it in full, for example `2024-03-01T09:30:00+09:00`. (Valid
years have four digits.) -/
def write (t : DateTime) (z : Zone) : String :=
  toString t.year ++ "-" ++ twoDigits t.month ++ "-" ++ twoDigits t.day ++ "T" ++
    twoDigits t.hour ++ ":" ++ twoDigits t.minute ++ ":" ++ twoDigits t.second ++ z.write

/-- A date/time as the documentation's example of a maintenance window writes it, for example
`2024-03-01 09:30:00 +09:00`. -/
def writeSpaced (t : DateTime) (z : Zone) : String :=
  toString t.year ++ "-" ++ twoDigits t.month ++ "-" ++ twoDigits t.day ++ " " ++
    twoDigits t.hour ++ ":" ++ twoDigits t.minute ++ ":" ++ twoDigits t.second ++ " " ++ z.write

/-- `read` reads date/times with their distance from UTC as the instants they name, wherever they are
read. `read localOffset s` is the instant read from `s` (`none` if it is refused) on a node whose
clock shows `localOffset` seconds ahead of UTC.

It allows `2024-03-01T09:30:00+09:00` to be read as 00:30:00 UTC on a node in any time zone. It
forbids refusing that text, and reading it as 09:30:00 of the node's own time zone. -/
structure IsDateReader (read : Int → String → Option Int) : Prop where
  /-- The form of ISO 8601. -/
  complete : ∀ localOffset t z, t.Valid → z.Valid → read localOffset (write t z) = some (instant t z)
  /-- The form of the documentation's example, whose distance from UTC is in hours and minutes. -/
  spaced : ∀ localOffset t z, t.Valid → z.Valid → z ≠ .utc →
    read localOffset (writeSpaced t z) = some (instant t z)

end PcmkVerif.Spec.Date
