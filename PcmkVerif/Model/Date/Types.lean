-- SPDX-License-Identifier: GPL-2.0-or-later
import PcmkVerif.Model.Basic

/-!
# Dates, times and durations: the data

Upstream one struct, `crm_time_s`, holds both a date/time and a duration; here they are two types,
each with the members that mean something for it. The members are C `int`s upstream and `Int`s here.
-/

namespace PcmkVerif.Model.Date

/-- A date/time: the year, the day of the year (from 1), the seconds of the day, and the seconds
that the clock it is read from is ahead of UTC.

upstream: lib/common/iso8601.c:crm_time_s @ Pacemaker-2.1.11 (without `months` and `duration`) -/
structure Time where
  year : Int
  day : Int
  seconds : Int
  offset : Int
  deriving Repr, DecidableEq, Inhabited

/-- A duration: numbers of years, months, days and seconds, each of any sign.

upstream: lib/common/iso8601.c:crm_time_s @ Pacemaker-2.1.11 (without `offset` and `duration`) -/
structure Duration where
  years : Int := 0
  months : Int := 0
  days : Int := 0
  seconds : Int := 0
  deriving Repr, DecidableEq, Inhabited

/-- The seconds of a day.

upstream: lib/common/iso8601.c:DAY_SECONDS @ Pacemaker-2.1.11 -/
def daySeconds : Int := 86400

/-- The seconds of an hour.

upstream: lib/common/iso8601.c:HOUR_SECONDS @ Pacemaker-2.1.11 -/
def hourSeconds : Int := 3600

end PcmkVerif.Model.Date
