-- SPDX-License-Identifier: GPL-2.0-or-later
import PcmkVerif.Model.Date.Types
import PcmkVerif.Model.Date.Calendar
import PcmkVerif.Model.Date.Arith
import PcmkVerif.Model.Date.Parse

/-!
# Dates and times (`lib/common/iso8601.c`)

A model of how Pacemaker computes with dates: its data (`Types`), the calendar (`Calendar`), adding
to a date/time and comparing two (`Arith`), and reading them from texts (`Parse`).
-/
