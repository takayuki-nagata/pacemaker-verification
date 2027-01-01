-- SPDX-License-Identifier: GPL-2.0-or-later
import PcmkVerif.Model.Basic

/-!
# Dates and times: expected properties

Statements of what somebody who writes a date into the configuration would take for granted, though
Pacemaker's documentation does not say it, or only a part of it (which the docstrings quote). They
are **this project's expectations**: they have no authority and were not approved by the maintainer,
so that Pacemaker violates one is an observation, and no proof of a bug ("Expected properties" in
`docs/METHODOLOGY.md`). No fault is involved: each is expected always.

The first two were thought of, in words, before the C code of dates was read, and put in Lean after
it; their docstrings say what the code added to them. The third was added after the code was read, and
because of it.

The properties are the definitions with the prefix `expect`. They do not import the model of dates.
-/

namespace PcmkVerif.Model.Date.Expect

/-- What the properties speak of: some representation of dates and times.

* `real t`: `t` is a date/time that can be written down or that a clock shows;
* `instant t`: the seconds from a fixed moment to the one that `t` names, in whatever time zone;
* `date t`: its year, month and day, as a calendar in the time zone of `t` shows them;
* `compare a b`: negative, zero or positive, as `a` is found earlier, equal or later.

upstream: none (what our expectations are about) -/
structure Times (Time : Type) where
  real : Time → Prop
  instant : Time → Int
  date : Time → Nat × Nat × Nat
  compare : Time → Time → Int

/-- **Times are compared by the instants they name**, whatever time zones they are written in.

The documentation of rules has a date "after", "before", "greater than or equal to" and "less than or
equal to" another (*Pacemaker Explained*, "Date/Time Expressions"); that this is meant of the instants,
across time zones and to the second, is what we add. At the first day of year 1, which has no day
before it in Pacemaker, a violation is not meant.

The harm: a maintenance window that is given in UTC begins or ends at another moment than the same
window given in local time. (A second harm, and the example, were added after the C code was read: the
cluster, woken at the moment the window begins, finds that it has not begun yet.)

Example: finding 19:00:00 -05:00 equal to 00:00:00 UTC of the next day satisfies it; finding it
earlier violates it.

upstream: none (an expectation of ours, beyond the documentation) -/
def expectSameInstant {Time : Type} (c : Times Time) : Prop :=
  ∀ a b, c.real a → c.real b →
    (c.compare a b < 0 ↔ c.instant a < c.instant b) ∧
    (c.compare a b = 0 ↔ c.instant a = c.instant b)

/-- **Adding a positive amount never goes back in time.** `add t n` adds `n` of some unit.

At the end of the range of dates the result may stay where it is. The harm: a window given by its
start and a duration would end before it starts, and never be in effect.

Example: 31 January plus a month giving 29 February satisfies it; giving 1 January violates it.

upstream: none (an expectation of ours, beyond the documentation) -/
def expectAddForward {Time : Type} (c : Times Time) (add : Time → Int → Time) : Prop :=
  ∀ t n, c.real t → 0 < n → c.instant t ≤ c.instant (add t n)

/-- **A number of years later it is the same month and day**, but for 29 February, for which the
property says nothing. `addYears t n` adds `n` years. Years beyond 9999 are left out.

Added after the C code was read, and because of it: it is no independent expectation of the code,
only the statement of what we find surprising there. The documentation says of a duration's `years`
"Number of years to add to the total duration", and gives a start of `2005-001` with one year as "the
current year is 2005"; that the month and day stay for every start is what we add. The harm: a
window of a year, or one renewed every year, ends a day late or early.

Example: 1 March 2024 plus a year giving 1 March 2025 satisfies it; 2 March 2025 violates it.

upstream: none (an expectation of ours, beyond the documentation) -/
def expectYearKeepsDate {Time : Type} (c : Times Time) (addYears : Time → Int → Time) : Prop :=
  ∀ t (n : Nat) y m d, c.real t → c.date t = (y, m, d) → ¬ (m = 2 ∧ d = 29) → y + n ≤ 9999 →
    c.date (addYears t n) = (y + n, m, d)

end PcmkVerif.Model.Date.Expect
