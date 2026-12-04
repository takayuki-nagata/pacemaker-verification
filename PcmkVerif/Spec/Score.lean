-- SPDX-License-Identifier: GPL-2.0-or-later
/-!
# Scores

What *Pacemaker Explained* (2.1.11) says about scores:

* "Value types", `score`: "A Pacemaker score can be an integer between -1,000,000 and
  1,000,000, or a string alias: `INFINITY` or `+INFINITY` is equivalent to 1,000,000,
  `-INFINITY` is equivalent to -1,000,000, and `red`, `yellow`, and `green` are equivalent to
  integers as described in node-health."
* "Scores": "Score addition and subtraction follow these rules: Any value (including
  `INFINITY`) - `INFINITY` = `-INFINITY`; `INFINITY` + any value other than `-INFINITY` =
  `INFINITY`", and a score higher than 1,000,000 cannot be used.

The statements below cover only what the documentation says. What it leaves open (strings
that are not a score, integers beyond the bounds, the display format) is checked against the
implementation by the differential tests, not stated here.
-/

namespace PcmkVerif.Spec

/-- The score `INFINITY`: 1,000,000. -/
def infinity : Int := 1000000

/-- A score is an integer between `-INFINITY` and `INFINITY`. -/
def InRange (s : Int) : Prop := -infinity ≤ s ∧ s ≤ infinity

/-- Bound an integer to the range of scores. -/
def clamp (x : Int) : Int := max (-infinity) (min x infinity)

/-- The integers that `red`, `yellow` and `green` stand for, which the node health settings
determine. -/
structure Health where
  red : Int
  yellow : Int
  green : Int

/-- `add` is score addition as documented. Subtracting a score is adding its negation, so
"x - `INFINITY` = `-INFINITY`" is stated as adding `-INFINITY`, on either side.

The documentation states the rules with `INFINITY` on the right of a subtraction and on
the left of an addition. `minus_infinity_left` and `infinity_right` state them in the other
order: that is our reading, which takes score addition to be commutative. `finite` is our
reading too, not the documentation's words: two finite scores add as integers, and because
no score lies beyond 1,000,000, a sum beyond the bounds becomes the bound. -/
structure IsScoreAddition (add : Int → Int → Int) : Prop where
  /-- `-INFINITY` added to any score is `-INFINITY`, even to `INFINITY` (our reading: the
  documented rule in the other order). -/
  minus_infinity_left : ∀ x, InRange x → add (-infinity) x = -infinity
  /-- Any score minus `INFINITY` is `-INFINITY`, even `INFINITY`. -/
  minus_infinity_right : ∀ x, InRange x → add x (-infinity) = -infinity
  /-- `INFINITY` plus any score other than `-INFINITY` is `INFINITY`. -/
  infinity_left : ∀ x, InRange x → x ≠ -infinity → add infinity x = infinity
  /-- Any score other than `-INFINITY` plus `INFINITY` is `INFINITY` (our reading: the
  documented rule in the other order). -/
  infinity_right : ∀ x, InRange x → x ≠ -infinity → add x infinity = infinity
  /-- Two finite scores add as integers, bounded to `±INFINITY`. -/
  finite : ∀ x y, -infinity < x → x < infinity → -infinity < y → y < infinity →
    add x y = clamp (x + y)

/-- `parse` reads the documented forms of a score. -/
structure IsScoreParser (parse : Health → String → Int) : Prop where
  /-- `INFINITY` is 1,000,000. -/
  infinity : ∀ h, parse h "INFINITY" = Spec.infinity
  /-- `+INFINITY` is 1,000,000. -/
  plus_infinity : ∀ h, parse h "+INFINITY" = Spec.infinity
  /-- `-INFINITY` is -1,000,000. -/
  minus_infinity : ∀ h, parse h "-INFINITY" = -Spec.infinity
  /-- `red` is the integer the node health settings give it. -/
  red : ∀ h, parse h "red" = h.red
  /-- `yellow` is the integer the node health settings give it. -/
  yellow : ∀ h, parse h "yellow" = h.yellow
  /-- `green` is the integer the node health settings give it. -/
  green : ∀ h, parse h "green" = h.green
  /-- An integer within the bounds, written in decimal, is that integer. -/
  integer : ∀ h n, InRange n → parse h (toString n) = n

/-- `display` shows every score as a string that reads back as the same score, whatever the
node health settings. -/
def IsScoreDisplay (display : Int → String) (parse : Health → String → Int) : Prop :=
  ∀ h s, InRange s → parse h (display s) = s

end PcmkVerif.Spec
