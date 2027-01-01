-- SPDX-License-Identifier: GPL-2.0-or-later
import PcmkVerif.Spec.Rule
import PcmkVerif.Model.Basic

/-!
# Rules, conditions on the date and time: expected properties

One statement of what somebody who writes a maintenance window into the configuration would take for
granted. It is **this project's expectation**: it was not approved by the maintainer ("Expected
properties" in `docs/METHODOLOGY.md`). No fault is involved.

It asks for less than the specification does, and not for more: whatever evaluates conditions as
documented (`PcmkVerif.Spec.Rule.IsTimeEvaluator`) has it, so that Pacemaker violates it means that it
violates the specification too. It is here to tell the violations that last from those of a moment.

It was written after the C code was read, and because of it: it is no independent expectation of the
code. It does not import the model of rules.
-/

namespace PcmkVerif.Model.Rule.Expect

open PcmkVerif.Spec.Rule (TimeExpression)

/-- **A window is not missed**: when an evaluation does not give the answer that is due, another one is
scheduled for the next second at the latest.

* `eval e now`: the answer given when the current time is `now`;
* `schedule e now`: the instant for which that evaluation has a re-check scheduled, if any.

That the answer is the one due is specified (`PcmkVerif.Spec.Rule.IsTimeEvaluator`). This says which
wrong answers we find harmful: a wrong one does little harm if the cluster looks again at once, and much
if it does not. (Something that is wrong all the time and looks again every second has the property, but
not the specified one.)

The harm: the cluster, woken at the moment the window begins, finds that it has not begun, and looks
again only at the next event or after `cluster-recheck-interval` (15 minutes by default, never if it is
0). Resources stay where they should not be for that long.

Example: being wrong at 09:00:00 with a re-check at 09:00:01 satisfies it; being wrong at 09:00:00 with no
re-check scheduled violates it.

upstream: none (an expectation of ours, weaker than the specification) -/
def expectNotMissed {Moment : Type} (real : Moment → Prop) (instant : Moment → Int)
    (eval : TimeExpression Moment → Moment → Bool)
    (schedule : TimeExpression Moment → Moment → Option Int) : Prop :=
  ∀ e now, e.Valid real instant → real now →
    ¬ (eval e now = true ↔ e.SatisfiedAt instant (instant now)) →
    ∃ T, schedule e now = some T ∧ instant now < T ∧ T ≤ instant now + 1

end PcmkVerif.Model.Rule.Expect
