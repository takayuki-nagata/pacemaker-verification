-- SPDX-License-Identifier: GPL-2.0-or-later
import PcmkVerif.Spec.Rule
import PcmkVerif.Spec.RuleConditions
import PcmkVerif.Spec.RuleBlocks
import PcmkVerif.Model.Basic

/-!
# Rules: expected properties

Statements of what somebody who writes rules into the configuration would take for granted. They are
**this project's expectations**: they were not approved by the maintainer ("Expected properties" in
`docs/METHODOLOGY.md`). No fault is involved. This module does not import the model of rules.

`expectNotMissed` is about a single condition on the date and time. It asks for less than the specification
does, and not for more: whatever evaluates conditions as documented
(`PcmkVerif.Spec.Rule.IsTimeEvaluator`) has it, so that Pacemaker violates it means that it
violates the specification too. It is here to tell the violations that last from those of a moment.

It was written after the C code was read, and because of it: it is no independent expectation of the
code.

The others are about whole rules and conditions on node attributes. They were thought of in words before the
documentation and the C code were read for those, and put in Lean after both.

Those on blocks of options (`expectLowerYields` and the ones after it) were written after the documentation and the C
code were read for that, and with suspected bugs in mind: they are no independent expectations either.
-/

namespace PcmkVerif.Model.Rule.Expect

open PcmkVerif.Spec.Rule (TimeExpression Condition Combine Comparison Block ValidBlocks bootstrapId)

/-- **A window is not missed**: when an evaluation does not give the answer that is due, another one is
scheduled for the next second at the latest.

* `eval e now`: the answer given when the current time is `now`;
* `schedule e now`: the instant for which that evaluation has a re-check scheduled, if any.

That the answer is the one due is specified (`PcmkVerif.Spec.Rule.IsTimeEvaluator`). This says which
wrong answers we find harmful: a wrong one does little harm if the cluster looks again at once, and much
if it does not. (Something that is wrong all the time and looks again every second has the property, but
not the specified one.)

The harm: the cluster, woken at the moment the window begins, finds that it has not begun, and looks
again only at the next event or after `cluster-recheck-interval` (15 minutes by default). Resources
stay where they should not be for that long.

Example: being wrong at 09:00:00 with a re-check at 09:00:01 satisfies it; being wrong at 09:00:00 with no
re-check scheduled violates it.

upstream: none (an expectation of ours, weaker than the specification) -/
def expectNotMissed {Moment : Type} (real : Moment → Prop) (instant : Moment → Int)
    (eval : TimeExpression Moment → Moment → Bool)
    (schedule : TimeExpression Moment → Moment → Option Int) : Prop :=
  ∀ e now, e.Valid real instant → real now →
    ¬ (eval e now = true ↔ e.SatisfiedAt instant (instant now)) →
    ∃ T, schedule e now = some T ∧ instant now < T ∧ T ≤ instant now + 1

/-- **The order of conditions does not matter**: two rules with the same conditions in another order have the
same answer. `eval` evaluates a condition, and `none` is an evaluation that never comes to an end; of such
rules nothing is asked.

The harm: tools and people reorder the configuration, and a resource would move, or be banned from a node,
though nobody changed a condition.

This follows from the specification (`PcmkVerif.Spec.Rule.IsRuleEvaluator`), which rests on "the rule is
satisfied only if all conditions are satisfied" and "... if any condition is satisfied". It adds only conditions
that contain a rule without conditions, or an expression whose evaluation never ends although that of the
condition does.

upstream: none (an expectation of ours) -/
def expectOrderIrrelevant {Expression : Type} (eval : Condition Expression → Option Bool) : Prop :=
  ∀ (op : Option Combine) (cs ds : List (Condition Expression)), cs.Perm ds →
    (∀ c ∈ cs, eval c ≠ none) → eval (.rule op cs) = eval (.rule op ds)

/-- **One more condition narrows a rule with `and` and widens one with `or`.** `eval` is as above.

The harm: who adds a condition to restrict a rule (a ban only at night) would have it apply where it did not
before.

Meant are rules that had a condition before: what one without any means nobody can take for granted.

It follows from the specification, and adds to it, as `expectOrderIrrelevant`.

upstream: none (an expectation of ours) -/
def expectConditionNarrows {Expression : Type} (eval : Condition Expression → Option Bool) : Prop :=
  ∀ (c : Condition Expression) (cs : List (Condition Expression)), cs ≠ [] →
    (∀ d ∈ c :: cs, eval d ≠ none) →
    (eval (.rule (some .and) (c :: cs)) = some true → eval (.rule (some .and) cs) = some true) ∧
    (eval (.rule (some .or) cs) = some true → eval (.rule (some .or) (c :: cs)) = some true)

/-- The operation that is satisfied just when the other is not.

upstream: none (used by an expectation of ours) -/
def opposite : Comparison → Comparison
  | .lt => .gte
  | .gte => .lt
  | .gt => .lte
  | .lte => .gt
  | .eq => .ne
  | .ne => .eq

/-- **Of two opposite comparisons just one is satisfied**, if the node has the attribute and there is a
reference value. `eval op actual reference` is the answer for an `expression` with some fixed `type`, or
none.

The harm: one rule places a resource where the attribute is less than a limit, another where it is not; with
a value that satisfies both, or neither, the resource runs where it should not, or nowhere.

For `eq` and `ne` this is specified (`PcmkVerif.Spec.Rule.IsAttributeEvaluator`). For the others the
documentation has only "less than", "greater than or equal to" and so on. What this adds is that of any two
values one is the lesser or they are equal, also where the documentation does not say which.

upstream: none (an expectation of ours) -/
def expectOpposites (eval : Comparison → (actual reference : String) → Option Bool) : Prop :=
  ∀ op a b answer, eval op a b = some answer → eval (opposite op) a b = some (!answer)

/-- **A rule that time alone changes is evaluated again by then**: if its answer at a later time is another
one, then the evaluation now has a re-check scheduled that is later than now and not later than that.

* `Window r`: what of the rule `r` depends on the time are only conditions with `gt`, `lt` and `in_range`. The
  documentation says that for a `date_spec` no re-check is scheduled: that loss is by design;
* `eval r t`: its answer at the time `t`, when everything else is as it is now;
* `schedule r t`: the instant for which the evaluation at `t` has a re-check scheduled, if any.

It may be earlier than the change: a re-check too many does no harm.

The documentation says of a single expression that "Pacemaker can calculate when evaluation of a
`date_expression` with an `operation` of `gt`, `lt`, or `in_range` will next change, and schedule a cluster
re-check for that time", and that is specified (`PcmkVerif.Spec.Rule.IsRecheckScheduler`). What this adds is the
step to a rule that combines several. An expression that is answered
wrongly at one moment and rightly later, with no re-check scheduled by then, violates this, too (as in
`findings/F-0036.md`).

The harm is that of `expectNotMissed`, for conditions that are combined: a maintenance window within an `or`
begins 15 minutes late.

upstream: none (an expectation of ours) -/
def expectRuleRechecked {Rule Moment : Type} (Window : Rule → Prop) (real : Moment → Prop)
    (instant : Moment → Int) (eval : Rule → Moment → Option Bool)
    (schedule : Rule → Moment → Option Int) : Prop :=
  ∀ r now later, Window r → real now → real later → instant now < instant later →
    eval r now ≠ eval r later →
    ∃ T, schedule r now = some T ∧ instant now < T ∧ T ≤ instant later

/-! ## Blocks of options -/

/-- **A block with a lower score changes no value that there is**: with one more block, whose score is lower than that
of every other, each name that had a value keeps it. `read blocks name` is the value that the blocks give.

The harm: who adds a fallback for the resources or nodes without a setting of their own changes those that have
one.

For blocks that the specification covers this follows from it (`PcmkVerif.Spec.Rule.IsAttributeReader`, and
`PcmkVerif.Spec.Rule.IsOptionReader`, but for values that it leaves open). What this adds are blocks that have a name
twice or the ID of another, and the value `#default`, which the documentation does not mention: that one would put back
the default for the names that nothing else sets, we take for granted, and not that it undoes what a block with a higher
score says.

upstream: none (an expectation of ours) -/
def expectLowerYields (read : List Block → String → Option String) : Prop :=
  ∀ before added after name value, added.id ≠ bootstrapId →
    (∀ b ∈ before ++ added :: after, ∀ s ∈ b.score, PcmkVerif.Spec.InRange s) →
    (∀ b ∈ before ++ after, added.rank < b.rank) →
    read (before ++ after) name = some value → read (before ++ added :: after) name = some value

/-- **A block whose rule is not satisfied is as if it were not there.** `read` is as above.

The harm: settings that are meant for other nodes or other times take effect.

For blocks that the specification covers this follows from it, but for values that it leaves open: that of an option which
two sets with the same score have. What this adds are those, and blocks that the specification does not cover.

upstream: none (an expectation of ours) -/
def expectUnsatisfiedIgnored (read : List Block → String → Option String) : Prop :=
  ∀ before b after name, b.rule = some false → read (before ++ b :: after) name = read (before ++ after) name

/-- **Every daemon has the same value for a cluster option**, given the same configuration at the same time. `read` and
`other` are how two of them read the `cluster_property_set` elements.

The harm: an administrator is shown one value, for example that access control is on, while the daemon that has to apply it
goes by another.

Where the specification says which value it is (`PcmkVerif.Spec.Rule.IsOptionReader`), this follows from it. It
adds sets with the same score: which one counts is not documented, but it should be the same one everywhere.

Nothing is asked for blocks that the specification does not cover, such as one that has a name twice or the value
`#default`.

upstream: none (an expectation of ours) -/
def expectOneValue (read other : List Block → String → Option String) : Prop :=
  ∀ blocks, ValidBlocks blocks → ∀ name, read blocks name = other blocks name

/-- **Values that time alone changes are read again by then**: as `expectRuleRechecked`, for the values that several
blocks with rules give.

* `Window b`: what of the blocks `b` depends on the time are only conditions with `gt`, `lt` and `in_range`;
* `read b t name`: the value at the time `t`, when everything else is as it is now;
* `schedule b t`: the instant for which reading them at `t` has a re-check scheduled, if any.

The harm: a maintenance window begins or ends late, by `cluster-recheck-interval` or until something else happens.

It says nothing about who reads the values: one that schedules nothing violates it.

upstream: none (an expectation of ours) -/
def expectValuesRechecked {Blocks Moment : Type} (Window : Blocks → Prop) (real : Moment → Prop)
    (instant : Moment → Int) (read : Blocks → Moment → String → Option String)
    (schedule : Blocks → Moment → Option Int) : Prop :=
  ∀ b now later name, Window b → real now → real later → instant now < instant later →
    read b now name ≠ read b later name →
    ∃ T, schedule b now = some T ∧ instant now < T ∧ T ≤ instant later

end PcmkVerif.Model.Rule.Expect
