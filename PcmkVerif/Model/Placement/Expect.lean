-- SPDX-License-Identifier: GPL-2.0-or-later
import PcmkVerif.Spec.Placement
import PcmkVerif.Model.Basic

/-!
# Placement: expected properties

Statements of what somebody who configures where a resource runs would take for granted. They are
**this project's expectations**: they were not approved by the maintainer ("Expected properties" in
`docs/METHODOLOGY.md`). No fault is involved but the loss of a node
(`expectLoserIrrelevant`). This module does not import the model of
placement.

They were written after the documentation and the C code were read for this part, and some with suspected bugs in mind: they are
no independent expectations.

`place c nodes locations r` is the node that is chosen, or none; the types are those of the specification
(`PcmkVerif.Spec.Placement`), as far as it concerns one primitive resource.
-/

namespace PcmkVerif.Model.Placement.Expect

open PcmkVerif.Spec (infinity)
open PcmkVerif.Spec.Placement

/-- What chooses a node.

upstream: none (used by expectations of ours) -/
abbrev Placer := Cluster → List Node → List Location → Resource → Option String

/-- **A resource is not placed where a constraint forbids it**: on a node to which a location constraint gives `-INFINITY`,
whatever else speaks for that node.

The harm: a resource runs where the administrator said it must not, for example on a node without its data.

A resource that is not managed is left out: by design it stays where it is. For inputs that the specification covers this follows
from it (`PcmkVerif.Spec.Placement.IsPlacer`), which rests on "Negative values indicate the resource(s) should avoid this node (a
value of -INFINITY changes "should" to "must")". What this adds are the other inputs, for example a resource that is active
on several nodes (if `multiple-active` is `block`, it counts as not managed then, by the documentation as well).

upstream: none (an expectation of ours) -/
def expectBanned (place : Placer) : Prop :=
  ∀ c nodes locations r, r.managed = true → ∀ l ∈ locations, ∀ name,
    l.preference.scoreOn name = some (-infinity) → place c nodes locations r ≠ some name

/-- **In an opt-in cluster a resource is placed only where a location constraint of the configuration names the node.**

The harm: who sets `symmetric-cluster` to false lists the nodes of each resource; one that is not listed may lack its software.

Not for a resource that is not managed, as above. The documentation says "a resource is allowed to run on a node only if a
location constraint enables it", but also that the health of a node is "used as a location constraint", and so the
specification leaves open whether that enables the node. This adds that it does not: health says how well a node is, not
what it is meant for.

upstream: none (an expectation of ours) -/
def expectOptIn (place : Placer) : Prop :=
  ∀ c nodes locations r name, c.symmetric = false → r.managed = true →
    place c nodes locations r = some name → ∃ l ∈ locations, (l.preference.scoreOn name).isSome

/-- **A resource stays where it was placed**: once it is active on the node that was chosen for it, and nothing else has
changed, the same node is chosen.

The harm: the resource goes back and forth, and is interrupted each time.

Only for a `resource-stickiness` that is not negative.

The specification allows a move where several nodes have the same score, and where the score of a node is open: where a sum
reaches `INFINITY` or `-INFINITY` on the way, and for negative health with `allow-unhealthy-nodes`.

upstream: none (an expectation of ours) -/
def expectStays (place : Placer) : Prop :=
  ∀ c nodes locations r name, 0 ≤ r.stickiness → place c nodes locations r = some name →
    place c nodes locations { r with active := [name] } = some name

/-- **The loss of a node on which the resource is not placed does not move it.** `before ++ n :: after` are the nodes.

The harm: an interruption without need, just when another node fails.

Not for a node on which the resource is active.

The specification allows a move where several nodes have the same score, and where the score of a node is open: where a sum
reaches `INFINITY` or `-INFINITY` on the way, and for negative health with `allow-unhealthy-nodes`.

upstream: none (an expectation of ours) -/
def expectLoserIrrelevant (place : Placer) : Prop :=
  ∀ c before n after locations r name, n.name ∉ r.active → n.name ≠ name →
    n.name ∉ (before ++ after).map Node.name →
    place c (before ++ n :: after) locations r = some name →
    place c (before ++ { n with canRun := false } :: after) locations r = some name

/-- **One more preference for the node where a resource is placed does not drive it away**: a further location constraint for that
node, with a score that is not negative.

The harm: who wants to keep a resource where it is makes it move.

The specification allows a move where several nodes have the same score, and where the score of a node is open: where a sum
reaches `INFINITY` or `-INFINITY` on the way, and for negative health with `allow-unhealthy-nodes`.

upstream: none (an expectation of ours) -/
def expectPreferenceKeeps (place : Placer) : Prop :=
  ∀ c nodes before after r name score, 0 ≤ score → score ≤ infinity →
    place c nodes (before ++ after) r = some name →
    place c nodes (before ++ { preference := .node name score } :: after) r = some name

end PcmkVerif.Model.Placement.Expect
