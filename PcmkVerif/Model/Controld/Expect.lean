-- SPDX-License-Identifier: GPL-2.0-or-later
/-!
# The controllers: expected properties of the election and the join

The controllers (`pacemaker-controld`) of the nodes elect one of them, the DC, which decides for the
cluster, and the DC takes the nodes into the cluster one join at a time. These are statements of
what somebody who runs a cluster would take for granted of that. They are **this project's
expectations**: they rest on general reasons, have no authority, and were not approved by the
maintainer. That Pacemaker violates one is an observation, and no proof of a bug.

They were written before the specification, the design properties and a model of the controllers, and
before the documentation and the C code were read for them, as `AGENTS.md` ("Order of writing")
asks. The authors knew the outline of the election and the join from the model of the copies of the
CIB (`PcmkVerif.Model.Cib.Cluster`), so they were not written in ignorance of the code. What the
documentation says of these matters is not quoted here yet, and nothing has been compared with
them yet: a loss that is by design may still count as a violation of one.

That a join does not bring back an older CIB is not repeated here: see
`PcmkVerif.Spec.Cib.JoinHighest` and `PcmkVerif.Model.Cib.Expect`. Nor do they speak of what a DC
orders, or of who carries it out: that two nodes may act as the DC for a while, before the part
settles, and what must not happen meanwhile, is a matter of those orders. The properties are the
definitions with the prefix `expect`.
-/

namespace PcmkVerif.Model.Controld.Expect

/-- One part of the cluster at one moment: nodes that can all communicate with each other, and with no
other node. `Node` has only nodes that are meant to run a controller of their own.

* `members`: its nodes that are up, on which the cluster was started since they last booted and nobody
  has asked it to stop. A node whose controller gave up is one of them, though it names no DC;
* `settled`: no step is left that would start an election or a join or change any of the following,
  without a new request or fault: no message is on its way that would, no timer will run out that
  would, and no node is starting or stopping. A node that waits for something that will never come
  does not keep the part from being settled;
* `isDc n`: the controller of `n` runs and acts as the DC;
* `namesDc n`: the node that the controller of `n` takes for the DC, if it runs and takes any;
* `counted n`: a node that acts as the DC counts `n` as a node of the cluster that it can use,
  whether `n` is one of the part or not. A node that an administrator keeps free of resources
  is counted.

upstream: none (what our expectations are about) -/
structure Part (Node : Type) where
  members : List Node
  settled : Prop
  isDc : Node → Prop
  namesDc : Node → Option Node
  counted : Node → Prop

/-- **A settled part has one DC, and all its nodes agree which.**

Expected after any faults, once they are over, in each part, also in one without quorum: that part
too needs a node that decides, if only to stop what must not run there. The harm: with two DCs a
resource may get contradicting orders, with none nothing is recovered any more, and a node that
takes another for the DC sends its results to the wrong one. A node whose controller gave up
is out of the cluster though nobody took it out.

It says nothing of a part that never settles, for which there is `expectSettles`.

Example: three nodes that all take node 2 for the DC, which acts as one, satisfy it. Three nodes
of which 1 and 2 both act as the DC violate it, and so do three without a DC, three of which one
names a DC that has left, and three of which one has no running controller.

upstream: none (an expectation of ours) -/
def expectOneDc {Node : Type} (p : Part Node) : Prop :=
  p.settled → p.members ≠ [] →
    ∃ d ∈ p.members, ∀ n ∈ p.members, (p.isDc n ↔ n = d) ∧ p.namesDc n = some d

/-- **In a settled part the DC counts exactly the nodes that are there.**

Expected after any faults, once they are over, of nodes that run the same version of Pacemaker. The
harm: a node that is there and not counted stays unused, or is fenced though it is healthy; one that
is counted and gone is given resources that then run nowhere.

Example: a node that restarts, joins and is counted again satisfies it; one whose join the DC dropped
halfway, and that waits for an offer that never comes, violates it.

upstream: none (an expectation of ours) -/
def expectAllCounted {Node : Type} (p : Part Node) : Prop :=
  p.settled → p.members ≠ [] → ∀ n, p.counted n ↔ n ∈ p.members

/-- What happens in one part after the last request and the last fault, step by step.

* `settled k`: the part is settled after `k` steps, in the sense of `Part.settled`;
* `fair`: every message sent is delivered, every running node goes on taking steps, every timer that
  is set and not stopped runs out, and from some time on no timer runs out while what it waits
  for can still come (a request or its answer is on its way, or a running node has yet to
  handle one).

A part in which nothing more happens goes on with steps that change nothing.

upstream: none (what our expectations are about) -/
structure Aftermath where
  settled : Nat → Prop
  fair : Prop

/-- **A part settles by itself**: once no request and no fault comes any more, there is a time after
which no election and no join is started, and the DC and the nodes it counts stay the same.

Expected after any faults. The harm: while the nodes elect a DC or join, the DC may start nothing, so
that resources that failed stay down as long as it goes on.

It does not say how soon, though a user minds that too. Without it the statements about a settled part
would say nothing of a cluster that elects a DC again and again. An election that starts again
because its timer is shorter than an answer takes is not meant (`fair`): in a model whose
timers run out at any time, such a run is no violation.

Example: a part that holds two elections, as two nodes called for one at the same time, then a
join, and then rests satisfies it; two nodes that each start a new election whenever the other wins
violate it.

upstream: none (an expectation of ours) -/
def expectSettles (a : Aftermath) : Prop :=
  a.fair → ∃ k, ∀ j, k ≤ j → a.settled j

/-- One node taken into the cluster by one join, up to the first decision of the DC after it to start,
stop or place a resource that relies on the record of this node. Having the node find out what runs
on it is no such decision.

* `actual r`: the state in which resource `r` was active on that node when the node reported to the
  DC in this join, as it was and not only as the node knew it; none if `r` was not active there;
* `recorded r`: the state in which `r` is active on that node by the record from which the DC makes
  that decision; none if the record has nothing of `r` or says that it is not active;
* `changed r`: something happened to `r` on the node after its report, or its record was changed by
  a later request.

upstream: none (what our expectations are about) -/
structure Admission (Resource State : Type) where
  actual : Resource → Option State
  recorded : Resource → Option State
  changed : Resource → Prop

/-- **When a node has joined, the DC decides from what really runs there**: from a record that has the
resources that were active on the node when it reported, in their states, and no others.

Expected under every fault, for every join that completes, also when a daemon of the node was
restarted and has to find out again what runs. The harm: a resource that runs there and is not in the
record is started on a second node, which may destroy its data; one that is in the record and does
not run is not started anywhere.

Example: a node that lost contact, went on running a database, and came back with the
database in the DC's record satisfies it; if the record is the one from before, in which the database
was stopped, it is violated, and so it is if the node reports nothing, having lost what it knew, and
the DC decides without finding out.

upstream: none (an expectation of ours) -/
def expectRecordMatches {Resource State : Type} (a : Admission Resource State) : Prop :=
  ∀ r, ¬ a.changed r → a.recorded r = a.actual r

end PcmkVerif.Model.Controld.Expect
