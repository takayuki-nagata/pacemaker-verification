-- SPDX-License-Identifier: GPL-2.0-or-later
/-!
# The controllers and the Designated Controller

What the documentation of Pacemaker 2.1.11 says about which controller (`pacemaker-controld`) makes
the decisions of a cluster, the Designated Controller (DC):

* *Pacemaker Explained* and *Pacemaker Administration*, "Pacemaker Architecture" (a text they
  share): "Pacemaker centralizes cluster decision-making by electing one of the controller instances
  as the *Designated Controller* (*DC*). Should the elected DC process (or the node it is on)
  fail, a new one is quickly established."
* *Pacemaker Administration*, "Replaying cluster decision-making logic": "At any given time, one
  node in a Pacemaker cluster will be elected DC, and that node will run Pacemaker's scheduler to
  make decisions."
* *Pacemaker Explained*, "CIB Properties", `dc-uuid`: "Node ID of the cluster's current designated
  controller (DC). Used and maintained by the cluster."
* *Pacemaker Administration*, "Pacemaker Versioning", on the CRM feature set: "Pacemaker ensures
  that the longest-running node is the cluster's DC. This ensures new features are not enabled until
  all nodes are upgraded to support them."

The statements below are our reading of these, not their words; each says what it reads into them.
What the texts say and no statement here does:

* that after a failure a new DC is established at all, and quickly: `OneDc` speaks only of a cluster
  that has settled, so one that holds elections for ever satisfies it;
* that the DC runs the scheduler, and that no new feature is enabled during an upgrade.

The statements are parameterized by the type of nodes, so that they do not depend on a model. The
environment is assumed to be correct where Pacemaker relies on it (see "Fault model" in
`docs/METHODOLOGY.md`).
-/

namespace PcmkVerif.Spec.Controld

/-- The controllers at one moment, within one part of the cluster that can communicate.

* `members`: the nodes of that part whose controller runs. Only cluster nodes: "remote nodes will
  never become the DC" (*Pacemaker Remote*). Nor a node that dropped out and that the cluster may
  not take in again because its CRM feature set is older: "If the CRM feature set is changing in the
  Pacemaker version you are upgrading to", then "If one of the older nodes drops out of the cluster
  for any reason, it will not be able to rejoin until it is upgraded" (*Pacemaker Administration*,
  "Rolling (node by node)");
* `isDc n`: the controller of `n` acts as the DC;
* `recordedDc n`: the node that `dc-uuid` names in the copy of the CIB that node `n` holds, if any;
* `started n`: when the controller of `n` was started last, on one clock for all nodes;
* `settled`: no step is left that would start an election or a join, or change any of these, without
  a new request or fault: no message is on its way that would, no timer will run out that would,
  and no node is starting or stopping. A partition that lasts does not keep its sides from being
  settled, each by itself.

A statement conditioned on `settled` says nothing of a model that never settles: an
exploration that checks one must also show that it reached settled states. -/
structure Snapshot (Node : Type) where
  members : List Node
  isDc : Node → Prop
  recordedDc : Node → Option Node
  started : Node → Nat
  settled : Prop

/-- Once the cluster has settled, exactly one of the controllers that can communicate is the DC.

Read from "At any given time, one node in a Pacemaker cluster will be elected DC" and "Should the
elected DC process (or the node it is on) fail, a new one is quickly established". What this reads
into those words, beyond them:

* when: "at any given time" cannot hold while the DC has just failed, as the second sentence
  admits, and "quickly" gives no time; this says nothing while anything is still happening;
* where: "a Pacemaker cluster" is read as the nodes that can communicate, so that each side of a
  partition has a DC of its own, whether it has quorum or not. That fits what *Pacemaker
  Explained* says of fencing: "A cluster partition without quorum is allowed to fence any active
  member of that partition", and "a DC must be elected to schedule fencing";
* who: a node whose controller does not run is not counted, nor one that may not be let in again
  because its feature set is older (see `Snapshot`), and nothing is said where none runs.

Example: three nodes of which node 2 is the DC satisfy it, and so do two sides of a partition
with one DC each; a settled part with two DCs, as after a merge that left both in place, or with
none, violates it. -/
def OneDc {Node : Type} (s : Snapshot Node) : Prop :=
  s.settled → s.members ≠ [] → ∃ d ∈ s.members, ∀ n ∈ s.members, s.isDc n ↔ n = d

/-- Once the cluster has settled, the CIB of every node that can communicate with the DC names the
DC.

Read from "Node ID of the cluster's current designated controller (DC). Used and maintained by the
cluster". What this reads into those words, beyond them:

* when: once the cluster has settled, as a new DC needs time to record itself;
* where: in the copy of the CIB of each node that can communicate, as the CIB is kept
  "synchronized across the cluster" (`PcmkVerif.Spec.Cib.Agreement`).

What a controller itself takes for the DC is documented nowhere, as far as we know, and is not
stated. Neither is anything of a part without a DC, for which there is `OneDc`.

Example: three nodes of which node 2 is the DC and whose CIBs all name node 2 satisfy it; it is
violated when one of the CIBs still names node 1, which was the DC before and left, or names none.
-/
def DcRecorded {Node : Type} (s : Snapshot Node) : Prop :=
  s.settled → ∀ d ∈ s.members, s.isDc d → ∀ n ∈ s.members, s.recordedDc n = some d

/-- Once the cluster has settled, no controller that can communicate with the DC has been running
longer than the DC's.

Read from "Pacemaker ensures that the longest-running node is the cluster's DC". What this reads
into those words, beyond them:

* running since when: since the controller of the node was started last. The words may also mean
  since Pacemaker was started on the node, or since the node last joined the cluster. The readings
  differ when only the controller of the longest-running node fails and is started again (by the
  second it must still be the DC, here it must not be), and when that node was cut off and comes
  back (by the third it is not to become the DC again, here it is). We chose the controller because
  it is what is elected; the purpose that the text gives, upgrades, does not decide, as an upgrade
  restarts all of Pacemaker;
* among which nodes: those that can communicate with the DC, as in `OneDc`;
* when: once the cluster has settled, as an election takes time;
* left open: which of several controllers that were started at the same moment is the DC. The text
  gives no resolution of the time, so a check of real runs needs a tolerance.

The sentence stands in a text about upgrades, but has no condition on them, and so has this. Where
all nodes run the same version, a violation contradicts those words without harm that the
documentation names: elsewhere it says "The only significance of the choice of DC to an
administrator is the fact that its logs will have the most information about why decisions were
made" (*Pacemaker Administration*, on `crm_mon`).

It is meant together with `OneDc`: by itself it holds of a part without a DC.

Example: nodes whose controllers were started at the times 10, 20 and 30, of which the first is the
DC, satisfy it; if the controller of the first is restarted at 40, so that the times are 40, 20 and
30, a settled cluster whose DC is the second satisfies it, and one whose DC is the first or the
third violates it. -/
def LongestRunning {Node : Type} (s : Snapshot Node) : Prop :=
  s.settled → ∀ d ∈ s.members, s.isDc d → ∀ n ∈ s.members, s.started d ≤ s.started n

end PcmkVerif.Spec.Controld
