-- SPDX-License-Identifier: GPL-2.0-or-later
/-!
# CIB versions

What *Pacemaker Explained* (2.1.11), "CIB Properties", says about the version of the CIB:

* `admin_epoch`, a nonnegative integer, default 0: "When a node joins the cluster, the
  cluster asks the node with the highest (`admin_epoch`, `epoch`, `num_updates`) tuple to
  replace the configuration on all the nodes -- which makes setting them correctly very
  important. `admin_epoch` is never modified by the cluster; you can use this to make the
  configurations on any inactive nodes obsolete."
* `epoch`, a nonnegative integer, default 0: "The cluster increments this every time the
  CIB's configuration section is updated."
* `num_updates`, a nonnegative integer, default 0: "The cluster increments this every time
  the CIB's configuration or status sections are updated, and resets it to 0 when epoch
  changes."

and, "Configuration Value Types" (`local-options.rst`), nonnegative integer: "32-bit
nonnegative integer value (0 to 2,147,483,647)". So a version whose fields lie in that range
is valid (`CibVersion.Valid`), and the statements are about valid versions only.

The statements below are our reading of the first item, not its words:

* "highest tuple" orders the tuples lexicographically in the order the documentation lists
  their fields: `admin_epoch` first, then `epoch`, then `num_updates`. That `admin_epoch`
  makes configurations obsolete whatever their `epoch` supports this order.
* Since the configuration that replaces all the others is the one with the highest tuple, a
  node takes a replacement whose tuple is higher than its own, and never takes one whose
  tuple is lower than its own.

Example: a node at (0, 5, 3) takes a replacement at (0, 6, 0) or (1, 0, 0), and refuses one
at (0, 5, 2) or (0, 4, 9). Nothing is stated of a version with a field above 2,147,483,647,
such as (0, 2147483648, 0). The documentation says nothing of a replacement with the same
tuple, so it is left open here.

The statements are about the decision by version alone: a replacement may also be refused
for reasons outside them, such as a digest that does not match its content.
-/

namespace PcmkVerif.Spec

/-- The version of a CIB: the tuple (`admin_epoch`, `epoch`, `num_updates`) of nonnegative
integers. -/
structure CibVersion where
  adminEpoch : Nat
  epoch : Nat
  numUpdates : Nat

/-- The largest nonnegative integer: 2,147,483,647 ("Configuration Value Types"). -/
def nonnegativeIntegerMax : Nat := 2147483647

/-- Every field of a version is a documented nonnegative integer: at most
`nonnegativeIntegerMax`. -/
def CibVersion.Valid (v : CibVersion) : Prop :=
  v.adminEpoch ≤ nonnegativeIntegerMax ∧ v.epoch ≤ nonnegativeIntegerMax ∧
    v.numUpdates ≤ nonnegativeIntegerMax

/-- `a` is a lower version than `b`: the tuples compared lexicographically, `admin_epoch`
first, then `epoch`, then `num_updates` (our reading of "highest tuple"). -/
def CibVersion.Lt (a b : CibVersion) : Prop :=
  a.adminEpoch < b.adminEpoch ∨
  (a.adminEpoch = b.adminEpoch ∧ a.epoch < b.epoch) ∨
  (a.adminEpoch = b.adminEpoch ∧ a.epoch = b.epoch ∧ a.numUpdates < b.numUpdates)

/-- `accepts current replacement` decides whether a node whose CIB is at version `current`
takes a replacement of its whole CIB at version `replacement`, by version alone (an intact
replacement). Between valid versions, it takes every higher version and refuses every lower
one (our reading: the highest tuple replaces all the others). The same version is left open,
and so are versions that are not valid. -/
structure IsReplaceCheck (accepts : CibVersion → CibVersion → Bool) : Prop where
  /-- A replacement at a higher version is taken. -/
  higher : ∀ current replacement, current.Valid → replacement.Valid →
    CibVersion.Lt current replacement → accepts current replacement = true
  /-- A replacement at a lower version is refused. -/
  lower : ∀ current replacement, current.Valid → replacement.Valid →
    CibVersion.Lt replacement current → accepts current replacement = false

end PcmkVerif.Spec

/-!
# The copies of the CIB among the nodes

Each node's CIB manager holds a copy of the CIB. What the documentation of Pacemaker 2.1.11
says about the copies:

* *Pacemaker Explained*, "Introduction" (from `shared/pacemaker-intro.rst`): "The *CIB
  manager* (`pacemaker-based`) keeps the CIB synchronized across the cluster, and handles
  requests to modify it."
* "CIB Properties", `admin_epoch` (quoted above): "When a node joins the cluster, the cluster
  asks the node with the highest (`admin_epoch`, `epoch`, `num_updates`) tuple to replace the
  configuration on all the nodes".
* *Pacemaker Administration* (`configuring.rst`), a note on changing the configuration: "It is not
  necessary to update the configuration on all cluster nodes. Pacemaker immediately synchronizes
  changes to all active members of the cluster. To reduce bandwidth, the cluster only broadcasts
  the incremental updates that result from your changes and uses checksums to ensure that each
  copy is consistent."

The statements below are our reading of these, not their words:

* "keeps the CIB synchronized" is read as: once nothing more happens, the nodes that can
  communicate hold the same CIB, version and content (`Agreement`). The documentation says
  "immediately", but not within what time or after which faults, so the statement is only about
  a cluster that has settled; it covers the whole CIB, the status section included, as the intro
  speaks of "the CIB".
* "the node with the highest tuple" is read as the highest among the tuples of the nodes that
  can communicate when the cluster asks (`JoinHighest`): the CIB that the node asked copies to
  all nodes, as it is copied, is not lower than the CIB any of them held then, whether or not
  it took part in the join. As for one replacement above, which node wins among equal tuples
  is left open, and so is a copy the DC makes of its own CIB.

The environment is assumed to be correct where Pacemaker relies on it (see "Fault model" in
`docs/METHODOLOGY.md`), as for the attribute manager.
-/

namespace PcmkVerif.Spec.Cib

/-- A copy of the CIB: its version and its content. The content is a parameter, so that the
statements do not depend on how a model represents the XML. -/
structure Copy (Content : Type) where
  version : CibVersion
  content : Content

/-- The copies of the CIB at one moment, within one part of the cluster that can
communicate.

* `members`: the nodes of that part whose CIB manager runs;
* `cib n`: the copy that node `n`'s CIB manager holds;
* `settled`: no message is on its way, no join is in progress, no fault is in progress, and
  nothing that Pacemaker does by itself, its periodic comparison of the copies included,
  would change any copy, so that nothing more happens without a new request or fault.

A statement conditioned on `settled` says nothing of a model that never settles: an
exploration that checks one must also show that it reached settled states. -/
structure Snapshot (Node Content : Type) where
  members : List Node
  cib : Node → Copy Content
  settled : Prop

/-- Once the cluster has settled, every member holds the same copy of the CIB, version and
content.

Read from "The *CIB manager* (`pacemaker-based`) keeps the CIB synchronized across the
cluster" (*Pacemaker Explained*) and, of changes to the configuration, "Pacemaker immediately
synchronizes changes to all active members of the cluster" and "uses checksums to ensure that
each copy is consistent" (*Pacemaker Administration*). What this reads into those words, beyond
them:

* when: "immediately" gives no time, and nothing is said of faults; this says nothing while
  anything is still happening, and requires the copies alike once the cluster has settled;
* where: "active members" are read as the nodes that can communicate and whose CIB manager runs;
* what: the whole CIB, the status section included, since the first sentence speaks of "the
  CIB"; the others are about the configuration only;
* how alike: the same content, not only the same version, so two copies with the same
  version and different contents violate it. That checksums are to ensure that each copy is
  consistent supports this.

Example: three nodes that hold 0.12.97 with the same content after a merge and its join
satisfy it; a settled cluster in which one node holds 0.12.95 and the others 0.12.97, or in
which two nodes hold 0.2.0 with different contents, violates it. -/
def Agreement {Node Content : Type} (s : Snapshot Node Content) : Prop :=
  s.settled → ∀ n ∈ s.members, ∀ m ∈ s.members, s.cib n = s.cib m

/-- One copy to all nodes that a join asked a node other than the DC for, with the two moments
`JoinHighest` compares:

* `held`: the nodes of the part of the cluster that can communicate with the DC, whose CIB
  manager runs, each with the version of the CIB it holds when the DC asks (whether or not it
  took part in the join), less those that have parted from the node asked by the time it
  copies its CIB (by a crash or a split);
* `asked`: the version of the CIB that the node asked copies to all nodes, as it is when it
  copies it (its snapshot). -/
structure JoinSync (Node : Type) where
  held : List (Node × CibVersion)
  asked : CibVersion

/-- The CIB that a join has another node copy to all nodes is not lower than the CIB any node of
the part held when the DC asked for it.

Read from "When a node joins the cluster, the cluster asks the node with the highest
(`admin_epoch`, `epoch`, `num_updates`) tuple to replace the configuration on all the nodes".
What this reads into those words, beyond them:

* highest among what: the tuples of every node that can communicate with the DC, in the
  lexicographic order of `CibVersion.Lt` (our reading of "highest" above), not only of the
  nodes that answered the join: the words speak of the node with the highest tuple, not of
  the best answer;
* measured when: the nodes' tuples when the DC asks, and the copied CIB when it is copied. The
  DC's request reaches the node asked through corosync, after every update that any node had
  applied when the DC asked, so the node asked applies those updates before it copies its CIB:
  a node that merely lags behind in delivery does not violate this, only a node whose CIB is
  older by its history (for example, one that restarted from an older CIB on disk). A node that
  parts from the node asked in between does not count, since what it had applied may never
  reach the node asked;
* left open: which of the nodes with the highest tuple is asked (equal versions are allowed);
  versions that are not valid, as for one replacement; and a copy the DC makes of its own CIB,
  which its CIB manager takes when the controller's request reaches it over IPC, possibly after
  more updates, and outside corosync's order, so that a node that has applied an update the DC
  has not yet received would count as higher although the copies still converge.

Example: the DC at 0.12.343 asks a node that copies 0.12.350, having applied updates since,
which satisfies it; a node asked that copies 0.12.10, or 0.7.0, while another node held
0.12.343, or 0.9.0, when the DC asked, violates it (whether that other node is the DC or a
node that did not answer the join). Nothing is said of the DC copying its own CIB. -/
def JoinHighest {Node : Type} (j : JoinSync Node) : Prop :=
  ∀ p ∈ j.held, j.asked.Valid → p.2.Valid → ¬ CibVersion.Lt j.asked p.2

end PcmkVerif.Spec.Cib
