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

The statements below are our reading of the first item, not its words:

* "highest tuple" orders the tuples lexicographically in the order the documentation lists
  their fields: `admin_epoch` first, then `epoch`, then `num_updates`. That `admin_epoch`
  makes configurations obsolete whatever their `epoch` supports this order.
* Since the configuration that replaces all the others is the one with the highest tuple, a
  node takes a replacement whose tuple is higher than its own, and never takes one whose
  tuple is lower than its own.

Example: a node at (0, 5, 3) takes a replacement at (0, 6, 0) or (1, 0, 0), and refuses one
at (0, 5, 2) or (0, 4, 9). The documentation says nothing of a replacement with the same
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

/-- `a` is a lower version than `b`: the tuples compared lexicographically, `admin_epoch`
first, then `epoch`, then `num_updates` (our reading of "highest tuple"). -/
def CibVersion.Lt (a b : CibVersion) : Prop :=
  a.adminEpoch < b.adminEpoch ∨
  (a.adminEpoch = b.adminEpoch ∧ a.epoch < b.epoch) ∨
  (a.adminEpoch = b.adminEpoch ∧ a.epoch = b.epoch ∧ a.numUpdates < b.numUpdates)

/-- `accepts current replacement` decides whether a node whose CIB is at version `current`
takes a replacement of its whole CIB at version `replacement`, by version alone (an intact
replacement). It takes every higher version and refuses every lower one (our reading: the
highest tuple replaces all the others). The same version is left open. -/
structure IsReplaceCheck (accepts : CibVersion → CibVersion → Bool) : Prop where
  /-- A replacement at a higher version is taken. -/
  higher : ∀ current replacement, CibVersion.Lt current replacement →
    accepts current replacement = true
  /-- A replacement at a lower version is refused. -/
  lower : ∀ current replacement, CibVersion.Lt replacement current →
    accepts current replacement = false

end PcmkVerif.Spec
