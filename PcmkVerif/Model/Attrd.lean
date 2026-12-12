-- SPDX-License-Identifier: GPL-2.0-or-later
import PcmkVerif.Model.Attrd.Types
import PcmkVerif.Model.Attrd.Node
import PcmkVerif.Model.Attrd.Cluster
import PcmkVerif.Model.Attrd.Trace

/-!
# The attribute manager (`pacemaker-attrd`)

A model of the attribute manager of every node of a cluster, as a transition system to be
explored: its data (`Types`), what one node does (`Node`), and the cluster with its faults,
clients and properties (`Cluster`), and what a trace of the test bed shows of it (`Trace`).
-/
