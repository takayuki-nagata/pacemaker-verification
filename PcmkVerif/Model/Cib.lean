-- SPDX-License-Identifier: GPL-2.0-or-later
import PcmkVerif.Model.Cib.Version
import PcmkVerif.Model.Cib.Types
import PcmkVerif.Model.Cib.Node
import PcmkVerif.Model.Cib.Cluster
import PcmkVerif.Model.Cib.Properties
import PcmkVerif.Model.Cib.Trace

/-!
# The CIB manager (`pacemaker-based`)

A model of parts of the CIB manager: how it reads and compares the versions of CIBs and
patchsets (`Version`), and the copies of the CIB that the CIB managers of a cluster keep
alike, with the join of the controller that decides which copy wins, as a transition system
to be explored: its data (`Types`), what one node does (`Node`), the cluster with its
faults and clients (`Cluster`), and the properties its explorations check (`Properties`).
-/
