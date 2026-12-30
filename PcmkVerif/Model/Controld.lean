-- SPDX-License-Identifier: GPL-2.0-or-later
import PcmkVerif.Model.Controld.Types
import PcmkVerif.Model.Controld.Node
import PcmkVerif.Model.Controld.Cluster
import PcmkVerif.Model.Controld.Properties
import PcmkVerif.Model.Controld.Trace

/-!
# The controller (`pacemaker-controld`)

A model of the controllers as they take part in the election of the DC and in the join: the data of
one (`Types`), what it does with a message, a change of the membership, a timer and an answer of its
CIB manager (`Node`), a cluster of them under faults as a transition system (`Cluster`), the
properties to explore of it (`Properties`), and the validation of traces against it (`Trace`).
-/
