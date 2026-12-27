-- SPDX-License-Identifier: GPL-2.0-or-later
import PcmkVerif.Model.Controld.Types
import PcmkVerif.Model.Controld.Node

/-!
# The controller (`pacemaker-controld`)

A model of one controller as it takes part in the election of the DC and in the join: its data
(`Types`), and what it does with a message, a change of the membership, a timer and an answer of its
CIB manager (`Node`). There is no cluster of controllers yet, so nothing is explored.
-/
