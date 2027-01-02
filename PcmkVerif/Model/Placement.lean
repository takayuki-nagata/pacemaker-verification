-- SPDX-License-Identifier: GPL-2.0-or-later
import PcmkVerif.Model.Placement.Types
import PcmkVerif.Model.Placement.Location
import PcmkVerif.Model.Placement.Resource
import PcmkVerif.Model.Placement.Assign

/-!
# Placement

The model of where a single primitive resource runs: the scores of the nodes (`lib/pacemaker/pcmk_sched_location.c`,
`pcmk_scheduler.c`, and what they use of `lib/pengine`), and the choice of a node (`pcmk_sched_primitive.c`).
`PcmkVerif.Model.Placement.Design` and `PcmkVerif.Model.Placement.Expect` hold what the C code does and what we expect,
written without it.
-/
