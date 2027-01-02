-- SPDX-License-Identifier: GPL-2.0-or-later
import PcmkVerif.Model.Rule.Types
import PcmkVerif.Model.Rule.Range
import PcmkVerif.Model.Rule.DateExpr
import PcmkVerif.Model.Rule.Compare
import PcmkVerif.Model.Rule.Interval
import PcmkVerif.Model.Rule.Conditions
import PcmkVerif.Model.Rule.Blocks

/-!
# Rules

The model of rules (`lib/common/rules.c`): of their conditions, how they are combined, and which of several blocks
with rules gives the value of an option (`lib/pengine/rules.c`).
`PcmkVerif.Model.Rule.Design` and `PcmkVerif.Model.Rule.Expect` hold what the C code does and what we
expect, written without it.
-/
