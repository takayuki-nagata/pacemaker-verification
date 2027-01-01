-- SPDX-License-Identifier: GPL-2.0-or-later
import PcmkVerif.Model.Date.Types

/-!
# Rules, conditions on the date and time: the data
-/

namespace PcmkVerif.Model.Rule

/-- What the evaluation of a condition on the date and time comes to. A rule takes `within` for
passing, and for a date specification `ok`; the others do not pass.

upstream: include/crm/common/results.h:pcmk_rc_within_range @ Pacemaker-2.1.11 (and `pcmk_rc_ok`,
`pcmk_rc_before_range`, `pcmk_rc_after_range` and `pcmk_rc_undetermined`) -/
inductive Outcome where
  | ok
  | within
  | before
  | after
  | undetermined
  deriving Repr, DecidableEq, Inhabited

end PcmkVerif.Model.Rule
