-- SPDX-License-Identifier: GPL-2.0-or-later
import PcmkVerif.Model.Score

/-!
# Placement: the data

What the model of placement and its design properties share.
-/

namespace PcmkVerif.Model.Placement

/-- Whether a resource is looked for on a node, by `resource-discovery`.

upstream: include/crm/common/nodes.h:pe_discover_e @ Pacemaker-2.1.11 -/
inductive Discovery where
  | always
  | never
  | exclusive
  deriving DecidableEq, Repr

/-- The order in which one replaces another: `exclusive` over `never` over `always`.

upstream: lib/pacemaker/pcmk_sched_location.c:pcmk__apply_location @ Pacemaker-2.1.11 -/
def Discovery.rank : Discovery → Nat
  | .always => 0
  | .never => 1
  | .exclusive => 2

/-- What a resource has for a node in its table of allowed nodes.

upstream: include/crm/common/nodes.h:pe_node_s @ Pacemaker-2.1.11 (`weight` and `rsc_discover_mode`) -/
structure Entry where
  score : Int
  discovery : Discovery := .always
  deriving DecidableEq, Repr

/-- The values of `node-health-strategy`.

upstream: include/crm/common/health_internal.h:pcmk__health_strategy @ Pacemaker-2.1.11 -/
inductive Strategy where
  | none
  | noRed
  | onlyGreen
  | progressive
  | custom
  deriving DecidableEq, Repr

end PcmkVerif.Model.Placement
