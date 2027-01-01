-- SPDX-License-Identifier: GPL-2.0-or-later
import PcmkVerif.Model.Date.Types

/-!
# Rules: the data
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

/-! ## Conditions on node attributes -/

/-- The operations of an `expression`.

upstream: lib/common/rules.c:pcmk__parse_comparison @ Pacemaker-2.1.11 -/
inductive AttributeOperation where
  | defined
  | notDefined
  | eq
  | ne
  | lt
  | lte
  | gt
  | gte
  deriving DecidableEq, Repr

/-- The name of an operation in the configuration.

upstream: lib/common/rules.c:pcmk__parse_comparison @ Pacemaker-2.1.11 -/
def AttributeOperation.name : AttributeOperation → String
  | .defined => "defined"
  | .notDefined => "not_defined"
  | .eq => "eq"
  | .ne => "ne"
  | .lt => "lt"
  | .lte => "lte"
  | .gt => "gt"
  | .gte => "gte"

/-- The types as which values are compared; `unknown` is any other that is named.

upstream: lib/common/rules.c:pcmk__parse_type @ Pacemaker-2.1.11 -/
inductive ComparedAs where
  | string
  | integer
  | number
  | version
  | unknown
  deriving DecidableEq, Repr

/-- The name of a type in the configuration.

upstream: lib/common/rules.c:pcmk__parse_type @ Pacemaker-2.1.11 -/
def ComparedAs.name : ComparedAs → Option String
  | .string => some "string"
  | .integer => some "integer"
  | .number => some "number"
  | .version => some "version"
  | .unknown => none

end PcmkVerif.Model.Rule
