-- SPDX-License-Identifier: GPL-2.0-or-later
import PcmkVerif.Spec.Basic
import PcmkVerif.Model.Basic

/-!
# Proofs layer

Theorems that the model satisfies the specification. `scripts/lean/CheckAxioms.lean` checks
that every theorem here depends only on the standard axioms.
-/

namespace PcmkVerif.Proofs

/-- A trivial theorem that keeps the axiom check exercised until real proofs arrive. -/
theorem upstreamTag_ne_empty : PcmkVerif.Model.upstreamTag ≠ "" := by
  decide

end PcmkVerif.Proofs
