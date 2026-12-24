-- SPDX-License-Identifier: GPL-2.0-or-later
/-!
# Specification layer

Declarative statements of what Pacemaker is meant to do, written from the documentation
(*Pacemaker Explained*, *Pacemaker Administration* and the man pages of the tools) rather than
from the C code. Every declaration under
`PcmkVerif.Spec` is recorded in `spec.lock`; changing one needs the maintainer's approval
(see `AGENTS.md`, "Specification changes").

This module must not import anything under `PcmkVerif.Model` or `PcmkVerif.Proofs`.
-/

namespace PcmkVerif.Spec

end PcmkVerif.Spec
