-- SPDX-License-Identifier: GPL-2.0-or-later
/-!
# Model layer

Executable reference model that follows the C implementation of Pacemaker 2.1.11. Every
definition names the upstream function it models in its docstring:

    upstream: <path>:<function> @ Pacemaker-2.1.11

or, for what comes from the C library or has no counterpart upstream, one of

    upstream: C library `<name>`
    upstream: none (<why>)

Definitions here must be computable; the differential tests run them through `pcmk-model`.
-/

namespace PcmkVerif.Model

/-- The upstream release this model follows.

upstream: none (the release tag itself) -/
def upstreamTag : String := "Pacemaker-2.1.11"

end PcmkVerif.Model
