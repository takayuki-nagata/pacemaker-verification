-- SPDX-License-Identifier: GPL-2.0-or-later
-- A fixture of tests/scripts/test_check_env.py: scripts/lean/CheckEnv.lean must report the
-- violations marked BAD here and nothing else. Not part of the library PcmkVerif.
-- BAD: Proofs imports Cli.
import CheckEnvFixture.Cli.Main

namespace CheckEnvFixture.Proofs

/-- Fine. -/
theorem fine : True := trivial

end CheckEnvFixture.Proofs
