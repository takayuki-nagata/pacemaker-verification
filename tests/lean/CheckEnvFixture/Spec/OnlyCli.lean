-- SPDX-License-Identifier: GPL-2.0-or-later
-- A fixture of tests/scripts/test_check_env.py: scripts/lean/CheckEnv.lean must report the
-- violations marked BAD here and nothing else. Not part of the library PcmkVerif.
-- BAD: only Cli imports this module, so the library root (and spec.lock) misses it.

namespace CheckEnvFixture.Spec

/-- A proposition that only the executable sees. -/
def OnlyCli : Prop := True

end CheckEnvFixture.Spec
