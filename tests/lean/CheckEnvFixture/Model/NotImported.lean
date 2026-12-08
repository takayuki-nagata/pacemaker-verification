-- SPDX-License-Identifier: GPL-2.0-or-later
-- A fixture of tests/scripts/test_check_env.py: scripts/lean/CheckEnv.lean must report the
-- violations marked BAD here and nothing else. Not part of the library PcmkVerif.
-- BAD: the library root does not import this module, so it escapes the other checks.

namespace CheckEnvFixture.Model

/-- No upstream line, but never loaded. -/
def unchecked : Nat := 0

end CheckEnvFixture.Model
