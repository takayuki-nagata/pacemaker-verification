-- SPDX-License-Identifier: GPL-2.0-or-later
-- A fixture of tests/scripts/test_check_env.py: scripts/lean/CheckEnv.lean must report the
-- violations marked BAD here and nothing else. Not part of the library PcmkVerif.
-- BAD: no layer is called Extra.

namespace CheckEnvFixture.Extra

/-- Anything. -/
def x : Nat := 0

end CheckEnvFixture.Extra
