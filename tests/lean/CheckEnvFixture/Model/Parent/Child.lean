-- SPDX-License-Identifier: GPL-2.0-or-later
-- A fixture of tests/scripts/test_check_env.py: scripts/lean/CheckEnv.lean must report the
-- violations marked BAD here and nothing else. Not part of the library PcmkVerif.

namespace CheckEnvFixture.Model.Parent

/-- Correct: a module without submodules.

upstream: none (a fixture) -/
def inChild : Nat := 0

end CheckEnvFixture.Model.Parent
