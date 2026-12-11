-- SPDX-License-Identifier: GPL-2.0-or-later
-- A fixture of tests/scripts/test_check_env.py: scripts/lean/CheckEnv.lean must report the
-- violations marked BAD here and nothing else. Not part of the library PcmkVerif.
-- BAD: a module with submodules declares a constant (leanchecker cannot check it alone).
import CheckEnvFixture.Model.Parent.Child

namespace CheckEnvFixture.Model

/-- Declared beside submodules.

upstream: none (a fixture) -/
def inParent : Nat := CheckEnvFixture.Model.Parent.inChild

end CheckEnvFixture.Model
