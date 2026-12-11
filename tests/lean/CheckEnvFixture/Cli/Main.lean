-- SPDX-License-Identifier: GPL-2.0-or-later
-- A fixture of tests/scripts/test_check_env.py: scripts/lean/CheckEnv.lean must report the
-- violations marked BAD here and nothing else. Not part of the library PcmkVerif.
import CheckEnvFixture.Model.Basic
import CheckEnvFixture.Spec.OnlyCli

namespace CheckEnvFixture.Cli

/-- Allowed: partial in Cli. -/
partial def loop (n : Nat) : IO Unit := if n = 0 then pure () else loop (n - 1)

end CheckEnvFixture.Cli
