-- SPDX-License-Identifier: GPL-2.0-or-later
-- A fixture of tests/scripts/test_check_env.py: scripts/lean/CheckEnv.lean must report the
-- violations marked BAD here and nothing else. Not part of the library PcmkVerif.
-- BAD: Spec imports Model.
import CheckEnvFixture.Model.Basic

namespace CheckEnvFixture.Spec

/-- A proposition (Spec needs no upstream line). -/
def Fine : Prop := True

end CheckEnvFixture.Spec
