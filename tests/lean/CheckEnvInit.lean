-- SPDX-License-Identifier: GPL-2.0-or-later
-- A fixture of tests/scripts/test_check_env.py: scripts/lean/CheckEnv.lean must refuse this
-- library before running its `initialize` code, and report the import from outside it.
-- Not part of the library PcmkVerif.
-- BAD: imports a module that is neither in this library nor in the toolchain.
import CheckEnvFixture.Model.Basic

namespace CheckEnvInit

-- BAD: initialization code, which would run if CheckEnv loaded the extensions.
initialize ran : Unit ← IO.eprintln "check-env-fixture: initializer ran"

end CheckEnvInit
