-- SPDX-License-Identifier: GPL-2.0-or-later
-- A fixture of tests/scripts/test_check_env.py: scripts/lean/CheckEnv.lean must report the
-- violations marked BAD here and nothing else. Not part of the library PcmkVerif.
import CheckEnvFixture.Spec.ImportsModel
import CheckEnvFixture.Model.Basic
import CheckEnvFixture.Model.Bad
import CheckEnvFixture.Model.Parent
import CheckEnvFixture.Model.Group
import CheckEnvFixture.Proofs.ImportsCli
import CheckEnvFixture.Extra
-- BAD: the library root imports Cli.
import CheckEnvFixture.Cli.Main
