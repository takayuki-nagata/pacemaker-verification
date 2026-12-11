# SPDX-License-Identifier: GPL-2.0-or-later
"""Tests of scripts/lean/CheckEnv.lean against the fixture libraries in tests/lean:
CheckEnvFixture, with one deliberate violation per declaration marked BAD, and CheckEnvInit,
whose `initialize` code CheckEnv must refuse before running it. CheckEnv is a Lean program, so
it runs through lake as a subprocess; check_all.sh runs it on PcmkVerif itself."""

from __future__ import annotations

import shutil
import subprocess
import unittest
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
FIXTURE = "CheckEnvFixture"

# Every problem the fixture must produce, as (subject, a fragment of the reason).
EXPECTED = [
    (f"{FIXTURE}", "layer Root must not import CheckEnvFixture.Cli.Main"),
    (f"{FIXTURE}.Spec.ImportsModel", "layer Spec must not import CheckEnvFixture.Model.Basic"),
    (f"{FIXTURE}.Proofs.ImportsCli", "layer Proofs must not import CheckEnvFixture.Cli.Main"),
    (f"{FIXTURE}.Extra", "in no layer"),
    (f"{FIXTURE}.Model.NotImported", "not imported by"),
    (f"{FIXTURE}.Model.noDoc", "no docstring"),
    (f"{FIXTURE}.Model.noLine", "no `upstream:` line"),
    (f"{FIXTURE}.Model.missingFile", "no file upstream/pacemaker/lib/common/no_such_file.c"),
    (f"{FIXTURE}.Model.missingName", "does not contain the identifier no_such_function_anywhere"),
    (f"{FIXTURE}.Model.wrongTag", "names tag Pacemaker-2.1.10"),
    (f"{FIXTURE}.Model.escapes", "is not `<path>:<name> @ <tag>`"),
    (f"{FIXTURE}.Model.unknownForm", "is neither"),
    (f"{FIXTURE}.Model.spin._unsafe_rec", "partial definitions are allowed only in"),
    (f"{FIXTURE}.Model.spinWhere.go._unsafe_rec", "partial definitions are allowed only in"),
    (f"{FIXTURE}.Model.ping._unsafe_rec", "partial definitions are allowed only in"),
    (f"{FIXTURE}.Model.pong._unsafe_rec", "partial definitions are allowed only in"),
    (f"{FIXTURE}.Model.fixLoop._unsafe_rec", "partial definitions are allowed only in"),
    (f"{FIXTURE}.Model.fixPrivate._unsafe_rec", "partial definitions are allowed only in"),
    (f"{FIXTURE}.Model.fixA._unsafe_rec", "partial definitions are allowed only in"),
    (f"{FIXTURE}.Model.fixB._unsafe_rec", "partial definitions are allowed only in"),
    (f"{FIXTURE}.Model.unsafeDef", "is unsafe"),
    (f"{FIXTURE}.Model.replaced", "is @[implemented_by"),
    (f"{FIXTURE}.Model.external", "is @[extern]"),
    (f"{FIXTURE}.Model.fixtureAxiom", "depends on axioms"),
    (f"{FIXTURE}.Model.sorried", "depends on axioms [sorryAx]"),
    (f"{FIXTURE}.Model.hidden", "no docstring"),
    (f"{FIXTURE}.Model._underscore", "no docstring"),
    (f"{FIXTURE}.Model.partOfName", "does not contain the identifier pcmk__add"),
    (f"{FIXTURE}.Model.Forged.ctorIdx._impl", "is unsafe"),
    (f"{FIXTURE}.Model.Forged.ctorIdx", "is @[implemented_by"),
    (f"{FIXTURE}.Model.Parent", "has submodules, so it may only import"),
    (f"{FIXTURE}.Spec.OnlyCli", f"imported only through {FIXTURE}.Cli"),
]


def lake(*args: str) -> subprocess.CompletedProcess[str]:
    return subprocess.run(["lake", *args], cwd=ROOT, capture_output=True, text=True, check=False)


def check_env(*args: str, root: str = FIXTURE) -> subprocess.CompletedProcess[str]:
    return lake("env", "lean", "--run", "scripts/lean/CheckEnv.lean", "--root", root,
                "--src", "tests/lean", *args)


@unittest.skipUnless(shutil.which("lake"), "lake is not on PATH")
class CheckEnv(unittest.TestCase):
    @classmethod
    def setUpClass(cls) -> None:
        built = lake("build", FIXTURE, "CheckEnvInit")
        if built.returncode != 0:
            raise AssertionError(f"lake build failed:\n{built.stdout}{built.stderr}")

    def test_reports_exactly_the_violations(self) -> None:
        result = check_env()
        self.assertEqual(result.returncode, 1, result.stderr)
        lines = [ln.removeprefix("check-env: ") for ln in result.stderr.splitlines()]
        problems = [ln for ln in lines if not ln.startswith("FAILED")]
        for subject, reason in EXPECTED:
            with self.subTest(subject=subject):
                self.assertTrue(
                    any(p.startswith(f"{subject}: ") and reason in p for p in problems),
                    f"missing {subject}: {reason}\n{result.stderr}",
                )
        # Nothing else: not the correct declarations, the derived instances, the generated
        # ctorIdx, the partial definition in Cli, nor Model.Group, which has submodules and
        # only imports.
        self.assertEqual(len(problems), len(EXPECTED), result.stderr)
        self.assertIn(f"FAILED ({len(EXPECTED)} problems)", result.stderr)

    def test_names(self) -> None:
        result = check_env("--names")
        self.assertEqual(result.returncode, 0, result.stderr)
        listed = dict(line.split(" ", 1)[::-1] for line in result.stdout.splitlines())
        names = list(listed)
        self.assertEqual(names, sorted(names))
        self.assertEqual(len(names), len(result.stdout.splitlines()))
        # the kind of each declaration (a partial definition is an opaque constant)
        for name, kind in [("Model.goodPath", "def"), ("Model.GoodType", "inductive"),
                           ("Proofs.fine", "theorem"), ("Cli.loop", "opaque"),
                           ("Model.fixtureAxiom", "axiom")]:
            self.assertEqual(listed[f"{FIXTURE}.{name}"], kind, name)
        for name in ["Model.goodPath", "Model.GoodType", "Model.noDoc", "Model.hidden", "Cli.loop",
                     "Proofs.fine"]:
            self.assertIn(f"{FIXTURE}.{name}", names)
        generated = [n for n in names if "ctorIdx" in n or "match_" in n or "_unsafe_rec" in n]
        # Only the hand-written forgeries of the generated ctorIdx are listed.
        self.assertEqual(generated, [f"{FIXTURE}.Model.Forged.ctorIdx", f"{FIXTURE}.Model.Forged.ctorIdx._impl"])

    def test_initialize_is_refused_before_it_runs(self) -> None:
        for args in [(), ("--names",)]:
            with self.subTest(args=args):
                result = check_env(*args, root="CheckEnvInit")
                self.assertEqual(result.returncode, 1, result.stderr)
                self.assertNotIn("initializer ran", result.stdout + result.stderr)
                self.assertIn("check-env: CheckEnvInit: has `initialize` code", result.stderr)
                self.assertIn(
                    "check-env: CheckEnvFixture.Model.Basic: imported, but neither in CheckEnvInit"
                    " nor in the toolchain",
                    result.stderr,
                )
                self.assertIn("FAILED (2 problems; nothing else checked)", result.stderr)

    def test_usage(self) -> None:
        self.assertEqual(lake("env", "lean", "--run", "scripts/lean/CheckEnv.lean", "--bogus").returncode, 2)
