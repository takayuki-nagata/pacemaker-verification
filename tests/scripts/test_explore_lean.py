# SPDX-License-Identifier: GPL-2.0-or-later
"""Tests of the explorer (PcmkVerif.Model.Explore) and of `pcmk-model explore`. The explorer is
Lean code: tests/lean/ExploreCheck.lean checks it on small systems with `#guard`, which this
runs through lake, and the command line runs as the built pcmk-model."""

from __future__ import annotations

import json
import shutil
import subprocess
import unittest
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
MODEL = ROOT / ".lake" / "build" / "bin" / "pcmk-model"


def lake(*args: str) -> subprocess.CompletedProcess[str]:
    return subprocess.run(["lake", *args], cwd=ROOT, capture_output=True, text=True, check=False)


def model(*args: str, stdin: str = "") -> subprocess.CompletedProcess[str]:
    return subprocess.run([str(MODEL), *args], cwd=ROOT, input=stdin, capture_output=True, text=True,
                          check=False)


@unittest.skipUnless(shutil.which("lake"), "lake is not on PATH")
class Explore(unittest.TestCase):
    @classmethod
    def setUpClass(cls) -> None:
        built = lake("build", "pcmk-model")
        if built.returncode != 0:
            raise AssertionError(f"lake build failed:\n{built.stdout}{built.stderr}")

    def test_guards(self) -> None:
        result = lake("env", "lean", "tests/lean/ExploreCheck.lean")
        self.assertEqual(result.returncode, 0, result.stdout + result.stderr)
        self.assertEqual(result.stdout + result.stderr, "")

    def test_usage_errors(self) -> None:
        for args, reason in [
            ([], "--model is required"),
            (["--model", "nope"], "--bounds is required"),
            (["--model", "nope", "--bounds", "{}"], "unknown model nope"),
            (["--model", "nope", "--bounds", "{}", "--max-states", "x"], "not a natural number"),
            (["--model", "nope", "--bounds", "{}", "--bogus"], "unexpected argument --bogus"),
            (["--bounds", "{}", "--model"], "--model needs a value"),
        ]:
            with self.subTest(args=args):
                result = model("explore", *args)
                self.assertEqual(result.returncode, 2, result.stderr)
                self.assertIn(reason, result.stderr)
                self.assertIn("usage: pcmk-model explore", result.stderr)
                self.assertEqual(result.stdout, "")

    def test_other_commands(self) -> None:
        self.assertEqual(model("--bogus").returncode, 2)
        version = model("--version")
        self.assertEqual(version.returncode, 0)
        self.assertIn("Pacemaker-2.1.11", version.stdout)
        # The requests of the differential tests still work.
        answer = model(stdin='{"op": "add_scores", "input": {"a": 1, "b": 2}}\n')
        self.assertEqual([json.loads(line) for line in answer.stdout.splitlines()], [{"ok": 3}])
        unknown = model(stdin='{"op": "nope", "input": {}}\n')
        self.assertEqual(json.loads(unknown.stdout), {"unsupported": "unknown operation: nope"})
