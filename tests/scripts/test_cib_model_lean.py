# SPDX-License-Identifier: GPL-2.0-or-later
"""Tests of the model of the replicated CIB (PcmkVerif.Model.Cib). The model is Lean code:
tests/lean/CibCheck.lean checks its steps and replays runs of a small cluster with `#guard`,
which this runs through lake."""

from __future__ import annotations

import shutil
import subprocess
import unittest
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]


def lake(*args: str) -> subprocess.CompletedProcess[str]:
    return subprocess.run(["lake", *args], cwd=ROOT, capture_output=True, text=True, check=False)


@unittest.skipUnless(shutil.which("lake"), "lake is not on PATH")
class CibModel(unittest.TestCase):
    @classmethod
    def setUpClass(cls) -> None:
        built = lake("build", "PcmkVerif")
        if built.returncode != 0:
            raise AssertionError(f"lake build failed:\n{built.stdout}{built.stderr}")

    def test_guards(self) -> None:
        result = lake("env", "lean", "tests/lean/CibCheck.lean")
        self.assertEqual(result.returncode, 0, result.stdout + result.stderr)
        self.assertEqual(result.stdout + result.stderr, "")
