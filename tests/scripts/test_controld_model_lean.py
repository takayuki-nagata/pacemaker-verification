# SPDX-License-Identifier: GPL-2.0-or-later
"""Tests of the models of one controller and of a cluster of them (PcmkVerif.Model.Controld). The
models are Lean code: tests/lean/ControldCheck.lean and ControldClusterCheck.lean check their functions
and replay runs with `#guard`, which this runs through lake."""

from __future__ import annotations

import shutil
import subprocess
import unittest
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]


def lake(*args: str) -> subprocess.CompletedProcess[str]:
    return subprocess.run(["lake", *args], cwd=ROOT, capture_output=True, text=True, check=False)


@unittest.skipUnless(shutil.which("lake"), "lake is not on PATH")
class ControldModel(unittest.TestCase):
    @classmethod
    def setUpClass(cls) -> None:
        built = lake("build", "PcmkVerif")
        if built.returncode != 0:
            raise AssertionError(f"lake build failed:\n{built.stdout}{built.stderr}")

    def guards(self, name: str) -> None:
        result = lake("env", "lean", f"tests/lean/{name}.lean")
        self.assertEqual(result.returncode, 0, result.stdout + result.stderr)
        self.assertEqual(result.stdout + result.stderr, "")

    def test_one(self) -> None:
        self.guards("ControldCheck")

    def test_cluster(self) -> None:
        self.guards("ControldClusterCheck")
