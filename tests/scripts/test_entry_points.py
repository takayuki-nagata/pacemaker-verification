# SPDX-License-Identifier: GPL-2.0-or-later
"""The command-line entry points start when run as files, the way the hooks and the documents
run them (`python3 -I path/to/script.py`). The other tests call their main() in-process."""

from __future__ import annotations

import subprocess
import sys
import unittest
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]

ENTRY_POINTS = [
    "scripts/check_public_safety.py",
    "scripts/check_mutants.py",
    "scripts/fork_issue.py",
    "scripts/inventory",  # a package with __main__.py
    "scripts/spacetime.py",
    "difftest/run.py",
    "explore/run.py",
    "testbed/run.py",
    "testbed/reduce_attrd.py",
    "testbed/design_cib.py",
    "testbed/design_controld.py",
    "testbed/expect_cib.py",
    "testbed/reduce_cib.py",
    "testbed/reduce_controld.py",
    "testbed/validate.py",
    "testbed/perturb.py",
    "testbed/mutate.py",
]


class EntryPoints(unittest.TestCase):
    def test_help(self) -> None:
        for rel in ENTRY_POINTS:
            with self.subTest(script=rel):
                result = subprocess.run(
                    [sys.executable, "-I", str(ROOT / rel), "--help"],
                    cwd=ROOT / "tests",  # not the top level: the script must find it itself
                    capture_output=True,
                    text=True,
                    check=False,
                )
                self.assertEqual(result.returncode, 0, result.stderr)
                self.assertIn("usage:", result.stdout)

    def run_file(self, rel: str, *args: str, stdin: str = "") -> int:
        return subprocess.run(
            [sys.executable, "-I", str(ROOT / rel), *args],
            cwd=ROOT / "tests",
            input=stdin,
            capture_output=True,
            text=True,
            check=False,
        ).returncode

    def test_hooks(self) -> None:
        """The scripts the git and Claude Code hooks run, which take no --help."""
        self.assertEqual(self.run_file("scripts/check_lean_hygiene.py", "--bogus"), 2)  # usage error
        self.assertEqual(self.run_file("scripts/guard.py", stdin="{}"), 0)
        self.assertEqual(self.run_file("scripts/guard.py", stdin="not json"), 0)  # asks, never blocks
