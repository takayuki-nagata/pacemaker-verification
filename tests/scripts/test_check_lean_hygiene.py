# SPDX-License-Identifier: GPL-2.0-or-later
"""Tests of scripts/check_lean_hygiene.py, the pre-commit check of staged Lean files."""

from __future__ import annotations

import contextlib
import io
import os
import subprocess
import tempfile
import unittest
from pathlib import Path

from scripts import check_lean_hygiene as lh

MODEL = "PcmkVerif/Model/X.lean"


class Check(unittest.TestCase):
    def test_obvious_sorry_and_admit(self) -> None:
        for src in [
            "theorem t : True := by sorry\n",
            "theorem t : True := sorry\n",
            "theorem t : True := by\n  sorry\n",
            "example : True := by\n  · admit\n",
            "def f : Nat → Nat\n  | _ => sorry\n",
            "theorem t : True := (by sorry)\n",
        ]:
            with self.subTest(src=src):
                self.assertTrue(lh.check(MODEL, src))

    def test_no_string_state_to_break(self) -> None:
        # Each of these once made the old scanner read the rest of the file as a string.
        for before in ["def c := '\"'", 'def r := r#"a"b"#', 'def s := s!"{1}"', 'def t := "a\\"b"']:
            with self.subTest(before=before):
                self.assertTrue(lh.check(MODEL, f"{before}\ntheorem t : True := by sorry\n"))

    def test_skip_kernel(self) -> None:
        self.assertEqual(
            lh.check(MODEL, "set_option debug.skipKernelTC true in\ntheorem t : True := trivial\n"),
            [f"{MODEL}:1: forbidden `debug.skipKernelTC`"],
        )

    def test_not_obvious(self) -> None:
        src = (
            "def sorryCount := 1\n"
            "theorem foo.admit' : True := trivial\n"
            "def x := sorryCount\n"
            "/-- A proof without a sorry in it. -/\n"
            "theorem t : True := trivial -- not by sorry\n"
        )
        self.assertEqual(lh.check(MODEL, src), [])

    def test_library_files(self) -> None:
        self.assertTrue(lh.is_library_file("PcmkVerif.lean"))
        self.assertTrue(lh.is_library_file("PcmkVerif/Cli/Main.lean"))
        self.assertFalse(lh.is_library_file("tests/lean/CheckEnvFixture/Model/Bad.lean"))
        self.assertFalse(lh.is_library_file("PcmkVerif/README.md"))


class Staged(unittest.TestCase):
    """main --staged in a scratch repository, as the pre-commit hook runs it."""

    def setUp(self) -> None:
        self.tmp = tempfile.TemporaryDirectory()
        self.repo = Path(self.tmp.name)
        subprocess.run(["git", "init", "-q", str(self.repo)], check=True)
        (self.repo / "PcmkVerif").mkdir()
        self.cwd = Path.cwd()
        os.chdir(self.repo)

    def tearDown(self) -> None:
        os.chdir(self.cwd)
        self.tmp.cleanup()

    def stage(self, rel: str, text: str) -> None:
        (self.repo / rel).write_text(text, encoding="utf-8")
        subprocess.run(["git", "add", rel], cwd=self.repo, check=True)

    def run_main(self, *args: str) -> tuple[int, str, str]:
        out, err = io.StringIO(), io.StringIO()
        with contextlib.redirect_stdout(out), contextlib.redirect_stderr(err):
            code = lh.main(list(args))
        return code, out.getvalue(), err.getvalue()

    def test_staged_content_is_checked(self) -> None:
        self.stage("PcmkVerif/A.lean", "theorem t : True := by sorry\n")
        (self.repo / "PcmkVerif/A.lean").write_text("theorem t : True := trivial\n", encoding="utf-8")
        self.stage("tests.lean", "theorem t : True := by sorry\n")  # not the library
        code, _, err = self.run_main("--staged")
        self.assertEqual(code, 1)
        self.assertIn("PcmkVerif/A.lean:1: forbidden `sorry`", err)
        self.assertNotIn("tests.lean", err)

    def test_clean(self) -> None:
        self.stage("PcmkVerif/A.lean", "theorem t : True := trivial\n")
        self.assertEqual(self.run_main("--staged"), (0, "lean-hygiene: OK (1 staged files)\n", ""))

    def test_usage(self) -> None:
        self.assertEqual(self.run_main()[0], 2)
        self.assertEqual(self.run_main("--tree")[0], 2)
