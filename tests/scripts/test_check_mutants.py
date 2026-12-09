# SPDX-License-Identifier: GPL-2.0-or-later
"""Tests of scripts/check_mutants.py on made-up results (mutmut itself runs elsewhere)."""

from __future__ import annotations

import io
import json
import os
import tempfile
import unittest
from contextlib import redirect_stderr, redirect_stdout
from pathlib import Path
from unittest import mock

from scripts import check_mutants


class CheckMutantsTest(unittest.TestCase):
    def test_score(self) -> None:
        statuses = ["killed", "timeout", "caught by type check", "survived", "no tests", "suspicious",
                    "segfault", "skipped", "not checked"]
        self.assertEqual(check_mutants.score(statuses), (3, 7, 1))

    def test_check(self) -> None:
        results = {"a.py": ["killed"] * 9 + ["survived"], "b.py": ["killed", "not checked"],
                   "c.py": ["survived"], "e.py": ["skipped"]}
        floors = {"a.py": 90, "b.py": 50, "c.py": 1, "d.py": 50, "e.py": 100}
        self.assertEqual(check_mutants.check(results, floors), [
            "b.py: 1 mutants were not checked; the run did not finish",
            "c.py: 0.0% killed (0/1) is below its floor of 1%",
            "d.py: has a floor but no mutants",
        ])
        self.assertEqual(check_mutants.check({"x.py": ["killed"]}, {}),
                         ["x.py: 1/1 killed, but has no floor in FLOORS"])

    def test_collect_reads_mutmuts_results(self) -> None:
        """collect() on a project of one file with results as mutmut stores them."""
        from mutmut.configuration import reset_config
        with tempfile.TemporaryDirectory() as d:
            root = Path(d)
            (root / "pyproject.toml").write_text('[tool.mutmut]\nsource_paths = ["a.py", "b.py"]\n')
            (root / "a.py").write_text("x = 1\n")
            (root / "b.py").write_text("y = 2\n")  # no results: left out
            (root / "mutants").mkdir()
            meta = {"exit_code_by_key": {"a.x__mutmut_1": 1, "a.x__mutmut_2": 0, "a.x__mutmut_3": 34},
                    "durations_by_key": {}, "estimated_durations_by_key": {}}
            (root / "mutants/a.py.meta").write_text(json.dumps(meta))
            cwd = os.getcwd()
            reset_config()
            try:
                os.chdir(root)
                self.assertEqual(check_mutants.collect(), {"a.py": ["killed", "survived", "skipped"]})
            finally:
                os.chdir(cwd)
                reset_config()

    def test_main_outside_a_project(self) -> None:
        with mock.patch.object(check_mutants, "collect", side_effect=FileNotFoundError("no source_paths")):
            err = io.StringIO()
            with redirect_stderr(err):
                self.assertEqual(check_mutants.main([]), 2)
        self.assertIn("no source_paths", err.getvalue())

    def run_main(self, results: dict[str, list[str]], floors: dict[str, int]) -> tuple[int, str, str]:
        out, err = io.StringIO(), io.StringIO()
        with mock.patch.object(check_mutants, "collect", return_value=results), \
                mock.patch.object(check_mutants, "FLOORS", floors), redirect_stdout(out), redirect_stderr(err):
            code = check_mutants.main([])
        return code, out.getvalue(), err.getvalue()

    def test_main(self) -> None:
        code, out, _ = self.run_main({"a.py": ["killed", "survived"]}, {"a.py": 50})
        self.assertEqual(code, 0)
        self.assertIn("check-mutants: a.py: 1/2 killed", out)
        self.assertIn("check-mutants: OK (1 files", out)
        code, _, err = self.run_main({"a.py": ["survived"]}, {"a.py": 50})
        self.assertEqual(code, 1)
        self.assertIn("FAILED (1 problems)", err)
        code, _, err = self.run_main({}, {})
        self.assertEqual(code, 2)
        self.assertIn("no results", err)


if __name__ == "__main__":
    unittest.main()
