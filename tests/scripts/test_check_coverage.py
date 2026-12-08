# SPDX-License-Identifier: GPL-2.0-or-later
"""Tests of scripts/check_coverage.py, on small reports of `coverage json`."""

from __future__ import annotations

import contextlib
import io
import json
import tempfile
import unittest
from pathlib import Path
from typing import Any
from unittest import mock

from scripts import check_coverage as cc


def report(files: dict[str, tuple[float, int]]) -> dict[str, Any]:
    """A report with the given (percent covered, statements) per file."""
    return {"files": {name: {"summary": {"percent_covered": pct, "num_statements": n}}
                      for name, (pct, n) in files.items()}}


class Check(unittest.TestCase):
    FLOORS = {"a/x.py": 80, "a/y.py": 50}

    def test_at_or_above_the_floors(self) -> None:
        self.assertEqual(cc.check(report({"a/x.py": (80.0, 10), "a/y.py": (99.5, 3)}), self.FLOORS), [])

    def test_below_a_floor(self) -> None:
        problems = cc.check(report({"a/x.py": (79.9, 10), "a/y.py": (50.0, 3)}), self.FLOORS)
        self.assertEqual(problems, ["a/x.py: 79.9% is below its floor of 80%"])

    def test_file_without_a_floor(self) -> None:
        problems = cc.check(report({"a/x.py": (90.0, 1), "a/y.py": (90.0, 1), "a/z.py": (100.0, 1)}), self.FLOORS)
        self.assertEqual(problems, ["a/z.py: measured 100.0%, but has no floor in FLOORS"])

    def test_floor_without_a_file(self) -> None:
        problems = cc.check(report({"a/x.py": (90.0, 1)}), self.FLOORS)
        self.assertEqual(problems, ["a/y.py: has a floor but was not measured"])

    def test_empty_files_are_left_out(self) -> None:
        files = {"a/x.py": (90.0, 1), "a/y.py": (90.0, 1), "a/__init__.py": (100.0, 0)}
        self.assertEqual(cc.check(report(files), self.FLOORS), [])

    def test_malformed_reports(self) -> None:
        self.assertEqual(cc.check({}, self.FLOORS), ["the report has no files"])
        bad: dict[str, object] = {"files": {"a/x.py": {"summary": {"percent_covered": "high"}}}}
        self.assertEqual(cc.check(bad, self.FLOORS), ["a/x.py: no percent_covered in the report"])


class Main(unittest.TestCase):
    def run_main(self, *argv: str) -> tuple[int, str]:
        err = io.StringIO()
        with contextlib.redirect_stdout(io.StringIO()), contextlib.redirect_stderr(err):
            code = cc.main(list(argv))
        return code, err.getvalue()

    def test_exit_codes(self) -> None:
        with tempfile.TemporaryDirectory() as d:
            path = Path(d) / "report.json"
            path.write_text(json.dumps(report({"a/x.py": (80.0, 10)})), encoding="utf-8")
            with mock.patch.object(cc, "FLOORS", {"a/x.py": 80}):
                self.assertEqual(self.run_main(str(path)), (0, ""))
            with mock.patch.object(cc, "FLOORS", {"a/x.py": 81}):
                code, err = self.run_main(str(path))
                self.assertEqual(code, 1)
                self.assertIn("below its floor", err)
            self.assertEqual(self.run_main(str(Path(d) / "missing.json"))[0], 1)
        self.assertEqual(self.run_main()[0], 2)
