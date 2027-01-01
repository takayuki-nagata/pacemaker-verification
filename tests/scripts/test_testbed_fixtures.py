# SPDX-License-Identifier: GPL-2.0-or-later
"""Regression tests of the test bed's checks on whole runs, without a container.

Each file in tests/fixtures/testbed/ is a small run: the nodes, the merged trace (events),
the final snapshot, whether the cluster settled, files of the run directory (sanitizer
reports), the verdict every check of testbed/checks.py must give, and optionally the
counts bad-news reports (error lines, CIB resyncs). A fixture whose name starts with corpus-
covers a record of testbed/corpus/ (named in its "corpus" field): a run the checks once
failed wrongly, which they must now pass. Every corpus record has such a fixture (see
testbed/README.md).

Run with the other tests (see AGENTS.md, "Checks").
"""

from __future__ import annotations

import json
import tempfile
import unittest
from pathlib import Path
from typing import Any

from testbed import checks

ROOT = Path(__file__).resolve().parents[2]

FIXTURES = ROOT / "tests" / "fixtures" / "testbed"
CORPUS = ROOT / "testbed" / "corpus"
CHECKS = {"sanitizer", "crash", "bad-news", "single-dc", "cib-agree", "cib-replace-split",
          "cib-failed-create", "removed-gone", "dc-missing", "lost-noticed", "attrd-converge",
          "wait-local", "wait-cluster-stable", "exclusive", "quiesce"}
KEYS = {"description", "corpus", "nodes", "events", "snapshot", "quiesced", "files", "expect",
        "counts"}


def load(path: Path) -> dict[str, Any]:
    fx: dict[str, Any] = json.loads(path.read_text())
    return fx


def judge(fx: dict[str, Any]) -> dict[str, Any]:
    with tempfile.TemporaryDirectory() as d:
        run_dir = Path(d)
        for rel, text in fx.get("files", {}).items():
            p = run_dir / rel
            p.parent.mkdir(parents=True, exist_ok=True)
            p.write_text(text)
        return checks.run_all(run_dir, fx["nodes"], fx["events"], fx["snapshot"],
                              fx["quiesced"])


class FixtureTest(unittest.TestCase):
    def test_there_are_fixtures(self) -> None:
        self.assertGreater(len(list(FIXTURES.glob("*.json"))), 10)

    def test_every_check_gives_the_expected_verdict(self) -> None:
        for path in sorted(FIXTURES.glob("*.json")):
            with self.subTest(fixture=path.stem):
                fx = load(path)
                self.assertLessEqual(set(fx), KEYS)
                self.assertEqual(set(fx["expect"]), CHECKS)
                results = judge(fx)
                self.assertEqual(set(results), CHECKS)
                got = {name: r["ok"] for name, r in results.items()}
                self.assertEqual(got, fx["expect"], [results[c]["details"] for c in sorted(CHECKS)
                                                     if got[c] != fx["expect"][c]])
                for name, r in results.items():  # a failure says why
                    self.assertEqual(r["ok"], not r["details"], name)
                for key, n in fx.get("counts", {}).items():
                    self.assertEqual(results["bad-news"][key], n, key)

    def test_every_corpus_record_has_a_fixture(self) -> None:
        covered = {load(p).get("corpus") for p in FIXTURES.glob("*.json")}
        for record in sorted(CORPUS.glob("*.json")):
            with self.subTest(record=record.name):
                self.assertIn(record.name, covered)
        for path in FIXTURES.glob("*.json"):
            fx = load(path)
            if not path.stem.startswith("corpus-") and "corpus" not in fx:
                continue
            with self.subTest(fixture=path.stem):
                self.assertTrue(path.stem.startswith("corpus-") and "corpus" in fx)
                self.assertTrue((CORPUS / fx["corpus"]).is_file())
                self.assertTrue(all(fx["expect"].values()), "a corpus run must pass now")

    def test_failing_fixtures_fail_by_their_additions(self) -> None:
        """Each failing fixture fails because of what it adds to the clean run: without its
        own events, snapshot changes, files and settling, the run passes. (Which rule makes
        it fail is the expected verdicts' business.)"""
        clean = load(FIXTURES / "clean-run.json")
        self.assertTrue(all(clean["expect"].values()))
        for path in sorted(FIXTURES.glob("*.json")):
            fx = load(path)
            if all(fx["expect"].values()):
                continue
            with self.subTest(fixture=path.stem):
                base = dict(fx, snapshot=clean["snapshot"], files={}, quiesced=True,
                            events=[ev for ev in fx["events"] if ev in clean["events"]])
                self.assertTrue(all(r["ok"] for r in judge(base).values()))
