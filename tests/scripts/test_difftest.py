# SPDX-License-Identifier: GPL-2.0-or-later
"""Tests of the differential-test driver (difftest/), without the oracle.

Run with `python3 -I -m unittest discover -s tests/scripts`.
"""

from __future__ import annotations

import sys
import unittest
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT))

from difftest import driver, run, scores  # noqa: E402

PY = sys.executable


def echo_cmd(answers: list[str]) -> list[str]:
    """A program that reads its input and prints the given lines, one per input line."""
    script = (
        "import sys\n"
        f"answers = {answers!r}\n"
        "for i, _ in enumerate(sys.stdin):\n"
        "    print(answers[i % len(answers)])\n"
    )
    return [PY, "-I", "-c", script]


class CompareTest(unittest.TestCase):
    def test_classifies(self):
        reqs = [{"op": "x", "input": i} for i in range(5)]
        model = [{"ok": 1}, {"unsupported": "r"}, {"ok": 2}, {"error": "e"}, {"ok": 3}]
        oracle = [{"ok": 1}, {"ok": 9}, {"ok": 3}, {"error": "e"}, {"error": "h"}]
        s = driver.compare(reqs, model, oracle)
        self.assertEqual((s.agree, s.skipped, len(s.disagreements), s.compared), (1, 1, 3, 4))
        self.assertEqual([d.request["input"] for d in s.disagreements], [2, 3, 4])

    def test_tallies_by_operation(self):
        reqs = [{"op": "a", "input": 1}, {"op": "a", "input": 2}, {"op": "b", "input": 3}]
        s = driver.compare(reqs, [{"ok": 1}, {"unsupported": "r"}, {"ok": 1}],
                           [{"ok": 1}, {"ok": 1}, {"ok": 2}])
        s.add(driver.compare(reqs[:1], [{"ok": 1}], [{"ok": 1}]))
        self.assertEqual(s.by_op, {"a": {"agree": 2, "disagree": 0, "skipped": 1},
                                   "b": {"agree": 0, "disagree": 1, "skipped": 0}})

    def test_count_mismatch_is_an_error(self):
        with self.assertRaises(ValueError):
            driver.compare([{}], [], [{}])

    def test_run_batches(self):
        reqs = [{"op": "add_scores", "input": {"a": i, "b": 0}} for i in range(7)]
        s = driver.run(echo_cmd(['{"ok":1}']), echo_cmd(['{"ok":1}', '{"ok":2}']), reqs,
                       scores.to_oracle, batch=3)
        # batches of 3, 3 and 1: the oracle's answer alternates within each batch
        self.assertEqual((s.agree, len(s.disagreements)), (5, 2))

    def test_run_fails_on_exit_status(self):
        with self.assertRaises(RuntimeError):
            driver.run_lines([PY, "-I", "-c", "import sys; sys.exit(3)"], ["x"])


class CampaignTest(unittest.TestCase):
    def test_record(self):
        reqs = [{"op": "add_scores", "input": 1}, {"op": "char2score", "input": 2},
                {"op": "char2score", "input": 3}]
        s = driver.compare(reqs, [{"ok": 1}, {"ok": 1}, {"unsupported": "r"}],
                           [{"ok": 1}, {"ok": 2}, {"ok": 1}])
        rec = run.campaign("scores", s, 3, 7, "f" * 40, "tag")
        self.assertEqual(rec["targets"], ["scores/add_scores", "scores/char2score"])
        self.assertEqual(rec["result"]["by_target"]["scores/char2score"],
                         {"compared": 1, "agree": 0, "disagree": 1, "skipped": 1})
        self.assertEqual((rec["result"]["compared"], rec["result"]["skipped"]), (2, 1))
        self.assertEqual((rec["params"], rec["image"], rec["kind"]), ({"seed": 3, "count": 7}, "tag", "difftest"))
        self.assertNotIn("id", rec)


class ScoresTest(unittest.TestCase):
    def test_encode_str(self):
        self.assertEqual(scores.encode_str(None), "null")
        self.assertEqual(scores.encode_str(""), "x")
        self.assertEqual(scores.encode_str(" -1"), "x202d31")

    def test_to_oracle(self):
        self.assertEqual(scores.to_oracle({"op": "add_scores", "input": {"a": 1, "b": -2}}), "add 1 -2")
        self.assertEqual(scores.to_oracle({"op": "readable_score", "input": {"score": 5}}), "readable 5")
        self.assertEqual(
            scores.to_oracle({"op": "char2score", "input": {"score": "red"}}), "char2score x726564 0 0 0"
        )
        self.assertEqual(
            scores.to_oracle({"op": "parse_score", "input": {
                "score": None, "default": 4, "health": {"red": 1, "yellow": 2, "green": 3}}}),
            "parse null 4 1 2 3",
        )

    def test_requests_are_deterministic_and_cover_every_operation(self):
        a = list(scores.requests(seed=7, count=50))
        b = list(scores.requests(seed=7, count=50))
        self.assertEqual(a, b)
        self.assertEqual({r["op"] for r in a},
                         {"add_scores", "readable_score", "char2score", "parse_score"})
        for r in a:
            scores.to_oracle(r)  # every request has an oracle line


if __name__ == "__main__":
    unittest.main()
