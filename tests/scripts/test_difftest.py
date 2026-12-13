# SPDX-License-Identifier: GPL-2.0-or-later
"""Tests of the differential-test driver (difftest/), without the oracle.

Run with the other tests (see AGENTS.md, "Checks").
"""

from __future__ import annotations

import json
import re
import sys
import unittest
from pathlib import Path
from typing import Any

from difftest import driver, run, scores

ROOT = Path(__file__).resolve().parents[2]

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
    def test_classifies(self) -> None:
        reqs = [{"op": "x", "input": i} for i in range(5)]
        model = [{"ok": 1}, {"unsupported": "r"}, {"ok": 2}, {"error": "e"}, {"ok": 3}]
        oracle = [{"ok": 1}, {"ok": 9}, {"ok": 3}, {"error": "e"}, {"error": "h"}]
        s = driver.compare(reqs, model, oracle)
        self.assertEqual((s.agree, s.skipped, len(s.disagreements), s.compared), (1, 1, 3, 4))
        self.assertEqual(s.disagreements, [
            driver.Disagreement({"op": "x", "input": 2}, {"ok": 2}, {"ok": 3}),
            driver.Disagreement({"op": "x", "input": 3}, {"error": "e"}, {"error": "e"}),
            driver.Disagreement({"op": "x", "input": 4}, {"ok": 3}, {"error": "h"}),
        ])

    def test_tallies_by_operation(self) -> None:
        reqs = [{"op": "a", "input": 1}, {"op": "a", "input": 2}, {"op": "b", "input": 3}]
        s = driver.compare(reqs, [{"ok": 1}, {"unsupported": "r"}, {"ok": 1}],
                           [{"ok": 1}, {"ok": 1}, {"ok": 2}])
        s.add(driver.compare(reqs[:1], [{"ok": 1}], [{"ok": 1}]))
        self.assertEqual(s.by_op, {"a": {"agree": 2, "disagree": 0, "skipped": 1},
                                   "b": {"agree": 0, "disagree": 1, "skipped": 0}})

    def test_count_mismatch_is_an_error(self) -> None:
        with self.assertRaises(ValueError):
            driver.compare([{}], [], [{}])

    def test_run_batches(self) -> None:
        reqs = [{"op": "add_scores", "input": {"a": i, "b": 0}} for i in range(7)]
        s = driver.run(echo_cmd(['{"ok":1}']), echo_cmd(['{"ok":1}', '{"ok":2}']), reqs,
                       scores.to_oracle, batch=3)
        # batches of 3, 3 and 1: the oracle's answer alternates within each batch
        self.assertEqual((s.agree, len(s.disagreements)), (5, 2))

    def test_run_fails_on_exit_status(self) -> None:
        with self.assertRaisesRegex(RuntimeError, "exited with 3: why$") as cm:
            driver.run_lines([PY, "-I", "-c", "import sys; print('why', file=sys.stderr); sys.exit(3)"], ["x"])
        self.assertTrue(str(cm.exception).startswith(f"{PY} exited"))

    def test_run_lines_feeds_one_line_each_and_keeps_what_is_not_json(self) -> None:
        echo = [PY, "-I", "-c", "import sys\nfor line in sys.stdin: print(line.strip())"]
        self.assertEqual(driver.run_lines(echo, ['{"ok": 1}', "oops", "[2]"]),
                         [{"ok": 1}, {"unparsable": "oops"}, [2]])

    def test_the_model_gets_the_request_as_json(self) -> None:
        wrap = [PY, "-I", "-c", "import json, sys\nfor line in sys.stdin: print(json.dumps({'ok': json.loads(line)}))"]
        reqs = [{"op": "add_scores", "input": {"a": i, "b": 0}} for i in range(3)]
        s = driver.run(wrap, wrap, reqs, json.dumps)
        self.assertEqual((s.agree, s.disagreements), (3, []))


class CampaignTest(unittest.TestCase):
    def test_record(self) -> None:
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
    def test_encode_str(self) -> None:
        self.assertEqual(scores.encode_str(None), "null")
        self.assertEqual(scores.encode_str(""), "x")
        self.assertEqual(scores.encode_str(" -1"), "x202d31")

    def test_to_oracle(self) -> None:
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

    def test_requests_are_deterministic_and_cover_every_operation(self) -> None:
        a = list(scores.requests(seed=7, count=50))
        b = list(scores.requests(seed=7, count=50))
        self.assertEqual(a, b)
        self.assertEqual({r["op"] for r in a},
                         {"add_scores", "readable_score", "char2score", "parse_score"})
        for r in a:
            scores.to_oracle(r)  # every request has an oracle line

    def test_hand_written_requests(self) -> None:
        """Every fixed string with the scores of the colours set and left out, and with
        defaults on both sides of the bounds."""
        reqs = list(scores.requests(seed=0, count=0))
        strings = [None, *scores.UPSTREAM_STRINGS, *scores.EDGE_STRINGS]
        colours = {"red": 10, "yellow": 20, "green": -30}
        self.assertEqual([r["input"] for r in reqs if r["op"] == "char2score"],
                         [i for s in strings for i in ({"score": s}, {"score": s, "health": colours})])
        self.assertEqual([r["input"] for r in reqs if r["op"] == "parse_score"],
                         [{"score": s, "default": d, "health": colours} for s in strings
                          for d in (0, 5, scores.INF + 1, -scores.INF - 1, scores.INT_MIN)])

    def test_random_requests_reach_the_kinds_of_input(self) -> None:
        """Together the assertions fail when a kind of input is lost: mutation testing leaves
        the generators out."""
        fixed = len(list(scores.requests(seed=0, count=0)))
        reqs = list(scores.requests(seed=0, count=2000))[fixed:]

        def values(op: str, key: str) -> list[Any]:
            return [r["input"][key] for r in reqs if r["op"] == op]

        def far(n: int) -> bool:
            return all(abs(n - b) > 3 for b in scores.BOUNDARY_INTS)

        for op, key in (("add_scores", "a"), ("add_scores", "b"), ("readable_score", "score"),
                        ("parse_score", "default")):
            with self.subTest(op=op, key=key):
                numbers = values(op, key)
                self.assertTrue(set(scores.BOUNDARY_INTS) <= set(numbers))
                self.assertTrue(any(n < scores.INT_MIN for n in numbers))
                self.assertTrue(any(n > scores.INT_MAX for n in numbers))
                self.assertGreater(sum(far(n) and abs(n) <= 2 * scores.INF for n in numbers), 100)
                self.assertGreater(sum(far(n) and abs(n) > 2 * scores.INF for n in numbers), 100)

        strings = values("parse_score", "score")
        self.assertIn("", strings)
        self.assertTrue(set(scores.WORDS) <= set(strings))
        for word in ("infinity", "red"):  # in mixed case
            self.assertTrue(any(s.lower() == word and s not in (word, word.upper()) for s in strings), word)
        patterns = [
            r"[ \t\n\v\f\r+\-0-9aI]*[-+][-+ ][ \t\n\v\f\r+\-0-9aI]*",  # strtoll's characters in any order
            r"[\x01-\x7f]*[\x01-\x08][\x01-\x7f]*",  # any ASCII, control characters included
            r"\d{20,}", r"-\d{20,}", r"\+\d{20,}", r"[ \t\n\v\f\r]{3}\d{9,}", r"-\d{4,7}",
            *(r"\d{9,}" + re.escape(suffix) for suffix in ("x", " ", ".5", "e3", "INFINITY"))]
        for pattern in patterns:
            with self.subTest(pattern=pattern):
                self.assertTrue(any(re.fullmatch(pattern, s) for s in strings))

        for op in ("char2score", "parse_score"):
            for colour in ("red", "yellow", "green"):
                with self.subTest(op=op, colour=colour):
                    health = [h[colour] for h in values(op, "health")]
                    self.assertIn(0, health)
                    self.assertTrue({scores.INT_MIN, scores.INT_MAX} <= set(health))
                    self.assertGreater(sum(map(far, health)), 100)
