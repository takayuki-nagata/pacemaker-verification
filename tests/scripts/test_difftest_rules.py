# SPDX-License-Identifier: GPL-2.0-or-later
"""The requests of conditions on the date and time (difftest/rules.py), and what pcmk-model answers to some."""

from __future__ import annotations

import datetime
import json
import re
import shutil
import subprocess
import unittest
from collections import Counter
from pathlib import Path
from typing import Any

from difftest import rules
from difftest.dates import DAY, time

ROOT = Path(__file__).resolve().parents[2]
NOW = time(2024, 61, 30, -3600)
NOW_LINE = "2024 61 30 -3600"


def instant(t: dict[str, int]) -> int:
    return (datetime.date(t["year"], 1, 1).toordinal() + t["day"]) * DAY + t["seconds"] - t["offset"]


FIRST, LAST = instant(time(1, 1, 0, 0)), instant(time(9999, 365, DAY - 1, 0))  # the times that can be written


class Lines(unittest.TestCase):
    def test_each_operation(self) -> None:
        empty = rules.expression()
        full = rules.expression("gt", "1", "2", {"years": "3", "seconds": "4"}, {"years": "5", "moon": ""})
        for request, line in (
            (rules.date_request(empty, NOW), f"date 0 {NOW_LINE} - null null null - -"),
            (rules.date_request(full, NOW, -5, time(1, 2, 3, 4)),
             f"date -5 {NOW_LINE} + 1 2 3 4 x6774 x31 x32 + x33{' null' * 5} x34 + x35{' null' * 9} x"),
            ({"op": "rule_range", "input": {"text": "1-"}}, "range x312d"),
            ({"op": "rule_recheck", "input": {"now": NOW, "next": None, "recheck_by": 7}}, f"recheck {NOW_LINE} - 7"),
            ({"op": "rule_recheck", "input": {"now": NOW, "next": time(1, 2, 3, 4), "recheck_by": 0}},
             f"recheck {NOW_LINE} + 1 2 3 4 0"),
        ):
            with self.subTest(line=line):
                self.assertEqual(rules.to_oracle(request), line)

    def test_another_operation_is_an_error(self) -> None:
        with self.assertRaisesRegex(ValueError, "^not an operation on rules: date_add$"):
            rules.to_oracle({"op": "date_add", "input": {}})


class Times(unittest.TestCase):
    def test_shifted(self) -> None:
        t = time(2024, 62, 0, 0)
        self.assertEqual(rules.shifted(t, 0, -18000), time(2024, 61, 68400, -18000))
        self.assertEqual(rules.shifted(t, -1, 0), time(2024, 61, DAY - 1, 0))
        self.assertEqual(rules.shifted(time(2024, 366, DAY - 1, 0), 1, 0), time(2025, 1, 0, 0))
        self.assertEqual(rules.shifted(time(2024, 61, 68400, -18000), 3661, 32400), time(2024, 62, 32400 + 3661, 32400))
        self.assertEqual(rules.shifted(time(1, 1, 0, 0), -1, 0), time(1, 1, 0, 0))  # no time before year 1
        self.assertEqual(rules.shifted(time(9999, 365, DAY - 1, 0), 1, 0), time(9999, 365, DAY - 1, 0))

    def test_write(self) -> None:
        t = time(2024, 61, 68400 + 62, -12600)
        self.assertEqual(rules.write(t, "utc"), "2024-03-01 22:31:02Z")
        self.assertEqual(rules.write(t, "spaced"), "2024-03-01 19:01:02 -03:30:00")
        self.assertEqual(rules.write(time(2024, 1, 86399, 1 - DAY), "spaced"), "2024-01-01 23:59:59 -23:59:59")
        self.assertEqual(rules.write(time(2024, 1, 82800, 82800), "spaced"), "2024-01-01 23:00:00 +23:00:00")
        self.assertEqual(rules.write(time(33, 1, 5, 3661), "spaced"), "0033-01-01 00:00:05 +01:01:01")
        self.assertEqual(rules.write(time(33, 1, 5, 0), "spaced"), "0033-01-01 00:00:05 +00:00:00")
        self.assertEqual(rules.write(t, "local"), "2024-03-01 19:01:02")
        self.assertEqual(rules.write(t, "date"), "2024-03-01")


class Requests(unittest.TestCase):
    """Long lists are compared with assertTrue: the difference that assertEqual prints takes long to make."""

    def setUp(self) -> None:  # not setUpClass, whose calls mutation testing credits to one test only
        self.fixed = list(rules.requests(seed=0, count=0))

    def inputs(self, op: str) -> list[Any]:
        return [r["input"] for r in self.fixed if r["op"] == op]

    def test_fixed_requests(self) -> None:
        self.assertEqual([r["text"] for r in self.inputs("rule_range")], rules.RANGE_TEXTS)
        examples = sum(len(times) for _, times in rules.EXAMPLES) * 5 * 3
        edges = len(rules.EDGES) * 4 * 7 * 5 * 3
        forms = (len(rules.OPERATIONS) * (7 * 7 * 4 + 2) + 5 * 7 + 7 * (len(rules.AMOUNT_TEXTS) + 3) + 4 * 5
                 + 3 * (7 + 3 * 3))
        ranges = len(rules.DATE_SPEC) * len(rules.RANGE_TEXTS)
        calendar = (4 * 9 + 7 * 7) * 4 * 6 * 2
        self.assertEqual(Counter(r["op"] for r in self.fixed), Counter({
            "rule_date": examples + edges + forms + ranges + calendar, "rule_range": len(rules.RANGE_TEXTS),
            "rule_recheck": (len(rules.EDGES) + 1) * 10 * 6}))

    def test_the_lists_of_inputs(self) -> None:
        """Their sizes, and what their comments say of them."""
        self.assertEqual((len(rules.EXAMPLES), sum(len(times) for _, times in rules.EXAMPLES), len(rules.EDGES),
                          len(rules.OPERATIONS), len(rules.RANGE_TEXTS), len(rules.AMOUNT_TEXTS)),
                         (13, 22, 10, 11, 63, 13))
        self.assertIn(instant(rules.EDGES[0]) - instant(time(1970, 1, 0, 0)), rules.RECHECKS)
        allowed = {"months": (1, 12), "monthdays": (1, 31), "hours": (0, 23), "minutes": (0, 59), "seconds": (0, 59),
                   "yeardays": (1, 366), "weeks": (1, 53), "weekdays": (1, 7), "moon": (0, 7)}
        for name, (least, most) in allowed.items():
            self.assertLessEqual({max(0, least - 1), least, most, most + 1}, set(rules.CALENDAR_NUMBERS[name]), name)

    def test_every_example_and_edge_is_tried_a_second_before_at_and_after(self) -> None:
        """On five clocks, each of which is the node's own."""
        reqs = [r["input"] for r in rules.edge_requests()]
        self.assertTrue(all(r["clock"] == r["now"]["offset"] and r["next"] is None for r in reqs))
        tried: dict[str, set[tuple[int, int]]] = {}
        for r in reqs:
            tried.setdefault(json.dumps(r["expression"]), set()).add((instant(r["now"]), r["clock"]))

        def near(*times: dict[str, int]) -> set[tuple[int, int]]:
            # a clock shows no time before year 1 or after year 9999
            return {(min(max(instant(t) + s + o, FIRST), LAST) - o, o)
                    for t in times for s in (-1, 0, 1) for o in rules.CLOCKS}

        for expr, times in rules.EXAMPLES:
            self.assertTrue(tried.pop(json.dumps(expr)) == near(*times), expr)
        by_expression: dict[str, list[dict[str, int]]] = {}
        for t in rules.EDGES:
            for form in ("utc", "spaced", "local", "date"):
                text = rules.write(t, form)
                for op, start, end, duration in rules.AROUND_EDGES:
                    expr = rules.expression(op, text if start else None, text if end else None, duration)
                    by_expression.setdefault(json.dumps(expr), []).append(t)
        self.assertTrue(tried == {e: near(*times) for e, times in by_expression.items()})

    def test_what_is_missing_or_refused_is_tried_for_each_operation(self) -> None:
        reqs = [r["input"] for r in rules.form_requests()]
        wanted = []
        for op in rules.OPERATIONS:
            wanted += [rules.expression(op, start, end, duration, rules.THIS_YEAR) for start in rules.FORM_DATES
                       for end in rules.FORM_DATES for duration in rules.FORM_DURATIONS]
            wanted += [rules.expression(op, "2024-02-01"), rules.expression(op, date_spec={})]
        self.assertTrue(reqs[:len(wanted)] == [
            {"expression": e, "now": rules.NOON, "clock": 0, "next": None} for e in wanted])
        self.assertTrue([(r["next"], r["expression"], r["now"], r["clock"]) for r in reqs if r["next"]]
                        == [(held, expr, rules.NOON, 0) for held in rules.HELD for expr in rules.MEETING_HELD])

    def test_every_amount_and_range_is_tried_for_every_attribute(self) -> None:
        reqs = [r["input"] for r in rules.form_requests()]
        for unit in rules.DURATION:
            got = [r["expression"]["duration"][unit] for r in reqs if r["expression"]["start"] == "2024-02-29 12:00:00"
                   and [k for k, v in r["expression"]["duration"].items() if v is not None] == [unit]]
            most = rules.MOST.get(unit, 0)
            self.assertEqual(got, [*rules.AMOUNT_TEXTS, str(most), str(most + 1), str(-most)])
        last = reqs[-len(rules.DATE_SPEC) * len(rules.RANGE_TEXTS):]
        self.assertTrue(last == [
            {"expression": rules.expression("date_spec", date_spec={name: text}), "now": rules.NOON, "clock": 0,
             "next": None} for name in rules.DATE_SPEC for text in rules.RANGE_TEXTS])

    def test_durations_that_would_go_below_year_1_are_tried(self) -> None:
        self.assertTrue([r["input"] for r in rules.form_requests() if r["input"]["now"]["year"] < 2024] == [
            {"expression": rules.expression(None, start, None, duration), "now": now, "clock": 0, "next": None}
            for start, duration in rules.BELOW_YEAR_1 for now in rules.FIRST_YEARS])

    def test_a_current_time_at_the_end_of_the_day_is_tried(self) -> None:
        reqs = [r["input"] for r in rules.form_requests() if r["input"]["now"]["seconds"] == DAY]
        self.assertTrue(all(r["clock"] == r["now"]["offset"] for r in reqs))
        for now in rules.END_OF_DAY:
            exprs = [r["expression"] for r in reqs if r["now"] == now]
            self.assertTrue(exprs[:7] == [rules.expression("date_spec", date_spec=s) for s in rules.END_OF_DAY_SPECS])
            self.assertEqual([(e["operation"], e["start"], e["end"]) for e in exprs[7:]], [
                (op, t if start else None, t if end else None)
                for t in (f"2024-03-01 00:00:00 {z}" for z in ("+00:00:00", "+01:00:00", "-01:00:00"))
                for op, start, end in (("gt", True, False), ("lt", False, True), ("in_range", True, True))])

    def test_the_calendar_requests_try_every_number_at_every_time(self) -> None:
        self.assertEqual(list(rules.CALENDAR_NUMBERS), rules.DATE_SPEC)
        self.assertTrue([r["input"] for r in rules.calendar_requests()] == [
            {"expression": rules.expression("date_spec", date_spec={name: str(n)}), "now": t, "clock": 0, "next": None}
            for name, numbers in rules.CALENDAR_NUMBERS.items() for n in numbers for t in rules.CALENDAR_TIMES])

    def test_rechecks_are_asked_around_now(self) -> None:
        reqs = self.inputs("rule_recheck")
        self.assertEqual({tuple(r["now"].values()) for r in reqs},
                         {tuple(t.values()) for t in (*rules.EDGES, rules.END_OF_DAY[0])})
        self.assertEqual({r["recheck_by"] for r in reqs}, set(rules.RECHECKS))
        middle = [r for r in reqs if r["now"] == rules.EDGES[0]]
        self.assertEqual({(instant(r["next"]) - instant(r["now"]), r["next"]["offset"]) for r in middle if r["next"]},
                         {(s, o) for s in (-1, 0, 1, DAY) for o in (0, -18000)})
        self.assertEqual(sum(r["next"] is None for r in middle), 6)
        self.assertIn(rules.EDGES[0] | {"seconds": DAY}, [r["next"] for r in middle])

    def test_each_request_is_one_of_its_operation(self) -> None:
        """The members of every request, fixed and random, and the line that the harness gets."""
        t = r"( -?\d+){4}"
        attr, held = r" (x\w*|null)", rf" (-|\+{t})"
        lines = {"rule_date": re.compile(rf"date -?\d+{t}{held}{attr * 3} (-|\+{attr * 7}) (-|\+{attr * 11})"),
                 "rule_range": re.compile(r"range x\w*"), "rule_recheck": re.compile(rf"recheck{t}{held} -?\d+")}
        members = {"rule_date": {"expression", "now", "clock", "next"}, "rule_range": {"text"},
                   "rule_recheck": {"now", "next", "recheck_by"}}
        for r in rules.requests(seed=0, count=500):
            if set(r["input"]) != members[r["op"]] or not lines[r["op"]].fullmatch(rules.to_oracle(r)):
                self.fail(f"malformed: {r}")

    def test_the_seed_decides_the_random_requests(self) -> None:
        def tail(seed: int) -> list[dict[str, Any]]:
            return list(rules.requests(seed=seed, count=5))[len(self.fixed):]

        self.assertEqual(tail(1), tail(1))
        self.assertNotEqual(tail(1), tail(2))

    def test_random_requests_reach_the_kinds_of_input(self) -> None:
        """Together the assertions fail when a kind of input is lost: mutation testing leaves the
        generators out."""
        reqs = list(rules.requests(seed=0, count=3000))[len(self.fixed):]
        self.assertEqual(Counter(r["op"] for r in reqs),
                         Counter({"rule_date": 3000, "rule_range": 3000, "rule_recheck": 3000}))
        dates = [r["input"] for r in reqs if r["op"] == "rule_date"]
        operations = Counter(r["expression"]["operation"] for r in dates)
        for op in rules.OPERATIONS:
            self.assertGreater(operations[op], 5, op)
        self.assertTrue(600 < sum(r["next"] is not None for r in dates) < 1500)
        self.assertTrue(300 < sum(r["clock"] != r["now"]["offset"] for r in dates) < 1000)
        self.assertGreater(sum((r["now"]["seconds"] - r["now"]["offset"]) % DAY == 0 for r in dates), 200)  # 0:00 UTC
        durations = [r["expression"]["duration"] for r in dates if r["expression"]["duration"]]
        for unit in rules.DURATION:
            self.assertGreater(sum(d[unit] is not None for d in durations), 100, unit)
        self.assertGreater(sum(sum(v is not None for v in d.values()) == 3 for d in durations), 50)
        specs = [r["expression"]["date_spec"] for r in dates if r["expression"]["date_spec"]]
        for name in rules.DATE_SPEC:
            self.assertGreater(sum(s[name] is not None for s in specs), 50, name)
        starts = [r["expression"]["start"] for r in dates if r["expression"]["start"]]
        for pattern in (r"\d{4}-\d\d-\d\d", r".* \d\d:\d\d:\d\dZ", r".*:\d\d -\d\d:\d\d:\d\d",
                        r".*:\d\d \+\d\d:\d\d:\d\d", r".* \d\d:\d\d:\d\d"):
            self.assertGreater(sum(bool(re.fullmatch(pattern, s)) for s in starts), 50, pattern)
        ranges = [r["input"]["text"] for r in reqs if r["op"] == "rule_range"]
        for pattern in (r"\d+", r"\d+-", r"-\d+", r"\d+-\d+", r".*[x+\t ].*", r".*--.*"):
            self.assertGreater(sum(bool(re.fullmatch(pattern, s)) for s in ranges), 10, pattern)


@unittest.skipUnless(shutil.which("lake"), "lake is not on PATH")
class ModelAnswers(unittest.TestCase):
    """What pcmk-model answers, where no oracle is at hand."""

    @classmethod
    def setUpClass(cls) -> None:
        subprocess.run(["lake", "build", "pcmk-model"], cwd=ROOT, check=True, capture_output=True)

    def ask(self, requests: list[dict[str, Any]]) -> list[dict[str, Any]]:
        done = subprocess.run([str(ROOT / ".lake/build/bin/pcmk-model")], cwd=ROOT, check=True, capture_output=True,
                              text=True, input="".join(json.dumps(r) + "\n" for r in requests))
        return [json.loads(line) for line in done.stdout.splitlines()]

    def test_a_window_in_utc_is_as_documented(self) -> None:
        window = rules.expression(None, "2024-03-01 09:00:00Z", "2024-03-01 17:00:00Z")
        nine, five = time(2024, 61, 9 * 3600, 0), time(2024, 61, 17 * 3600, 0)
        late = time(2024, 61, 17 * 3600 + 1, 0)
        answers = self.ask([rules.date_request(window, rules.shifted(t, s, 0))
                            for t, s in ((nine, -1), (nine, 0), (five, 0), (five, 1))])
        self.assertEqual(answers, [{"ok": {"outcome": o, "next": n}} for o, n in (
            ("before", nine), ("within", late), ("within", late), ("after", None))])

    def test_what_is_outside_the_model(self) -> None:
        def duration(**amounts: str) -> dict[str, Any]:
            return rules.date_request(rules.expression(None, "2024-03-01", None, amounts), NOW)

        refused = [
            duration(hours="596524"), duration(weeks="-306783379"), duration(minutes="35791395"),
            duration(months="1000001"), rules.date_request(rules.expression("gt", "12:00"), NOW),
            rules.date_request(rules.expression("lt", None, "T12:00"), NOW),
            rules.date_request(rules.expression("gt", "2147483647-01-01"), NOW),
            rules.date_request(rules.expression("gt", "é"), NOW), rules.date_request(rules.expression(), NOW, DAY),
            rules.date_request(rules.expression(), NOW | {"year": 0}),
            {"op": "rule_range", "input": {"text": "é"}}, {"op": "rule_other", "input": {}}]
        for request, answer in zip(refused, self.ask(refused), strict=True):
            with self.subTest(request=request):
                self.assertEqual(list(answer), ["unsupported"])
        taken = [duration(hours="596523"), duration(weeks="-306783378"), duration(hours="9999999999"),
                 rules.date_request(rules.expression("gt", "2024", "12:00"), NOW),  # not looked at
                 rules.date_request(rules.expression("in_range", "2024", "2025", {"hours": "596524"}), NOW)]
        for request, answer in zip(taken, self.ask(taken), strict=True):
            with self.subTest(request=request):
                self.assertEqual(list(answer), ["ok"])

    def test_bad_requests_are_errors(self) -> None:
        bad: list[dict[str, Any]] = [
            {"op": "rule_range", "input": {"text": None}}, {"op": "rule_recheck", "input": {"now": NOW}},
            {"op": "rule_date", "input": {"expression": {}, "now": NOW, "clock": 0, "next": None}}]
        for answer in self.ask(bad):
            self.assertEqual(list(answer), ["error"])


if __name__ == "__main__":
    unittest.main()
