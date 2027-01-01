# SPDX-License-Identifier: GPL-2.0-or-later
"""The requests of dates and times (difftest/dates.py), and what pcmk-model answers to some of them."""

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

from difftest import dates
from difftest.scores import INT_MAX, INT_MIN

ROOT = Path(__file__).resolve().parents[2]
T = dates.time(2024, 61, 30, -3600)
T_LINE = "2024 61 30 -3600"


class Lines(unittest.TestCase):
    def test_each_operation(self) -> None:
        d = dates.duration(1, 2, 3, 4)
        for op, inp, line in (
            ("date_parse", {"text": "2024", "clock": -5}, "parse -5 x32303234"),
            ("date_duration", {"text": "P1D"}, "duration x503144"),
            ("date_add", {"time": T, "unit": "weeks", "amount": -7}, f"add weeks -7 {T_LINE}"),
            ("date_add_duration", {"time": T, "duration": d}, f"plus {T_LINE} 1 2 3 4"),
            ("date_subtract_duration", {"time": T, "duration": d}, f"minus {T_LINE} 1 2 3 4"),
            ("date_compare", {"a": T, "b": dates.time(1, 2, 3, 4)}, f"compare {T_LINE} 1 2 3 4"),
            ("date_seconds", {"time": T}, f"seconds {T_LINE}"),
            ("date_calendar", {"time": T}, f"calendar {T_LINE}"),
        ):
            with self.subTest(op=op):
                self.assertEqual(dates.to_oracle({"op": op, "input": inp}), line)

    def test_another_operation_is_an_error(self) -> None:
        with self.assertRaisesRegex(ValueError, "^not an operation on dates: add_scores$"):
            dates.to_oracle({"op": "add_scores", "input": {}})


class Requests(unittest.TestCase):
    def setUp(self) -> None:  # not setUpClass, whose calls mutation testing credits to one test only
        self.fixed = list(dates.requests(seed=0, count=0))

    def inputs(self, op: str) -> list[Any]:
        return [r["input"] for r in self.fixed if r["op"] == op]

    def test_fixed_requests(self) -> None:
        """Every text with every distance from UTC, and every boundary of each operation."""
        self.assertTrue(self.inputs("date_parse") == [
            {"text": t, "clock": c} for t in dates.UPSTREAM_TEXTS + dates.EDGE_TEXTS for c in dates.OFFSETS])
        self.assertTrue(self.inputs("date_duration") == [{"text": t} for t in dates.DURATION_TEXTS])
        boundary = [r["time"] for r in self.inputs("date_seconds")]
        self.assertTrue(boundary == [r["time"] for r in self.inputs("date_calendar")])
        self.assertEqual({(t["year"], t["day"], t["seconds"]) for t in boundary},
                         {(y, d, s) for y in dates.YEARS for d in dates.DAYS for s in dates.SECONDS})
        self.assertEqual({t["offset"] for t in boundary}, set(dates.OFFSETS))
        self.assertEqual(Counter(r["op"] for r in self.fixed), Counter({
            "date_parse": len(dates.UPSTREAM_TEXTS + dates.EDGE_TEXTS) * len(dates.OFFSETS),
            "date_duration": len(dates.DURATION_TEXTS), "date_seconds": 1470, "date_calendar": 1470,
            "date_add": 54 * 7 * 29 - 52 * 10, "date_add_duration": 54 * 36 - 52 * 4 + 6,
            "date_subtract_duration": 54 * 36 - 52 * 4 + 6, "date_compare": 54 * 54}))

    def test_each_request_is_one_of_its_operation(self) -> None:
        """The members of every request, fixed and random, and the line that the harness gets."""
        time = {"year", "day", "seconds", "offset"}
        shapes = {"date_parse": {"text": None, "clock": None}, "date_duration": {"text": None},
                  "date_add": {"time": time, "unit": None, "amount": None}, "date_compare": {"a": time, "b": time},
                  "date_seconds": {"time": time}, "date_calendar": {"time": time}}
        for op in ("date_add_duration", "date_subtract_duration"):
            shapes[op] = {"time": time, "duration": {"years", "months", "days", "seconds"}}
        number = r"-?\d+"
        lines = {"date_parse": rf"parse {number} x\w*", "date_duration": r"duration x\w*",
                 "date_add": rf"add ({'|'.join(dates.UNITS)}) {number}( {number}){{4}}",
                 "date_add_duration": rf"plus( {number}){{8}}", "date_subtract_duration": rf"minus( {number}){{8}}",
                 "date_compare": rf"compare( {number}){{8}}", "date_seconds": rf"seconds( {number}){{4}}",
                 "date_calendar": rf"calendar( {number}){{4}}"}
        for r in dates.requests(seed=0, count=500):
            shape = {k: set(v) if isinstance(v, dict) else None for k, v in r["input"].items()}
            if shape != shapes[r["op"]] or not re.fullmatch(lines[r["op"]], dates.to_oracle(r)):
                self.fail(f"malformed: {r}")

    def test_the_seed_decides_the_random_requests(self) -> None:
        def tail(seed: int) -> list[dict[str, Any]]:
            return list(dates.requests(seed=seed, count=5))[len(self.fixed):]

        self.assertEqual(tail(1), tail(1))
        self.assertNotEqual(tail(1), tail(2))

    def test_the_times_that_are_added_to_are_compared_with_each_other(self) -> None:
        def key(t: dict[str, int]) -> tuple[int, ...]:
            return tuple(t.values())

        times = {(y, d, s, o) for y, d in ((1, 1), (2023, 365), (2024, 60), (2024, 61), (2024, 366), (9999, 365))
                 for s in (0, dates.DAY - 1, dates.DAY) for o in (0, 3600, -3600)}
        for op in ("date_add", "date_add_duration", "date_subtract_duration"):
            self.assertEqual({key(r["time"]) for r in self.inputs(op)}, times)
        self.assertTrue({(key(r["a"]), key(r["b"])) for r in self.inputs("date_compare")}
                        == {(a, b) for a in times for b in times})

    def test_huge_amounts_are_added_to_two_times_only(self) -> None:
        """Each takes the C code a good part of a second."""
        def times(huge: bool, op: str) -> set[tuple[int, ...]]:
            return {tuple(r["time"].values()) for r in self.inputs(op) if huge == (
                abs(r["amount"] * dates.UNITS[r["unit"]]) > 10**8 and r["unit"] in ("days", "weeks")
                if op == "date_add" else abs(r["duration"]["days"]) > 10**8)}

        for op in ("date_add", "date_add_duration", "date_subtract_duration"):
            self.assertEqual(times(True, op), {(1, 1, 0, 0), (9999, 365, dates.DAY, -3600)})
            self.assertEqual(len(times(False, op)), 54)
        combined = {(d["years"], d["months"], d["days"], d["seconds"]) for d in (
            r["duration"] for r in self.inputs("date_add_duration")) if sum(v != 0 for v in d.values()) > 1}
        values = (1, -1, 13, INT_MAX, INT_MIN)
        self.assertEqual(combined, {(1, n, 0, 0) for n in values} | {(0, 1, n, n) for n in values}
                         | {(INT_MAX, 0, n, 0) for n in (1, 366, -1)})

    def test_additions_reach_every_unit_amount_and_end_of_the_range(self) -> None:
        adds = self.inputs("date_add")
        self.assertEqual({(r["unit"], r["amount"]) for r in adds},
                         {(u, n) for u in dates.UNITS for n in dates.AMOUNTS})
        self.assertEqual({(r["time"]["year"], r["time"]["day"]) for r in adds},
                         {(1, 1), (2023, 365), (2024, 60), (2024, 61), (2024, 366), (9999, 365)})
        for op in ("date_add_duration", "date_subtract_duration"):
            durations = [r["duration"] for r in self.inputs(op)]
            for member in ("years", "months", "days", "seconds"):
                with self.subTest(op=op, member=member):
                    self.assertTrue({0, 1, -1, 13, INT_MAX, INT_MIN} <= {d[member] for d in durations})
        self.assertTrue(dates.many_years(-INT_MAX) and not dates.many_years(10**8))

    def test_random_requests_reach_the_kinds_of_input(self) -> None:
        """Together the assertions fail when a kind of input is lost: mutation testing leaves the
        generators out."""
        reqs = list(dates.requests(seed=0, count=3000))[len(self.fixed):]
        self.assertEqual(set(Counter(r["op"] for r in reqs).values()), {3000})
        by_op = {op: [r["input"] for r in reqs if r["op"] == op] for op in {r["op"] for r in reqs}}

        def utc(t: dict[str, int]) -> tuple[int, int, int]:
            days, seconds = divmod(t["seconds"] - t["offset"], dates.DAY)
            return t["year"], t["day"] + days, seconds

        times = [r["time"] for r in by_op["date_seconds"]]
        self.assertGreater(sum(utc(t)[2] == 0 for t in times), 300)  # midnight UTC
        self.assertGreater(sum(t["offset"] not in dates.OFFSETS for t in times), 300)
        self.assertGreater(sum(t["day"] == 366 for t in times), 10)
        pairs = [(r["a"], r["b"]) for r in by_op["date_compare"]]
        self.assertGreater(sum(utc(a) == utc(b) and a != b for a, b in pairs), 300)  # one instant, two zones
        self.assertGreater(sum(a["year"] != b["year"] for a, b in pairs), 300)
        for unit in dates.UNITS:
            amounts = [r["amount"] for r in by_op["date_add"] if r["unit"] == unit]
            self.assertTrue(any(n < 0 for n in amounts) and any(n > 0 for n in amounts), unit)
        durations = [r["duration"] for r in by_op["date_add_duration"]]
        self.assertGreater(sum(all(d.values()) for d in durations), 100)
        texts = [r["text"] for r in by_op["date_parse"]]
        for pattern in (r"\d{4}-\d\d-\d\d", r"\d{8}", r"\d{4}-\d{3}", r"\d{4}-W\d\d-\d", r".*T\d\d:\d\d:\d\d",
                        r".* \d{6}", r".*T\d\d", r".*Z", r".* Z", r".*\d\d\+\d\d:\d\d", r".* -\d\d:\d\d", r".* \+\d\d",
                        r".*[/x].*", r".*T24:00:00.*", r"(?s).*\t.*"):
            with self.subTest(pattern=pattern):
                self.assertTrue(any(re.fullmatch(pattern, t) for t in texts))
        texts = [r["text"] for r in by_op["date_duration"]]
        for pattern in (*(rf"P.*\d{u}.*" for u in "YMWD"), *(rf"P.*T.*\d{u}.*" for u in "HMS"),
                        r"P.*-\d.*", r"P.*\+\d.*", r"P.*\d{10}.*", r"P.*[/x.].*"):
            with self.subTest(pattern=pattern):
                self.assertTrue(any(re.fullmatch(pattern, t) for t in texts))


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

    def test_the_calendar_of_400_years_is_that_of_python(self) -> None:
        """Every day of a whole cycle of the Gregorian calendar: month, day, ISO week, seconds."""
        first = datetime.date(1970, 1, 1)
        days = [first + datetime.timedelta(n) for n in range(146097)]
        times = [dates.time(d.year, d.timetuple().tm_yday, 0, 0) for d in days]
        answers = self.ask([{"op": "date_calendar", "input": {"time": t}} for t in times])
        wanted = []
        for d in days:
            iso = d.isocalendar()
            wanted.append({"ok": {"month": d.month, "day": d.day, "week_year": iso.year, "week": iso.week,
                                  "weekday": iso.weekday}})
        self.assertTrue(answers == wanted)
        seconds = self.ask([{"op": "date_seconds", "input": {"time": t}} for t in times[::97]])
        self.assertTrue(seconds == [{"ok": n * 97 * dates.DAY} for n in range(len(seconds))])

    def test_what_is_outside_the_model(self) -> None:
        def add(unit: str, amount: int) -> dict[str, Any]:
            return {"op": "date_add", "input": {"time": T, "unit": unit, "amount": amount}}

        def plus(op: str, **members: int) -> dict[str, Any]:
            return {"op": op, "input": {"time": T, "duration": dates.duration(0, 0, 0, 0) | members}}

        def text(s: str, clock: int = 0) -> dict[str, Any]:
            return {"op": "date_parse", "input": {"text": s, "clock": clock}}

        refused = [
            add("hours", 596524), add("weeks", -306783379), add("minutes", 35791395), add("months", 1000001),
            plus("date_add_duration", months=-1000001), plus("date_add_duration", years=INT_MAX, months=1),
            plus("date_add_duration", seconds=INT_MIN),
            *(plus("date_subtract_duration", **{m: INT_MIN}) for m in ("years", "days", "seconds")),
            text("T10:00"), text("10:00"), text("2147483647-01-01"), text("é"), text("2024", dates.DAY),
            *({"op": "date_seconds", "input": {"time": T | change}} for change in (
                {"year": 0}, {"year": 10000}, {"day": 0}, {"day": 367}, {"seconds": -1}, {"seconds": dates.DAY + 1},
                {"offset": dates.DAY})),
            {"op": "date_other", "input": {}},
        ]
        for request, answer in zip(refused, self.ask(refused), strict=True):
            with self.subTest(request=request):
                self.assertEqual(list(answer), ["unsupported"])
        taken = [add("hours", 596523), add("weeks", -306783378), add("months", 1000000),
                 plus("date_subtract_duration", years=INT_MIN + 1), text("2147483646-01-01"),
                 {"op": "date_seconds", "input": {"time": T | {"day": 366, "seconds": dates.DAY}}}]
        for request, answer in zip(taken, self.ask(taken), strict=True):
            with self.subTest(request=request):
                self.assertEqual(list(answer), ["ok"])

    def test_bad_requests_are_errors(self) -> None:
        bad: list[dict[str, Any]] = [
            {"op": "date_add", "input": {"time": T, "unit": "fortnights", "amount": 1}},
            {"op": "date_add", "input": {"time": T, "unit": 1, "amount": 1}},
            {"op": "date_parse", "input": {"text": None, "clock": 0}},
            {"op": "date_compare", "input": {"a": T}}]
        for answer in self.ask(bad):
            self.assertEqual(list(answer), ["error"])


if __name__ == "__main__":
    unittest.main()
