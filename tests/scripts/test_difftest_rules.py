# SPDX-License-Identifier: GPL-2.0-or-later
"""The requests of rules (difftest/rules.py), and what pcmk-model answers to some."""

from __future__ import annotations

import datetime
import itertools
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
    CONDITIONS = (rules.attribute_condition("a", "eq", "1", "s", "meta"),
                  {"date_expression": rules.expression("gt", "2024")},
                  {"rsc_expression": {"class": "ocf", "provider": None, "type": ""}},
                  {"op_expression": {"name": "m", "interval": "1s"}}, {"other": "x"},
                  rules.rule("and", rules.attribute_condition(None, None)))
    GIVEN = rules.rule_input(
        now=NOW, **{"class": "c", "provider": "p", "type": "t", "name": "n"}, interval=5, node={"a": "1", "b": ""},
        params={"v": "2"}, meta={"m": "3"}, id="w", submatches=[[0, 1], [-1, -1]])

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
            ({"op": "rule_submatches", "input": {"text": "%1", "id": None, "submatches": []}},
             "submatches x2531 null 0"),
            ({"op": "rule_submatches", "input": {"text": "", "id": "ab", "submatches": [[0, 2], [-1, -1]]}},
             "submatches x x6162 2 0 2 -1 -1"),
            ({"op": "rule_interval", "input": {"text": None}}, "interval null"),
            ({"op": "rule_interval", "input": {"text": "1s"}}, "interval x3173"),
            ({"op": "rule_version", "input": {"a": "1", "b": ""}}, "version x31 x"),
            (rules.evaluate_request([], rules.rule_input(now=NOW)),
             f"evaluate 0 - {NOW_LINE} null null null null 0 0 0 0 null 0 0"),
            (rules.evaluate_request([rules.rule("or", *self.CONDITIONS), rules.rule(None)], self.GIVEN, 7, NOW),
             f"evaluate 7 + {NOW_LINE} {NOW_LINE} x63 x70 x74 x6e 5 2 x61 x31 x62 x 1 x76 x32 1 x6d x33 x77 2 0 1 "
             "-1 -1 2 R x6f72 6 A x61 x6571 x73 x6d657461 x31 D x6774 x32303234 null - - S x6f6366 null x O x6d x3173 "
             "U x78 R x616e64 1 A null null null null null R null 0"),
            (rules.blocks_request([], rules.rule_input(now=NOW)),
             f"blocks 0 - {NOW_LINE} null null null null 0 0 0 0 null 0 null null 0 0 0"),
            (rules.blocks_request(
                [rules.block("a", "1", [rules.rule("or", self.CONDITIONS[4]), rules.rule(None)], ("p", "1"),
                             (None, None)),
                 rules.block(None, None, [], element="m")], self.GIVEN, first="a", overwrite=True, table={"q": "2"},
                wanted="m", clock=7, held=NOW),
             f"blocks 7 + {NOW_LINE} {NOW_LINE} x63 x70 x74 x6e 5 2 x61 x31 x62 x 1 x76 x32 1 x6d x33 x77 2 0 1 -1 -1 "
             "x6d x61 1 1 x71 x32 2 x696e7374616e63655f61747472696275746573 x61 x31 2 R x6f72 1 U x78 R null 0 2 "
             "x70 x31 null null x6d null null 0 0"),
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

    ATTRIBUTES = 5 * 3 * 44 * 44 + 15 * 4 * 18 * 6 + 19 * 3
    RESOURCES = 4 * 4 * 3 * 4 + 5 * 3 * 71 * 4
    COMBINED = 8 * 259 + 2 * 2 * 43 * 6 + 259
    BLOCKS = (11, 15 * 15 * 4 * 2, 2 * 2 * 12 ** 3, (1 + 9 + 81 + 729) * 2 * 2, 4 * 3 * 3 * 3 * 2, 2 * 5 ** 3)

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
            "rule_recheck": (len(rules.EDGES) + 1) * 10 * 6,
            "rule_evaluate": self.ATTRIBUTES + self.RESOURCES + self.COMBINED, "rule_blocks": sum(self.BLOCKS),
            "rule_submatches": len(rules.SUBMATCH_TEXTS) * 4, "rule_interval": len(rules.INTERVALS),
            "rule_version": len(rules.VERSIONS) ** 2}))

    def test_the_lists_of_inputs(self) -> None:
        """Their sizes, and what their comments say of them."""
        self.assertEqual((len(rules.EXAMPLES), sum(len(times) for _, times in rules.EXAMPLES), len(rules.EDGES),
                          len(rules.OPERATIONS), len(rules.RANGE_TEXTS), len(rules.AMOUNT_TEXTS)),
                         (13, 22, 10, 11, 63, 13))
        self.assertEqual((len(rules.COMPARISONS), len(rules.TYPES), len(rules.VALUES), len(rules.COMBINE),
                          len(rules.VERSIONS), len(rules.INTERVALS), len(rules.SUBMATCH_TEXTS), len(rules.AGENTS),
                          *map(len, rules.OTHER_SPELLINGS.values())), (8, 5, 44, 8, 36, 71, 18, 4, 7, 5, 8))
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

    def evaluations(self, first: int, number: int) -> list[Any]:
        """Some of the fixed rule_evaluate requests, all of them on the same clock."""
        found = self.inputs("rule_evaluate")
        self.assertTrue(all(r["clock"] == 0 and r["input"]["now"] == rules.NOON for r in found))
        return found[first:first + number]

    def test_every_pair_of_values_is_compared_by_every_type(self) -> None:
        pairs = self.evaluations(0, 5 * 3 * 44 * 44)
        self.assertTrue(pairs == [
            rules.evaluate_request([{"rule": {"combine": None, "conditions": [{"expression": {
                "attribute": "a", "operation": op, "type": kind, "value-source": None, "value": value}}]}}],
                rules.rule_input(node={"a": actual}))["input"]
            for kind in rules.TYPES for op in ("eq", "lt", "lte") for actual in rules.VALUES for value in rules.VALUES])

    def test_missing_values_and_other_names_are_tried_for_every_comparison(self) -> None:
        reqs = self.evaluations(5 * 3 * 44 * 44, 15 * 4 * 18 * 6)
        self.assertTrue(all(r["input"]["params"] == {"v": "1", "w": ""} and r["input"]["meta"] == {"v": "2"}
                            and r["rules"][0]["rule"]["combine"] is None for r in reqs))
        tried: Counter[tuple[str | None, ...]] = Counter()
        for r in reqs:
            e = r["rules"][0]["rule"]["conditions"][0]["expression"]
            self.assertEqual(e["attribute"], "a")
            tried[e["operation"], e["type"], e["value-source"], e["value"], r["input"]["node"].get("a")] += 1
        types = (None, "string", "integer", "number", "version", "", "INTEGER", "Version", "float", "string ")
        names: list[tuple[str | None, str | None]] = [(t, None) for t in types]
        names += [(None, s) for s in (None, "", "literal", "PARAM", "Meta", "param", "meta", "other")]
        self.assertTrue(tried == Counter(
            (op, t, s, v, a)
            for op in ("defined", "not_defined", "eq", "ne", "lt", "lte", "gt", "gte", None, "", "EQ", "Not_Defined",
                       "gt ", "in_range", "equal")
            for t, s in names for v in (None, "", "v", "w", "none", "1") for a in (None, "1", "", "v")))

    def test_names_with_submatches_are_tried_with_and_without_a_match(self) -> None:
        reqs = self.evaluations(5 * 3 * 44 * 44 + 15 * 4 * 18 * 6, 19 * 3)
        self.assertEqual({tuple(r["input"]["node"]) for r in reqs}, {("server", "7", "", "%1", "aserverb")})
        self.assertEqual({v for r in reqs for v in r["input"]["node"].values()}, {"1"})
        self.assertEqual([r["rules"] for r in reqs], [
            [rules.rule(None, rules.attribute_condition(name, "defined"))]
            for name in (None, *rules.SUBMATCH_TEXTS) for _ in range(3)])
        self.assertEqual([(r["input"]["id"], r["input"]["submatches"]) for r in reqs],
                         [(None, []), ("", [[0, 0]]), (rules.ID, rules.SUBMATCHES)] * 19)
        self.assertEqual([rules.ID[a:b] for a, b in rules.SUBMATCHES if a >= 0], ["web-server-7", "server", "", "7"])

    def test_every_resource_and_operation_meets_every_expression(self) -> None:
        reqs = self.evaluations(self.ATTRIBUTES, self.RESOURCES)
        keys = ("class", "provider", "type")
        tried = Counter((*(r["input"][k] for k in keys), *(r["rules"][0]["rule"]["conditions"][0]["rsc_expression"][k]
                                                         for k in keys)) for r in reqs[:192])
        self.assertTrue(tried == Counter(
            (*agent.values(), c, p, t) for agent in rules.AGENTS for c in (None, "ocf", "stonith", "OCF")
            for p in (None, "heartbeat", "") for t in (None, "IPaddr2", "fence_xvm", "ipaddr2")))
        self.assertTrue(reqs[192:] == [
            rules.evaluate_request([rules.rule(None, {"op_expression": {"name": name, "interval": interval}})],
                                   rules.rule_input(name=actual, interval=ms))["input"]
            for name in (None, "", "monitor", "Monitor", "start") for actual in (None, "", "monitor")
            for interval in rules.INTERVALS for ms in (0, 10, 10000, 4294967295)])

    def test_rules_of_up_to_three_conditions_are_combined(self) -> None:
        reqs = self.evaluations(self.ATTRIBUTES + self.RESOURCES, self.COMBINED)
        self.assertTrue(all(r["input"] == rules.rule_input(node={"a": "1"}) for r in reqs))
        conditions = [rules.PASSING, rules.FAILING, *rules.CHANGING, {"other": "acl_target"}]
        lists = [list(cs) for n in range(4) for cs in itertools.product(conditions, repeat=n)]
        wanted: list[tuple[Any, Any]] = [([rules.rule(combine, *cs)], None)
                                         for combine in rules.COMBINE for cs in lists]
        wanted += [([rules.rule(outer, rules.rule(inner, *cs), c)], rules.HELD[1]) for outer in ("and", "or")
                   for inner in ("and", "or") for cs in lists if len(cs) < 3 for c in conditions]
        wanted += [([rules.rule(None, c) for c in cs], None) for cs in lists]
        self.assertTrue([(r["rules"], r["next"]) for r in reqs] == wanted)

    def blocks(self, part: int) -> list[dict[str, Any]]:
        start = sum(self.BLOCKS[:part])
        return self.inputs("rule_blocks")[start:start + self.BLOCKS[part]]

    def test_the_documented_blocks_are_tried(self) -> None:
        reqs = self.blocks(0)
        self.assertEqual([(r["input"]["node"], r["wanted"]) for r in reqs[:3]],
                         [({"#uname": f"node{n}"}, "instance_attributes") for n in (1, 2, 3)])
        self.assertEqual([(r["input"]["now"], r["wanted"]) for r in reqs[3:]],
                         [(time(2024, day, hour * 3600, 0), "meta_attributes") for day in (61, 62)
                          for hour in (8, 9, 16, 17)])
        self.assertTrue(all(r["blocks"] == rules.SPECIAL for r in reqs[:3]))
        for n in (1, 2):
            self.assertEqual(rules.SPECIAL[n - 1]["rules"], rules.on_node(f"node{n}"))
        self.assertEqual(rules.on_node("x"), [{"rule": {"combine": None, "conditions": [{"expression": {
            "attribute": "#uname", "operation": "eq", "type": None, "value-source": None, "value": "x"}}]}}])
        self.assertTrue(all(r["blocks"] == rules.CORE_HOURS for r in reqs[3:]))
        others = ("first", "overwrite", "table", "clock", "next")
        self.assertTrue(all([r[k] for k in others] == [None, False, {}, 0, None] for r in reqs))

    def test_two_and_three_blocks_meet_in_every_way(self) -> None:
        given = rules.rule_input(node={"a": "1"})
        pairs = [rules.blocks_request(
            [rules.block("a", a, [], ("p", "1"), ("q", "1")), rules.block("b", b, [], ("p", "2"))], given, first=first,
            overwrite=overwrite)["input"] for a, b, first, overwrite in itertools.product(
                rules.SCORES, rules.SCORES, (None, "a", "b", "c"), (False, True))]
        self.assertTrue(self.blocks(1) == pairs)
        kinds = list(itertools.product((None, "5"), ([], [rules.rule(None, rules.PASSING)],
                                                     [rules.rule(None, rules.FAILING)]), (False, True)))
        threes = [rules.blocks_request(
            [rules.block(name, score, rs, ("p", "#default" if default else name))
             for name, (score, rs, default) in zip("abc", three, strict=True)], given, first=first,
            overwrite=overwrite)["input"] for first, overwrite, *three in itertools.product(
                (None, "b"), (False, True), kinds, kinds, kinds)]
        self.assertTrue(self.blocks(2) == threes)

    def test_names_and_values_elements_ids_and_times_of_blocks(self) -> None:
        given = rules.rule_input(node={"a": "1"})
        lists = [ps for n in range(4) for ps in itertools.product(rules.PAIRS, repeat=n)]
        self.assertTrue(self.blocks(3) == [
            rules.blocks_request([rules.block("a", None, [], *ps)], given, overwrite=overwrite, table=table)["input"]
            for ps in lists for table in ({}, {"p": "0"}) for overwrite in (False, True)])
        self.assertTrue(self.blocks(4) == [
            rules.blocks_request([rules.block(a, None, [], ("p", "1"), element="meta_attributes"),
                                  rules.block(b, None, [], ("p", "2"), element="utilization")], given, first=first,
                                 overwrite=overwrite, wanted=wanted)["input"]
            for wanted, a, b, first, overwrite in itertools.product(
                (None, "utilization", "meta_attributes", ""), (None, "", "a"), (None, "", "b"), (None, "", "b"),
                (False, True))])
        conditions = [rules.PASSING, rules.FAILING, *rules.CHANGING]
        self.assertTrue(self.blocks(5) == [
            rules.blocks_request([rules.block("a", None, [rules.rule(None, a)], ("p", "1")),
                                  rules.block("b", "5", [rules.rule(None, b), rules.rule(None, c)], ("p", "2"))], given,
                                 held=held)["input"]
            for held, a, b, c in itertools.product((None, rules.HELD[1]), conditions, conditions, conditions)])

    def test_texts_with_submatches_intervals_and_versions(self) -> None:
        self.assertEqual(self.inputs("rule_submatches"), [
            {"text": text, "id": name, "submatches": submatches} for text in rules.SUBMATCH_TEXTS
            for name, submatches in ((rules.ID, []), (rules.ID, [[0, 12]]), (rules.ID, rules.SUBMATCHES), (None, []))])
        self.assertEqual(self.inputs("rule_interval"), [{"text": text} for text in rules.INTERVALS])
        self.assertTrue(self.inputs("rule_version") == [{"a": a, "b": b} for a in rules.VERSIONS
                                                        for b in rules.VERSIONS])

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
                 "rule_range": re.compile(r"range x\w*"), "rule_recheck": re.compile(rf"recheck{t}{held} -?\d+"),
                 "rule_evaluate": re.compile(rf"evaluate -?\d+{held}{t}{attr * 4}( [-+\w]+)+"),
                 "rule_blocks": re.compile(rf"blocks -?\d+{held}{t}{attr * 4}( [-+\w]+)+"),
                 "rule_submatches": re.compile(rf"submatches{attr * 2} \d+( -?\d+)*"),
                 "rule_interval": re.compile(rf"interval{attr}"), "rule_version": re.compile(rf"version{attr * 2}")}
        members = {"rule_date": {"expression", "now", "clock", "next"}, "rule_range": {"text"},
                   "rule_recheck": {"now", "next", "recheck_by"}, "rule_evaluate": {"rules", "input", "clock", "next"},
                   "rule_blocks": {"blocks", "wanted", "first", "overwrite", "table", "input", "clock", "next"},
                   "rule_submatches": {"text", "id", "submatches"}, "rule_interval": {"text"},
                   "rule_version": {"a", "b"}}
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
                         Counter(dict.fromkeys(("rule_date", "rule_range", "rule_recheck", "rule_evaluate",
                                                "rule_blocks", "rule_submatches", "rule_interval",
                                                "rule_version"), 3000)))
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

    def test_random_rules_reach_the_kinds_of_input(self) -> None:
        """Likewise for what is not a condition on the date and time alone."""
        reqs = list(rules.requests(seed=0, count=3000))[len(self.fixed):]
        kinds: Counter[str] = Counter()
        expressions: list[dict[str, Any]] = []

        def walk(condition: dict[str, Any], depth: int) -> None:
            (kind, e), = condition.items()
            kinds[kind] += 1
            if kind == "rule":
                kinds[f"depth {depth}"] += 1
                for inner in e["conditions"]:
                    walk(inner, depth + 1)
            if kind == "expression":
                expressions.append(e)

        evaluations = [r["input"] for r in reqs if r["op"] == "rule_evaluate"]
        for r in evaluations:
            for one in r["rules"]:
                walk(one, 0)
        for kind in ("rule", "expression", "date_expression", "rsc_expression", "op_expression", "other", "depth 1",
                     "depth 2"):
            self.assertGreater(kinds[kind], 200, kind)
        for name, texts in (("operation", rules.COMPARISONS), ("type", rules.TYPES),
                            ("value-source", [None, "literal", "param", "meta"]), ("attribute", rules.NAMES)):
            counted = Counter(e[name] for e in expressions)
            for text in texts:
                self.assertGreater(counted[text], 100, (name, text))
        self.assertGreater(sum(len(r["rules"]) == 2 for r in evaluations), 300)
        self.assertGreater(sum(r["next"] is not None for r in evaluations), 300)
        self.assertGreater(sum(r["input"]["id"] is not None for r in evaluations), 1000)
        intervals = [r["input"]["text"] for r in reqs if r["op"] == "rule_interval"]
        for pattern in (r"P.*", r"\d+", r"\d+ ?[a-zA-Z]+", r"-.*", r"\d+\.5.*"):
            self.assertGreater(sum(bool(re.fullmatch(pattern, s)) for s in intervals), 30, pattern)
        versions = [(r["input"]["a"], r["input"]["b"]) for r in reqs if r["op"] == "rule_version"]
        self.assertGreater(sum(a == b for a, b in versions), 50)
        self.assertGreater(sum(a != b and b.startswith(a) for a, b in versions), 100)
        self.assertGreater(sum(not re.fullmatch(r"[\d.]*", a) for a, _ in versions), 100)

    def test_random_blocks_reach_the_kinds_of_input(self) -> None:
        reqs = [r["input"] for r in rules.requests(seed=0, count=3000) if r["op"] == "rule_blocks"][sum(self.BLOCKS):]
        self.assertEqual({len(r["blocks"]) for r in reqs}, {1, 2, 3, 4, 5, 6})
        blocks = [b for r in reqs for b in r["blocks"]]
        for score in rules.SCORES:
            self.assertGreater(sum(b["score"] == score for b in blocks), 30, score)
        for count in range(3):
            self.assertGreater(sum(len(b["rules"]) == count for b in blocks), 1000, count)
        for count in range(4):
            self.assertGreater(sum(len(b["pairs"]) == count for b in blocks), 1000, count)
        self.assertGreater(sum(["p", "#default"] in b["pairs"] for b in blocks), 300)
        self.assertGreater(sum(b["id"] is None for b in blocks), 300)
        self.assertGreater(sum(b["element"] == "meta_attributes" for b in blocks), 1000)
        self.assertGreater(sum(r["first"] in [b["id"] for b in r["blocks"]] for r in reqs), 1000)
        self.assertTrue(1200 < sum(r["overwrite"] for r in reqs) < 1800)
        for wanted in (None, "instance_attributes", "meta_attributes"):
            self.assertGreater(sum(r["wanted"] == wanted for r in reqs), 500, wanted)
        self.assertGreater(sum(bool(r["table"]) for r in reqs), 1000)
        self.assertGreater(sum(r["next"] is not None for r in reqs), 300)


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

    def test_rules_are_evaluated_as_documented_or_as_the_code_does(self) -> None:
        def passes(condition: dict[str, Any], **given: Any) -> dict[str, Any]:
            return rules.evaluate_request([rules.rule(None, condition)], rules.rule_input(**given))

        compare = rules.attribute_condition
        cases = [
            (passes(compare("a", "gt", "9", "integer"), node={"a": "10"}), True),
            (passes(compare("a", "gt", "9", "string"), node={"a": "10"}), False),
            (passes(compare("a", "lt", "1.10", "version"), node={"a": "1.9"}), True),
            (passes(compare("a", "eq", "v", None, "param"), node={"a": "1"}, params={"v": "1"}), True),
            (passes(compare("a", "eq", ""), node={"a": ""}), False),  # by the code: an empty value is none
            (passes(compare("a", "eq", "0", "number"), node={"a": "-0"}), False),  # by the code
            (passes(compare("%1", "defined"), node={"server": ""}, id=rules.ID, submatches=rules.SUBMATCHES), True),
            (passes({"rsc_expression": {"class": "ocf", "provider": None, "type": None}}, **{"class": "ocf"}), True),
            (passes({"op_expression": {"name": "monitor", "interval": "10s"}}, name="monitor", interval=10000), True),
            (passes({"op_expression": {"name": "monitor", "interval": "P1D"}}, name="monitor", interval=86400000),
             False),  # by the code: a day is none
        ]
        answers = self.ask([request for request, _ in cases])
        self.assertEqual(answers, [{"ok": {"passes": passed, "next": None}} for _, passed in cases])

    def test_blocks_are_read_as_documented_or_as_the_code_does(self) -> None:
        def ports(*scores: str | None) -> list[dict[str, Any]]:
            return [rules.block(f"b{i}", score, [], ("port", str(i))) for i, score in enumerate(scores)]

        given = rules.rule_input()
        bootstrap = [rules.block("cib-bootstrap-options", None, [], ("o", "1")), rules.block("x", "9", [], ("o", "2"))]
        reset = [rules.block("a", "5", [], ("o", "1")), rules.block("b", None, [], ("o", "#default"))]
        cases: list[tuple[dict[str, Any], dict[str, str]]] = [
            *((rules.blocks_request(rules.SPECIAL, rules.rule_input(node={"#uname": node})), table) for node, table in (
                ("node1", {"interface": "eth1", "port": "9999"}), ("node2", {"interface": "eth2", "port": "8888"}),
                ("node3", {"interface": "eth0", "port": "9999"}))),
            *((rules.blocks_request(rules.CORE_HOURS, rules.rule_input(now=time(2024, day, hour * 3600, 0))),
               {"resource-stickiness": value})
              for day, hour, value in ((61, 8, "0"), (61, 9, "INFINITY"), (61, 17, "0"), (62, 9, "0"))),
            (rules.blocks_request(ports("1", "2"), given), {"port": "1"}),
            (rules.blocks_request(ports("1", "2"), given, overwrite=True), {"port": "1"}),
            (rules.blocks_request(ports(None, None), given), {"port": "1"}),  # by the code: not the one listed first
            (rules.blocks_request(ports(None, None), given, overwrite=True), {"port": "0"}),
            (rules.blocks_request(bootstrap, given, first="cib-bootstrap-options"), {"o": "1"}),
            (rules.blocks_request(bootstrap, given, first="cib-bootstrap-options", overwrite=True),
             {"o": "2"}),  # by the code: the bootstrap set gives way
            (rules.blocks_request(reset, given), {}),  # by the code: #default removes a value with a higher score
            (rules.blocks_request(reset, given, table={"o": "0", "z": "0"}), {"z": "0"}),
        ]
        cases += [
            (rules.blocks_request(ports("x", "-1"), given), {"port": "0"}),  # by the code: a score that is none is 0
            (rules.blocks_request(ports("x", "1"), given), {"port": "1"}),
            (rules.blocks_request([rules.block("a", "1", [], ("o", "1")), rules.block(None, None, [], ("o", "2"))],
                                  given), {"o": "2"}),  # by the code: no ID is the first if none is named
            (rules.blocks_request([rules.block("a", None, [], ("o", "1"), ("o", "2"))], given), {"o": "1"}),
            (rules.blocks_request([rules.block("a", None, [], ("o", "1"), ("o", "2"))], given, overwrite=True),
             {"o": "2"}),
            (rules.blocks_request([rules.block("a", "1", [], ("o", "1"), element="m"),
                                   rules.block("b", None, [], ("o", "2"))], given, wanted="instance_attributes"),
             {"o": "2"}),
        ]
        answers = self.ask([request for request, _ in cases])
        self.assertEqual(answers, [{"ok": {"table": table, "next": None}} for _, table in cases])
        april = {"date_expression": rules.expression("gt", "2024-04-01 00:00:00Z")}
        may = {"date_expression": rules.expression("gt", "2024-05-01 00:00:00Z")}
        later = [rules.block("a", "5", [], ("o", "1")), rules.block("b", "2", [rules.rule(None, may)], ("o", "2")),
                 rules.block("c", "1", [rules.rule(None, april)], ("o", "3"))]
        answers = self.ask([rules.blocks_request(later, given), rules.blocks_request(later, given, held=NOW)])
        self.assertEqual(answers, [{"ok": {"table": {"o": "1"}, "next": t}} for t in (time(2024, 92, 1, 0), NOW)])

    def test_what_of_rules_is_outside_the_model(self) -> None:
        def compare(a: str, b: str, kind: str) -> dict[str, Any]:
            return rules.evaluate_request([rules.rule(None, rules.attribute_condition("a", "lt", b, kind))],
                                          rules.rule_input(node={"a": a}))

        refused = [compare("1.0", "1.0a", "version"), compare("0x1", "1", "number"),
                   compare("1234567890123456", "1", "number"), compare("1", "1e251", "number"),
                   {"op": "rule_submatches", "input": {"text": "%1", "id": "ab", "submatches": [[0, 3]]}},
                   {"op": "rule_interval", "input": {"text": "P10000Y"}}]
        for request, answer in zip(refused, self.ask(refused), strict=True):
            with self.subTest(request=request):
                self.assertEqual(list(answer), ["unsupported"])
        taken = [compare("123456789012345", "1", "number"), compare("1", "1e250", "number"),
                 {"op": "rule_submatches", "input": {"text": "%1", "id": "ab", "submatches": [[0, 2]]}},
                 {"op": "rule_interval", "input": {"text": "P9999Y"}}]
        for request, answer in zip(taken, self.ask(taken), strict=True):
            with self.subTest(request=request):
                self.assertEqual(list(answer), ["ok"])
        self.assertEqual(self.ask([{"op": "rule_version", "input": {"a": "1.0", "b": b}} for b in ("1.0a", "1.0")]),
                         [{"ok": None}, {"ok": 0}])

    def test_bad_requests_are_errors(self) -> None:
        bad: list[dict[str, Any]] = [
            {"op": "rule_range", "input": {"text": None}}, {"op": "rule_recheck", "input": {"now": NOW}},
            {"op": "rule_date", "input": {"expression": {}, "now": NOW, "clock": 0, "next": None}}]
        bad += [rules.evaluate_request([rules.rule(None, {"other": name})], rules.rule_input()) for name in
                ("rule", "expression", "date_expression", "rsc_expression", "op_expression")]
        block = rules.block("a", None, [], ("p", "1"))
        bad += [rules.blocks_request([block | change], rules.rule_input()) for change in (
            {"element": None}, {"pairs": [["p"]]}, {"rules": [rules.PASSING]})]
        number = rules.blocks_request([], rules.rule_input())
        number["input"]["overwrite"] = 1
        bad.append(number)
        for answer in self.ask(bad):
            self.assertEqual(list(answer), ["error"])


if __name__ == "__main__":
    unittest.main()
