# SPDX-License-Identifier: GPL-2.0-or-later
"""Requests for rules and their conditions (lib/common/rules.c), for blocks of names and values with rules
(lib/pengine/rules.c), and their oracle lines.

The oracle is oracle/harness/rules.c; see its header for the line format. The operations are those
of PcmkVerif/Cli/Rule.lean.
"""

from __future__ import annotations

import calendar
import datetime
import random
from collections.abc import Iterator
from typing import Any

from difftest.dates import DAY, OFFSETS, UNITS, random_text, random_time, time
from difftest.scores import INT_MAX, INT_MIN, encode_str

DURATION = ["years", "months", "weeks", "days", "hours", "minutes", "seconds"]
DATE_SPEC = ["years", "months", "monthdays", "hours", "minutes", "seconds", "yeardays", "weekyears", "weeks",
             "weekdays", "moon"]

# Operations: those there are, in other cases too, and some there are not.
OPERATIONS = [None, "in_range", "gt", "lt", "date_spec", "IN_RANGE", "Gt", "", "eq", "in-range", "gt "]

# Texts of ranges: the documented forms, and what a lenient reader makes of others.
RANGE_TEXTS = [
    "0", "3-", "-5", "4-6", "", "-", "--", "---", "--5", "-1", "-1-", "5--1", "4--6", "-5-6", "-5-", "6-4", "0-0",
    "1-1",
    " 5", "5 ", " 5-6", "5 -6", "5- 6", "5-6 ", "- 5", " -5", " -5-7", " -1-7", " ", "+3", "+3-+4", "-+5", "+-5",
    "3-4-5",
    "3--", "3-x", "x-3", "x", "3x", "3x-4", "3-4x", "1.5", "1,2", "*", "0x10", "007", "\t5", "5-\t6", "\x0b5",
    "2147483647",
    "2147483648-", "4294967296", "4294967295-", "9223372036854775807", "9223372036854775808", "-9223372036854775807",
    "-9223372036854775808", "--9223372036854775808", "--9223372036854775809", "1-9223372036854775808",
    "9223372036854775808-1", "99999999999999999999-", "-99999999999999999999",
]

# Amounts of a duration, as texts.
AMOUNT_TEXTS = ["0", "1", "-1", "+2", " 3", "4x", "", "x", "-", "1.5", "2147483648", "-2147483649",
                "99999999999999999999"]

# Most of each unit that can be multiplied to seconds or days within a C int.
MOST = {"weeks": 306783378, "hours": 596523, "minutes": 35791394}


def expression(operation: str | None = None, start: str | None = None, end: str | None = None,
               duration: dict[str, str] | None = None, date_spec: dict[str, str] | None = None) -> dict[str, Any]:
    """A date_expression; of its elements only the attributes that are there need to be given."""
    return {"operation": operation, "start": start, "end": end,
            "duration": None if duration is None else {k: duration.get(k) for k in DURATION},
            "date_spec": None if date_spec is None else {k: date_spec.get(k) for k in DATE_SPEC}}


def date_request(expr: dict[str, Any], now: dict[str, int], clock: int = 0,
                 held: dict[str, int] | None = None) -> dict[str, Any]:
    return {"op": "rule_date", "input": {"expression": expr, "now": now, "clock": clock, "next": held}}


def shifted(t: dict[str, int], seconds: int, offset: int) -> dict[str, int]:
    """The instant `seconds` after `t`, as a clock `offset` seconds ahead of UTC shows it (within the years
    1 to 9999)."""
    first = datetime.datetime(1, 1, 1)
    days = datetime.date(t["year"], 1, 1).toordinal() - 1 + t["day"] - 1
    total = days * DAY + t["seconds"] - t["offset"] + seconds + offset
    last = datetime.date(9999, 12, 31).toordinal() * DAY - 1
    d = first + datetime.timedelta(seconds=min(max(total, 0), last))
    return time(d.year, d.timetuple().tm_yday, d.hour * 3600 + d.minute * 60 + d.second, offset)


def write(t: dict[str, int], form: str) -> str:
    """A date/time as a text: with its distance from UTC after a space ("spaced") or not at all ("local"),
    or as UTC ("utc"), or only its date ("date")."""
    if form == "utc":
        t = shifted(t, 0, 0)
    date = datetime.date(t["year"], 1, 1) + datetime.timedelta(days=t["day"] - 1)
    s = t["seconds"]
    day, clock = f"{date.year:04}-{date.month:02}-{date.day:02}", f"{s // 3600:02}:{s // 60 % 60:02}:{s % 60:02}"
    if form == "date":
        return day
    off = abs(t["offset"])
    zone = {"utc": "Z", "local": ""}.get(
        form, f' {"-" if t["offset"] < 0 else "+"}{off // 3600:02}:{off // 60 % 60:02}:{off % 60:02}')
    return f"{day} {clock}{zone}"


# Starts and ends whose surroundings are tried to the second: midnight in UTC and elsewhere, the ends of
# years, leap days.
EDGES = [time(2024, 62, 0, 0), time(2024, 61, 0, 0), time(2024, 61, 68400, -18000), time(2024, 1, 0, 0),
         time(2024, 366, DAY - 1, 0), time(2023, 365, DAY - 1, 0), time(2005, 1, 0, 0), time(2024, 60, 32400, 32400),
         time(1, 1, 0, 0), time(9999, 365, DAY - 1, 0)]

# Conditions of the documentation and of upstream's tests (lib/common/tests/rules, cts/cts-cli.in) @
# Pacemaker-2.1.11, each with times around which it changes.
EXAMPLES: list[tuple[dict[str, Any], list[dict[str, int]]]] = [
    (expression("in_range", "2005-001", None, {"years": "1"}), [time(2005, 1, 0, 0), time(2006, 1, 0, 0)]),
    (expression("date_spec", date_spec={"years": "2005"}), [time(2005, 1, 0, 0), time(2006, 1, 0, 0)]),
    (expression("date_spec", date_spec={"hours": "9-16", "weekdays": "1-5"}),
     [time(2024, 5, 9 * 3600, 0), time(2024, 5, 17 * 3600, 0), time(2024, 6, 9 * 3600, 0)]),
    (expression("in_range", "2005-03-01", "2005-04-01"), [time(2005, 60, 0, 0), time(2005, 91, 0, 0)]),
    (expression("in_range", "2019-09-20 21:00:00 -05:00", "2019-09-20 23:00:00 -05:00"),
     [time(2019, 263, 75600, -18000), time(2019, 263, 82800, -18000)]),
    (expression("in_range", "2024-02-01 12:00:00", "2024-02-01 15:00:00"),
     [time(2024, 32, 43200, 0), time(2024, 32, 54000, 0)]),
    (expression("in_range", None, "2024-02-01 15:00:00"), [time(2024, 32, 54000, 0)]),
    (expression("in_range", "2024-02-01 12:00:00", None, {"years": "1", "months": "1", "hours": "not-an-int"}),
     [time(2025, 60, 43200, 0)]),
    (expression("date_spec", date_spec={"years": "2019", "moon": "0-7"}), [time(2019, 1, 0, 0)]),
    (expression("gt", "2024-02-01 12:00:00"), [time(2024, 32, 43200, 0)]),
    (expression("lt", None, "2024-02-01 15:00:00"), [time(2024, 32, 54000, 0)]),
    (expression("in_range", "2024-03-01", None, {"years": "1"}), [time(2025, 60, 0, 0), time(2025, 61, 0, 0)]),
    (expression("in_range", "2024-12-31", None, {"years": "1"}), [time(2025, 365, 0, 0), time(2026, 1, 0, 0)]),
]


# The node's distances from UTC at which the conditions above are evaluated.
CLOCKS = [0, -18000, 32400, -12600, 1 - DAY]

# What conditions are tried for the surroundings of an edge: the operation, whether it has a start and an
# end, and its duration.
AROUND_EDGES: list[tuple[str, bool, bool, dict[str, str] | None]] = [
    ("gt", True, False, None), ("lt", False, True, None), ("in_range", True, False, None),
    ("in_range", False, True, None), ("in_range", True, True, None), ("in_range", True, False, {"days": "1"}),
    ("in_range", True, False, {"seconds": "-1"})]

# Starts, ends and durations that are missing, refused, or before and after NOON.
NOON = time(2024, 61, 43200, 0)
FORM_DATES = [None, "", "x", "2024-02-30", "2024-02-01", "2024-03-01 12:00:00Z", "2024-04-01"]
FORM_DURATIONS: list[dict[str, str] | None] = [None, {}, {"months": "1"}, {"days": "x"}]
THIS_YEAR = {"years": "2024"}

# What another condition gave as the next change, and the conditions that it meets at NOON.
HELD = [time(2024, 61, 43200, 0), time(2024, 92, 0, 0), time(2024, 91, DAY, 0), time(2024, 92, 1, 0),
        time(2025, 1, 0, 0)]
MEETING_HELD = [
    expression("gt", "2024-04-01"), expression("lt", None, "2024-04-01"), expression("in_range", "2024-04-01"),
    expression("in_range", None, "2024-04-01"), expression("in_range", None, "2024-03-31 23:59:59Z"),
    expression("gt", "2024-02-01"), expression("date_spec", date_spec={"years": "2025-"})]

# Durations that would lead below year 1, where an addition does not go, at their end or on the way.
BELOW_YEAR_1 = [("0002-01-02 00:00:00Z", {"weeks": "-200", "days": "1400"}),
                ("0001-02-01 00:00:00Z", {"months": "-12"}), ("0001-02-01 00:00:00Z", {"days": "-32"}),
                ("0002-02-01 00:00:00Z", {"years": "-1", "months": "-2", "days": "40"})]
FIRST_YEARS = [time(year, 1, 0, 0) for year in (1, 2, 3, 4, 5)]

# Current times at 24:00:00, which an addition can leave, and what is asked of them.
END_OF_DAY = [time(2024, 60, DAY, offset) for offset in (0, 3600, -3600)]
END_OF_DAY_SPECS = [{"hours": "24"}, {"hours": "0"}, {"minutes": "0", "seconds": "0"}, {"monthdays": "29"},
                    {"monthdays": "1"}, {"weekdays": "4"}, {"weekdays": "5"}]

# Numbers around those that each attribute of a date_spec can have, and times that differ in them.
CALENDAR_NUMBERS: dict[str, list[int]] = {
    "years": list(range(2019, 2028)), "months": [0, 1, 2, 6, 11, 12, 13], "monthdays": [0, 1, 2, 16, 30, 31, 32],
    "hours": [0, 1, 2, 12, 22, 23, 24], "minutes": [0, 1, 2, 30, 58, 59, 60], "seconds": [0, 1, 2, 30, 58, 59, 60],
    "yeardays": [0, 1, 2, 183, 365, 366, 367], "weekyears": list(range(2019, 2028)), "weeks": [0, 1, 2, 27, 52, 53, 54],
    "weekdays": list(range(9)), "moon": list(range(9))}
CALENDAR_TIMES = [time(y, d, s, 0) for y in (2020, 2023, 2024, 2026) for d in (1, 2, 59, 60, 61, 365)
                  for s in (0, DAY - 1)]

# What was asked for before a re-check is, in seconds since the epoch: none, the instant of the first edge, and others.
RECHECKS = [0, 1, INT_MAX, INT_MIN, 1709337600, 1709337601]


def around(expr: dict[str, Any], t: dict[str, int]) -> Iterator[dict[str, Any]]:
    """A condition a second before a time, at it and a second after it, on each clock."""
    for offset in CLOCKS:
        for s in (-1, 0, 1):
            yield date_request(expr, shifted(t, s, offset), offset)


def edge_requests() -> Iterator[dict[str, Any]]:
    """Every operation at, before and after its start and end, on clocks in several time zones."""
    for expr, times in EXAMPLES:
        for t in times:
            yield from around(expr, t)
    for t in EDGES:
        for form in ("utc", "spaced", "local", "date"):
            text = write(t, form)
            for op, start, end, duration in AROUND_EDGES:
                yield from around(expression(op, text if start else None, text if end else None, duration), t)


def form_requests() -> Iterator[dict[str, Any]]:
    """What is missing, refused or there too many, for each operation."""
    for op in OPERATIONS:
        for start in FORM_DATES:
            for end in FORM_DATES:
                for duration in FORM_DURATIONS:
                    yield date_request(expression(op, start, end, duration, THIS_YEAR), NOON)
        yield date_request(expression(op, FORM_DATES[4]), NOON)
        yield date_request(expression(op, date_spec={}), NOON)
    for held in HELD:
        for expr in MEETING_HELD:
            yield date_request(expr, NOON, 0, held)
    for unit in DURATION:
        most = MOST.get(unit, 0)
        for n in [*AMOUNT_TEXTS, str(most), str(most + 1), str(-most)]:
            yield date_request(expression(None, "2024-02-29 12:00:00", None, {unit: n}), NOON)
    for start, duration in BELOW_YEAR_1:
        for now in FIRST_YEARS:
            yield date_request(expression(None, start, None, duration), now)
    for now in END_OF_DAY:
        for spec in END_OF_DAY_SPECS:
            yield date_request(expression("date_spec", date_spec=spec), now, now["offset"])
        for offset in (0, 3600, -3600):
            text = write(time(2024, 61, 0, offset), "spaced")
            for expr in (expression("gt", text), expression("lt", None, text), expression("in_range", text, text)):
                yield date_request(expr, now, now["offset"])
    for name in DATE_SPEC:
        for text in RANGE_TEXTS:
            yield date_request(expression("date_spec", date_spec={name: text}), NOON)


def calendar_requests() -> Iterator[dict[str, Any]]:
    """Each attribute of a date_spec with the numbers around those it can have, at times that differ in it."""
    for name, numbers in CALENDAR_NUMBERS.items():
        for n in numbers:
            for t in CALENDAR_TIMES:
                yield date_request(expression("date_spec", date_spec={name: str(n)}), t)


# ----- Conditions on node attributes, resources and operations, and whole rules -----

# What a node attribute is compared with and as what. Values that compare in different ways by different types:
# empty, signs, zeros, decimals, numbers beyond 64 bits, infinities, text after a number, upper and lower case.
COMPARISONS = ["defined", "not_defined", "eq", "ne", "lt", "lte", "gt", "gte"]
TYPES = [None, "string", "integer", "number", "version"]
VALUES = ["", "0", "-0", "+0", " 0", "0.0", "-0.0", "0e0", "0e5", "0x", ".", "1", "1.0", "1.", "01", "+1", "-1", "9",
          "10", "10abc", "1.5", "-1.5", "1e1", "1e", ".5", "1234", "3000", "20000", "abc", "ABC", "abd", "ab", "true",
          "inf", "-INFINITY", "nan", "9223372036854775807", "9223372036854775808", "-9223372036854775809",
          "2.1.11", "2.1.9", "1.0-1", "1.0-2", "_"]

# Names of operations, types, sources and combinations that are spelled otherwise, or are none.
OTHER_SPELLINGS: dict[str, list[str | None]] = {
    "operation": [None, "", "EQ", "Not_Defined", "gt ", "in_range", "equal"],
    "type": ["", "INTEGER", "Version", "float", "string "],
    "value-source": [None, "", "literal", "PARAM", "Meta", "param", "meta", "other"]}
COMBINE = [None, "and", "or", "OR", "And", "", "xor", "or "]

# Versions that compare in one step, in several, by signs, or never.
VERSIONS = ["", "0", "1", "1.0", "1.0.0", "1.", "1..1", ".1", ".", "..", "01", "1.01", "2.1.11", "2.1.9", "1.0-1",
            "1.0-2", "1.0+1", "1.0a", "1.0b", "1.0.a", "1.0-rc1", "1.0.5", "a", "b", "a.1", " 1", "1. 1", "1 ", "-1",
            "2147483647", "2147483648", "4294967296", "9223372036854775807", "9223372036854775808",
            "-9223372036854775809", "1.99999999999999999999"]

# Intervals: units and their prefixes, decimals, white space, limits, and durations.
INTERVALS = [None, "", "0", "10", "10s", "10 s", " 10 s ", "10sec", "10S", "10ms", "1500ms", "10msec", "1us", "999us",
             "1000us", "1999usec", "2m", "2min", "2M", "2MS", "2months", "1h", "1hr", "1hours", "1d", "1 day", "s",
             "-1", "-0", "-1us", "+5", "1.5s", "1.9.9ms", ".5s", "1,5s", "10 x", "abc", "0x10", "4294967", "4294968",
             "4294967295ms", "4294967296ms", "9223372036854775807", "9223372036854775807ms", "9223372036854775808us",
             "99999999999999999999x", "-99999999999999999999",
             "P", "P1D", "P2D", "P0D", "PT0S", "PT10S", "PT1M", "P1M", "P1Y", "P2Y", "P1W", "P1DT1H", "P-1D", "PT-5S",
             "P49D", "P51D", "P9999Y", "P1M-31D", "PT10", "PT10S/", "P1DT", "p1d", " PT10S", "PT1.5S"]

# Names with submatches of ID, of which the third took no part and the fourth is empty.
ID = "web-server-7"
SUBMATCHES = [[0, 12], [4, 10], [-1, -1], [5, 5], [11, 12]]
SUBMATCH_TEXTS = ["", "%", "%%", "%0", "%1", "%2", "%3", "%4", "%5", "%9", "a%1b", "%1%4", "%%1", "%1%", "%x", "%10",
                  "% 1", "plain"]

AGENTS: list[dict[str, str | None]] = [
    {"class": None, "provider": None, "type": None}, {"class": "ocf", "provider": "heartbeat", "type": "IPaddr2"},
    {"class": "stonith", "provider": None, "type": "fence_xvm"}, {"class": "OCF", "provider": "", "type": "ipaddr2"}]


def attribute_condition(attribute: str | None, operation: str | None, value: str | None = None,
                        type_: str | None = None, source: str | None = None) -> dict[str, Any]:
    return {"expression": {"attribute": attribute, "operation": operation, "type": type_, "value-source": source,
                           "value": value}}


def rule(combine: str | None, *conditions: dict[str, Any]) -> dict[str, Any]:
    return {"rule": {"combine": combine, "conditions": list(conditions)}}


def rule_input(*, now: dict[str, int] = NOON, **members: Any) -> dict[str, Any]:
    """What a rule is evaluated with; only the members that are there need to be given."""
    return {"now": now, "class": None, "provider": None, "type": None, "name": None, "interval": 0, "node": {},
            "params": {}, "meta": {}, "id": None, "submatches": [], **members}


def evaluate_request(rules: list[dict[str, Any]], given: dict[str, Any], clock: int = 0,
                     held: dict[str, int] | None = None) -> dict[str, Any]:
    return {"op": "rule_evaluate", "input": {"rules": rules, "input": given, "clock": clock, "next": held}}


PASSING, FAILING = attribute_condition("a", "defined"), attribute_condition("a", "not_defined")
CHANGING = [{"date_expression": expression("gt", "2024-02-01")}, {"date_expression": expression("gt", "2024-04-01")},
            {"date_expression": expression("lt", None, "2024-03-15")}]


def attribute_requests() -> Iterator[dict[str, Any]]:
    """Every pair of values by every type with operations that tell less, equal and greater; every operation with
    values that are missing, and names of types and sources; and names with submatches."""
    for type_ in TYPES:
        for op in ("eq", "lt", "lte"):
            for actual in VALUES:
                for value in VALUES:
                    yield evaluate_request([rule(None, attribute_condition("a", op, value, type_))],
                                           rule_input(node={"a": actual}))
    others: list[tuple[str | None, str | None]] = [
        *((t, None) for t in [*TYPES, *OTHER_SPELLINGS["type"]]), *((None, s) for s in OTHER_SPELLINGS["value-source"])]
    nodes: list[dict[str, str]] = [{}, {"a": "1"}, {"a": ""}, {"a": "v"}]
    for op_ in [*COMPARISONS, *OTHER_SPELLINGS["operation"]]:
        for node in nodes:
            for other, source in others:
                for given in (None, "", "v", "w", "none", "1"):
                    yield evaluate_request([rule(None, attribute_condition("a", op_, given, other, source))],
                                           rule_input(node=node, params={"v": "1", "w": ""}, meta={"v": "2"}))
    matches: list[dict[str, Any]] = [{}, {"id": "", "submatches": [[0, 0]]}, {"id": ID, "submatches": SUBMATCHES}]
    for name in (None, *SUBMATCH_TEXTS):
        for matched in matches:
            yield evaluate_request([rule(None, attribute_condition(name, "defined"))],
                                   rule_input(**matched, node={"server": "1", "7": "1", "": "1", "%1": "1",
                                                               "aserverb": "1"}))


def resource_requests() -> Iterator[dict[str, Any]]:
    """Every resource against every expression, and likewise operations and intervals."""
    texts = {k: [None, *dict.fromkeys(a[k] for a in AGENTS if a[k] is not None)] for k in ("class", "provider", "type")}
    for agent in AGENTS:
        for standard in texts["class"]:
            for provider in texts["provider"]:
                for type_ in texts["type"]:
                    wanted = {"rsc_expression": {"class": standard, "provider": provider, "type": type_}}
                    yield evaluate_request([rule(None, wanted)], rule_input(**dict[str, Any](agent)))
    for name in (None, "", "monitor", "Monitor", "start"):
        for actual in (None, "", "monitor"):
            for interval in INTERVALS:
                for ms in (0, 10, 10000, 4294967295):
                    yield evaluate_request([rule(None, {"op_expression": {"name": name, "interval": interval}})],
                                           rule_input(name=actual, interval=ms))


def combined_requests() -> Iterator[dict[str, Any]]:
    """Rules of up to three conditions that pass, do not or change with time, and several rules."""
    conditions = [PASSING, FAILING, *CHANGING, {"other": "acl_target"}]
    lists = [[], *([c] for c in conditions), *([c, d] for c in conditions for d in conditions),
             *([c, d, e] for c in conditions for d in conditions for e in conditions)]
    given = rule_input(node={"a": "1"})
    for combine in COMBINE:
        for cs in lists:
            yield evaluate_request([rule(combine, *cs)], given)
    for outer in ("and", "or"):
        for inner in ("and", "or"):
            for cs in lists[:43]:
                for c in conditions:
                    yield evaluate_request([rule(outer, rule(inner, *cs), c)], given, 0, HELD[1])
    for cs in lists:
        yield evaluate_request([rule(None, c) for c in cs], given)


def block(name: str | None, score: str | None, rules: list[dict[str, Any]], *pairs: tuple[str | None, str | None],
          element: str = "instance_attributes") -> dict[str, Any]:
    return {"element": element, "id": name, "score": score, "rules": rules, "pairs": [list(pair) for pair in pairs]}


def blocks_request(blocks: list[dict[str, Any]], given: dict[str, Any], *, first: str | None = None,
                   overwrite: bool = False, table: dict[str, str] | None = None, wanted: str | None = None,
                   clock: int = 0, held: dict[str, int] | None = None) -> dict[str, Any]:
    return {"op": "rule_blocks", "input": {
        "blocks": blocks, "wanted": wanted, "first": first, "overwrite": overwrite, "table": table or {},
        "input": given, "clock": clock, "next": held}}


def on_node(name: str) -> list[dict[str, Any]]:
    return [rule(None, attribute_condition("#uname", "eq", name))]


# The documentation's example of resource options, and its example of working hours.
SPECIAL = [block("special-node1", "3", on_node("node1"), ("interface", "eth1")),
           block("special-node2", "2", on_node("node2"), ("interface", "eth2"), ("port", "8888")),
           block("defaults", "1", [], ("interface", "eth0"), ("port", "9999"))]
CORE_HOURS = [
    block("core-hours", "2", [rule(None, {"date_expression": expression(
        "date_spec", date_spec={"hours": "9-16", "weekdays": "1-5"})})], ("resource-stickiness", "INFINITY"),
        element="meta_attributes"),
    block("after-hours", "1", [], ("resource-stickiness", "0"), element="meta_attributes")]

# Scores of blocks, some of them the same as others, and some that cannot be read.
SCORES = [None, "0", "-0", "1", "+1", "-1", "INFINITY", "-INFINITY", "1000000", "1000001", "-1000001", "", "x", "1x",
          "red"]
PAIRS: list[tuple[str | None, str | None]] = [
    ("p", "1"), ("p", "2"), ("p", "#default"), ("p", "#DEFAULT"), ("P", "3"), ("p", ""), (None, "4"), ("p", None),
    ("q", "#default ")]


def block_requests() -> Iterator[dict[str, Any]]:
    """The documentation's examples; two blocks with every pair of scores; three with equal or other scores that
    apply or not; every list of up to three names and values in a block; blocks of other elements and without IDs;
    and blocks that change with time."""
    given = rule_input(node={"a": "1"})
    for node in ("node1", "node2", "node3"):
        yield blocks_request(SPECIAL, rule_input(node={"#uname": node}), wanted="instance_attributes")
    for day in (61, 62):  # a Friday and a Saturday
        for hour in (8, 9, 16, 17):
            yield blocks_request(CORE_HOURS, rule_input(now=time(2024, day, hour * 3600, 0)), wanted="meta_attributes")
    for a in SCORES:
        for b in SCORES:
            for first in (None, "a", "b", "c"):
                for overwrite in (False, True):
                    yield blocks_request([block("a", a, [], ("p", "1"), ("q", "1")), block("b", b, [], ("p", "2"))],
                                         given, first=first, overwrite=overwrite)
    kinds: list[tuple[str | None, list[dict[str, Any]], str | None]] = [
        (score, rules, value) for score in (None, "5") for rules in ([], [rule(None, PASSING)], [rule(None, FAILING)])
        for value in (None, "#default")]
    for first in (None, "b"):
        for overwrite in (False, True):
            for x in kinds:
                for y in kinds:
                    for z in kinds:
                        yield blocks_request(
                            [block(name, score, rules, ("p", value or name))
                             for name, (score, rules, value) in zip("abc", (x, y, z), strict=True)],
                            given, first=first, overwrite=overwrite)
    lists = [[], *([p] for p in PAIRS), *([p, q] for p in PAIRS for q in PAIRS),
             *([p, q, r] for p in PAIRS for q in PAIRS for r in PAIRS)]
    for pairs in lists:
        for table in ({}, {"p": "0"}):
            for overwrite in (False, True):
                yield blocks_request([block("a", None, [], *pairs)], given, overwrite=overwrite, table=table)
    for wanted in (None, "utilization", "meta_attributes", ""):
        for a in (None, "", "a"):
            for b in (None, "", "b"):
                for first in (None, "", "b"):
                    for overwrite in (False, True):
                        yield blocks_request([block(a, None, [], ("p", "1"), element="meta_attributes"),
                                              block(b, None, [], ("p", "2"), element="utilization")],
                                             given, first=first, overwrite=overwrite, wanted=wanted)
    conditions = [PASSING, FAILING, *CHANGING]
    for held in (None, HELD[1]):
        for a_ in conditions:
            for b_ in conditions:
                for c_ in conditions:
                    yield blocks_request([block("a", None, [rule(None, a_)], ("p", "1")),
                                          block("b", "5", [rule(None, b_), rule(None, c_)], ("p", "2"))],
                                         given, held=held)


# The random inputs are not mutated: see the same mark in difftest/scores.py. What matters of them is
# checked by test_random_requests_reach_the_kinds_of_input (tests/scripts/test_difftest_rules.py).
# pragma: no mutate start
def random_moment(rng: random.Random) -> dict[str, int]:
    """A date/time that can be written."""
    t = random_time(rng)
    minutes = rng.choice([0, 0, 60, -300, 540, -210, 345, rng.randint(-1439, 1439)])
    seconds = minutes * 60 if rng.random() < 0.3 else t["seconds"]  # midnight in UTC, or any time
    return time(t["year"], min(t["day"], 365 + calendar.isleap(t["year"])), seconds % DAY, minutes * 60)


def random_amount_text(rng: random.Random, unit: str) -> str:
    if rng.random() < 0.15:
        return rng.choice(AMOUNT_TEXTS)
    if rng.random() < 0.1:  # around the most that is supported, but not so many days that the loops are long
        n = {"hours": MOST["hours"], "minutes": MOST["minutes"], "seconds": INT_MAX}.get(unit, 1000)
        return str(rng.choice([1, -1]) * (n + rng.randint(-1, 1)))
    days = {"years": 366, "months": 31, "weeks": 7, "days": 1}.get(unit, UNITS[unit] / DAY)
    return str(rng.randint(-3, 40) if rng.random() < 0.7 else rng.randint(-int(20000 / days), int(20000 / days)))


def random_range_text(rng: random.Random, value: int) -> str:
    """A range whose ends are mostly near a value."""
    def near() -> int:
        return max(0, value + rng.choice([-1, 0, 0, 1, rng.randint(-9, 9)]))

    text = rng.choice([f"{near()}", f"{near()}-", f"-{near()}", f"{near()}-{near()}", f"{near()}-{near() + 5}"])
    if rng.random() < 0.1:
        return rng.choice(RANGE_TEXTS)
    if rng.random() < 0.15:  # a slip of the pen
        i = rng.randint(0, len(text))
        text = text[:i] + rng.choice([*"0123456789-+ x\t", ""]) + text[i + rng.randrange(2):]
    return text


def values(t: dict[str, int]) -> dict[str, int]:
    """About the values of a date_spec's attributes at a time (the real ones for most days)."""
    d = datetime.date(t["year"], 1, 1) + datetime.timedelta(days=min(t["day"] - 1, 364))
    week = d.isocalendar()
    s = t["seconds"]
    return {"years": d.year, "months": d.month, "monthdays": d.day, "hours": s // 3600, "minutes": s // 60 % 60,
            "seconds": s % 60, "yeardays": t["day"], "weekyears": week[0], "weeks": week[1], "weekdays": week[2],
            "moon": (d.toordinal() * 8 // 30) % 8}


def random_expression(rng: random.Random) -> tuple[dict[str, Any], dict[str, int]]:
    """An expression, and a time near which it may change."""
    a = random_moment(rng)
    b = shifted(a, rng.choice([0, 1, -1, rng.randint(0, 90 * DAY), rng.randint(-DAY, 400 * DAY)]), a["offset"])

    def text(t: dict[str, int]) -> str | None:
        r = rng.random()
        if r < 0.05:
            return None
        if r < 0.1:
            return random_text(rng)
        return write(t, rng.choice(["utc", "spaced", "local", "date"]))

    kind = rng.randrange(10)
    near = rng.choice([a, b])
    if kind < 2:
        return expression(rng.choice(["gt", "lt"]), text(a), text(a)), a
    if kind < 5:
        return expression(rng.choice(["in_range", None]), text(a) if rng.random() < 0.9 else None,
                          text(b) if rng.random() < 0.9 else None), near
    if kind < 7:
        units = rng.sample(DURATION, rng.randint(0, 3))
        amounts = {u: random_amount_text(rng, u) for u in units}
        return expression("in_range", text(a), None, amounts), a
    if kind < 9:
        v = values(a)
        return expression("date_spec", date_spec={
            k: random_range_text(rng, v[k]) for k in rng.sample(DATE_SPEC, rng.randint(1, 4))}), a
    return expression(rng.choice(OPERATIONS), text(a), text(b), {"days": "1"}, {"hours": "0-12"}), near


def random_now(rng: random.Random, t: dict[str, int]) -> dict[str, int]:
    offset = t["offset"] if rng.random() < 0.5 else rng.choice(OFFSETS)
    return shifted(t, rng.choice([0, 0, 1, -1, rng.randint(-DAY, DAY), rng.randint(-400 * DAY, 400 * DAY)]), offset)


def random_value(rng: random.Random) -> str:
    """A value: a number, a version, a word, or one of the fixed ones."""
    kind = rng.randrange(6)
    if kind == 0:
        return rng.choice(VALUES)
    if kind == 1:
        return str(rng.choice([rng.randint(-12, 12), rng.randint(-3000, 3000), rng.randint(-2**64, 2**64)]))
    if kind == 2:
        return f"{rng.randint(-3, 3)}.{rng.choice(['', '0', '5', '50', str(rng.randint(0, 9999))])}"
    if kind == 3:
        end = rng.choice(["e1", "e-1", "E2", ".5e1", "e", ""])
        return f"{rng.choice(['', '-', '+', ' '])}{rng.randint(0, 120)}{end}"
    if kind == 4:
        return random_version(rng)
    return "".join(rng.choice("aAbB1 ._") for _ in range(rng.randint(1, 3)))


def random_version(rng: random.Random) -> str:
    """A version, rarely with something in it that is neither a number nor a dot."""
    parts = [str(rng.choice([0, 1, 2, 9, 10, 11, rng.randint(0, 2**33)])) for _ in range(rng.randint(1, 4))]
    text = ".".join(parts)
    if rng.random() < 0.15:
        i = rng.randint(0, len(text))
        text = text[:i] + rng.choice(["-", "a", ".", " ", "+", "rc"]) + text[i:]
    return text


def near_version(rng: random.Random, version: str) -> str:
    """Another version, or nearly the same."""
    if rng.random() < 0.3:
        return random_version(rng)
    parts = version.split(".")
    i = rng.randrange(len(parts))
    parts[i:] = rng.choice([[], [str(rng.randint(0, 12))], parts[i:], [*parts[i:], "0"], [*parts[i:], "1"]])
    return ".".join(parts) or "0"


def random_interval(rng: random.Random) -> str:
    if rng.random() < 0.2:
        return rng.choice([i for i in INTERVALS if i is not None])
    if rng.random() < 0.3:
        date = "".join(f"{rng.randint(-1, 60)}{u}" for u in "YMWD" if rng.random() < 0.3)
        clock = "".join(f"{rng.randint(-1, 90)}{u}" for u in "HMS" if rng.random() < 0.4)
        return f"P{date}{'T' if clock else ''}{clock}"
    unit = rng.choice(["", "s", "sec", "ms", "msec", "us", "usec", "m", "min", "h", "hr", "S", "MS", "d", "sx", "u"])
    return (rng.choice(["", "", " ", "+", "-"]) + str(rng.choice([rng.randint(0, 99), rng.randint(0, 10**10)]))
            + rng.choice(["", "", ".5", "."]) + rng.choice(["", " "]) + unit)


NAMES = ["a", "b", "c", "%1", "x%4"]


def random_condition(rng: random.Random, depth: int, dates: list[dict[str, int]]) -> dict[str, Any]:
    """A condition; `dates` collects times near which one of them may change."""
    kind = rng.randrange(20)
    if kind < 5 and depth > 0:
        return rule(rng.choice(["and", "or", "or", None, rng.choice(COMBINE)]),
                    *(random_condition(rng, depth - 1, dates) for _ in range(rng.choice([0, 1, 2, 2, 3, 3, 4]))))
    if kind < 9:
        expr, near = random_expression(rng)
        if dates and rng.random() < 0.7:  # one that changes near the same time
            near = shifted(dates[0], rng.choice([0, 1, rng.randint(-9 * DAY, 9 * DAY)]), near["offset"])
            expr = rng.choice([expression("gt", write(near, "utc")), expression("lt", None, write(near, "spaced")),
                               expression("in_range", write(near, "utc"), None, {"days": str(rng.randint(0, 9))})])
        dates.append(near)
        return {"date_expression": expr}
    if kind < 16:
        source = rng.choice([None, None, "literal", "param", "meta"])
        value = rng.choice(["v", "w"]) if source in ("param", "meta") else random_value(rng)
        return attribute_condition(rng.choice(NAMES), rng.choice(COMPARISONS), value, rng.choice(TYPES), source)
    if kind < 18:
        agent = rng.choice(AGENTS)
        return {"rsc_expression": {k: v if rng.random() < 0.6 else None for k, v in agent.items()}}
    if kind < 19:
        return {"op_expression": {"name": rng.choice(["monitor", "start"]),
                                  "interval": rng.choice([None, "10s", "10000ms", random_interval(rng)])}}
    return {"other": rng.choice(["role", "Rule", "expressions"])}


def random_given(rng: random.Random, dates: list[dict[str, int]]) -> tuple[dict[str, Any], dict[str, int] | None]:
    """What rules are evaluated with, near a time at which they may change, and the time of the next change."""
    now = random_now(rng, rng.choice(dates) if dates else NOON)
    matched: dict[str, Any] = {}
    if rng.random() < 0.5:
        matched = {"id": ID, "submatches": [[0, 12], [4, 5], [11, 12], [-1, -1], [5, 6]]}
    given = rule_input(now=now, **dict[str, Any](rng.choice(AGENTS)), name=rng.choice([None, "monitor", "start"]),
                       interval=rng.choice([0, 10000, 20000]),
                       node={n: random_value(rng) for n in ("a", "b", "s", "x-", "xe") if rng.random() < 0.8},
                       params={n: random_value(rng) for n in ("v", "w") if rng.random() < 0.7},
                       meta={n: random_value(rng) for n in ("v", "w") if rng.random() < 0.7}, **matched)
    return given, random_now(rng, now) if rng.random() < 0.2 else None


def random_evaluation(rng: random.Random) -> dict[str, Any]:
    dates: list[dict[str, int]] = []
    rules = [rule(rng.choice(["and", "or", None]),
                  *(random_condition(rng, 2, dates) for _ in range(rng.choice([1, 2, 2, 3, 4]))))
             for _ in range(rng.choice([1, 1, 1, 2]))]
    given, held = random_given(rng, dates)
    return evaluate_request(rules, given, given["now"]["offset"], held)


def random_blocks(rng: random.Random) -> dict[str, Any]:
    """Up to six blocks; few scores, IDs and names, so that blocks meet."""
    dates: list[dict[str, int]] = []

    def score() -> str | None:
        return rng.choice([None, "0", "5", "-5", "INFINITY", str(rng.randint(-9, 9)),
                           str(rng.randint(-1100000, 1100000)), rng.choice(SCORES)])

    def pair() -> tuple[str | None, str | None]:
        if rng.random() < 0.1:
            return rng.choice(PAIRS)
        return rng.choice("pqr"), "#default" if rng.random() < 0.15 else str(rng.randint(0, 99))

    def one(i: int) -> dict[str, Any]:
        rules = [rule(rng.choice(["and", "or", None]),
                      *(random_condition(rng, 1, dates) for _ in range(rng.choice([1, 1, 2]))))
                 for _ in range(rng.choice([0, 0, 1, 1, 1, 2]))]
        return block(None if rng.random() < 0.05 else f"b{i if rng.random() < 0.9 else 0}", score(), rules,
                     *(pair() for _ in range(rng.choice([0, 1, 2, 2, 3]))),
                     element=rng.choice(["instance_attributes"] * 4 + ["meta_attributes"]))

    blocks = [one(i) for i in range(rng.randint(1, 6))]
    given, held = random_given(rng, dates)
    return blocks_request(
        blocks, given, first=rng.choice([None, "b0", f"b{rng.randint(0, 6)}"]), overwrite=rng.random() < 0.5,
        table={n: str(rng.randint(100, 199)) for n in "pqs" if rng.random() < 0.3},
        wanted=rng.choice([None, "instance_attributes", "instance_attributes", "meta_attributes"]),
        clock=given["now"]["offset"], held=held)


def random_submatches(rng: random.Random) -> dict[str, Any]:
    text = "".join(rng.choice(["%", "%1", "%2", "a", "%0", "7", "%9"]) for _ in range(rng.randint(0, 5)))
    ends = [[rng.randint(-1, len(ID)), rng.randint(-1, len(ID))] for _ in range(rng.randint(0, 4))]
    return {"text": text, "id": rng.choice([ID, ID, ID, None, ""]) if not ends else ID, "submatches": ends}


# pragma: no mutate end
def requests(seed: int, count: int) -> Iterator[dict[str, Any]]:
    """Every fixed case, then `count` random requests of each operation."""
    yield from edge_requests()
    yield from form_requests()
    yield from calendar_requests()
    for text in RANGE_TEXTS:
        yield {"op": "rule_range", "input": {"text": text}}
    for now in (*EDGES, END_OF_DAY[0]):
        for change in (None, *(shifted(now, s, o) for s in (-1, 0, 1, DAY) for o in (0, -18000)),
                       {**now, "seconds": DAY}):
            for by in RECHECKS:
                yield {"op": "rule_recheck", "input": {"now": now, "next": change, "recheck_by": by}}

    yield from attribute_requests()
    yield from resource_requests()
    yield from combined_requests()
    yield from block_requests()
    for text in SUBMATCH_TEXTS:
        for submatches in ([], SUBMATCHES[:1], SUBMATCHES):
            yield {"op": "rule_submatches", "input": {"text": text, "id": ID, "submatches": submatches}}
        yield {"op": "rule_submatches", "input": {"text": text, "id": None, "submatches": []}}
    for interval in INTERVALS:
        yield {"op": "rule_interval", "input": {"text": interval}}
    for a in VERSIONS:
        for b in VERSIONS:
            yield {"op": "rule_version", "input": {"a": a, "b": b}}

    rng = random.Random(seed)
    for _ in range(count):
        expr, near = random_expression(rng)
        now = random_now(rng, near)
        clock = now["offset"] if rng.random() < 0.8 else rng.choice(OFFSETS)
        held = random_now(rng, near) if rng.random() < 0.3 else None
        yield date_request(expr, now, clock, held)
        yield {"op": "rule_range", "input": {"text": random_range_text(rng, rng.choice([0, 5, 30, 2024, INT_MAX]))}}
        by = rng.choice([0, 0, rng.randint(0, INT_MAX)])
        yield {"op": "rule_recheck", "input": {"now": now, "next": random_now(rng, now), "recheck_by": by}}
        yield random_evaluation(rng)
        yield random_blocks(rng)
        yield {"op": "rule_submatches", "input": random_submatches(rng)}
        yield {"op": "rule_interval", "input": {"text": random_interval(rng)}}
        version = random_version(rng)
        yield {"op": "rule_version", "input": {"a": version, "b": near_version(rng, version)}}


def to_oracle(req: dict[str, Any]) -> str:
    """The harness line for a request (see difftest.scores.to_oracle)."""
    op, inp = req["op"], req["input"]

    def members(t: dict[str, int] | None) -> str:
        return "-" if t is None else "+ " + plain(t)

    def plain(t: dict[str, int]) -> str:
        return " ".join(str(v) for v in t.values())

    def element(e: dict[str, str | None] | None) -> str:
        return "-" if e is None else " ".join(["+", *map(encode_str, e.values())])

    def date(e: dict[str, Any]) -> str:
        attrs = " ".join(encode_str(e[k]) for k in ("operation", "start", "end"))
        return f'{attrs} {element(e["duration"])} {element(e["date_spec"])}'

    def condition(c: dict[str, Any]) -> str:
        (kind, e), = c.items()
        if kind == "rule":
            inner = e["conditions"]
            return " ".join(["R", encode_str(e["combine"]), str(len(inner)), *map(condition, inner)])
        if kind == "date_expression":
            return f"D {date(e)}"
        if kind == "other":
            return f"U {encode_str(e)}"
        letter, names = {"expression": ("A", ["attribute", "operation", "type", "value-source", "value"]),
                         "rsc_expression": ("S", ["class", "provider", "type"]),
                         "op_expression": ("O", ["name", "interval"])}[kind]
        return " ".join([letter, *(encode_str(e[k]) for k in names)])

    def table(t: dict[str, str]) -> str:
        return " ".join([str(len(t)), *(encode_str(x) for item in t.items() for x in item)])

    def pairs(submatches: list[list[int]]) -> str:
        return " ".join([str(len(submatches)), *(str(n) for pair in submatches for n in pair)])

    def situation(inp: dict[str, Any]) -> str:
        i = inp["input"]
        texts = " ".join(encode_str(i[k]) for k in ("class", "provider", "type", "name"))
        return " ".join([str(inp["clock"]), members(inp["next"]), plain(i["now"]), texts, str(i["interval"]),
                         table(i["node"]), table(i["params"]), table(i["meta"]), encode_str(i["id"]),
                         pairs(i["submatches"])])

    def one_block(b: dict[str, Any]) -> str:
        texts = " ".join(encode_str(b[k]) for k in ("element", "id", "score"))
        return " ".join([texts, str(len(b["rules"])), *map(condition, b["rules"]), str(len(b["pairs"])),
                         *(encode_str(x) for pair in b["pairs"] for x in pair)])

    if op == "rule_date":
        return f'date {inp["clock"]} {plain(inp["now"])} {members(inp["next"])} {date(inp["expression"])}'
    if op == "rule_evaluate":
        return " ".join(["evaluate", situation(inp), str(len(inp["rules"])), *map(condition, inp["rules"])])
    if op == "rule_blocks":
        return " ".join(["blocks", situation(inp), encode_str(inp["wanted"]), encode_str(inp["first"]),
                         str(int(inp["overwrite"])), table(inp["table"]), str(len(inp["blocks"])),
                         *map(one_block, inp["blocks"])])
    if op == "rule_submatches":
        return f'submatches {encode_str(inp["text"])} {encode_str(inp["id"])} {pairs(inp["submatches"])}'
    if op == "rule_interval":
        return f'interval {encode_str(inp["text"])}'
    if op == "rule_version":
        return f'version {encode_str(inp["a"])} {encode_str(inp["b"])}'
    if op == "rule_range":
        return f'range {encode_str(inp["text"])}'
    if op == "rule_recheck":
        return f'recheck {plain(inp["now"])} {members(inp["next"])} {inp["recheck_by"]}'
    raise ValueError(f"not an operation on rules: {op}")
