# SPDX-License-Identifier: GPL-2.0-or-later
"""Requests for dates and times (lib/common/iso8601.c) and their oracle lines.

The oracle is oracle/harness/dates.c; see its header for the line format. The operations are those
of PcmkVerif/Cli/Date.lean.
"""

from __future__ import annotations

import calendar
import itertools
import random
from collections.abc import Iterator
from typing import Any

from difftest.scores import INT_MAX, INT_MIN, encode_str

DAY = 86400
UNITS = {"years": 1, "months": 1, "weeks": 7, "days": 1, "hours": 3600, "minutes": 60, "seconds": 1}

# Distances from UTC, in seconds: whole hours, parts of an hour on either side, and the ends.
OFFSETS = [0, 3600, -3600, 9 * 3600, -5 * 3600, 20700, -12600, -34200, -1800, 1800, 45, -3645,
           DAY - 60, 60 - DAY, DAY - 1, 1 - DAY]

# Years around the rules of leap years, those whose ISO weeks are unusual, and the ends of the range.
YEARS = [1, 2, 4, 100, 400, 1583, 1900, 1970, 2000, 2004, 2009, 2010, 2015, 2020, 2023, 2024, 2025,
         2026, 2100, 9998, 9999]
DAYS = [1, 2, 3, 31, 32, 58, 59, 60, 61, 181, 363, 364, 365, 366]
SECONDS = [0, 1, 43200, DAY - 1, DAY]
AMOUNTS = [0, 1, -1, 2, 11, 12, 13, -12, -13, 59, 60, 365, 366, -365, -366, 1461, DAY - 1, DAY, DAY + 1,
           1 - DAY, -DAY, 2 * DAY, 1000000, 1000001, 306783378, 306783379, INT_MAX, INT_MIN, INT_MIN + 1]

# Some date/times of upstream's unit tests and of cts/cts-cli.in @ Pacemaker-2.1.11.
UPSTREAM_TEXTS = [
    "2024-01-01 00:30:00 +01:00", "2024-12-31 01:40:50 +02:00", "2024-01-01 15:00:00", "01-01-01 00:00:00 +00:00",
    "2014-01-01 00:30:00Z", "2020-02-29 00:00:00Z",
    "20191201T131211 -05:00", "2019-12-31 24:00:00Z", "2009-W53-7 00:00:00Z", "epoch", "20090131T000000Z",
    "2009-03-31 01:00:00 +01:00", "2038-01-01 00:00:00Z", "2005-040", "2005-040/2005-043", "20180101",
    "2005-001", "2005-03-01",
    *(f"20{y:02}-W01-{d} 00Z" for y in range(6, 41) for d in (1, 7)),
]

# Hand-written texts: the forms of ISO 8601, and what a lenient reader makes of others.
EDGE_TEXTS = [
    "", " ", "-", "2024", "2024-", "2024-03", "202403", "2024060", "2024-060", "2024-366", "2023-366", "2024-000",
    "2024-02-30", "2023-02-29", "2024-13-01", "2024-00-10", "2024-01-00", "0000-01-01", "0-1-1", "1-1-1", "99999-12-31",
    "-2024-01-01", "+2024-01-01", "2024--1-01", "2024-+1-+1", "2024- 1- 1", " 2024-01-01", " 2024-01-01 10:00:00",
    "2024/01/01", "2024-01-01Z", "2024-01-01+09:00", "2024-01-01x", "2024-01-01 x", "2024-01-01T", "2024-01-01 ",
    "2024-01-01T00:00:00Z", "2024-01-01T00:00:00+09:00", "2024-01-01T00:00:00-03:30", "2024-01-01T00:00:00 +09:00",
    "2024-01-01T00:00:00 -03:30", "2024-01-01T00:00:00 0900", "2024-01-01T00:00:00 +9", "2024-01-01T00:00:00 +",
    "2024-01-01T00:00:00 +x", "2024-01-01T00:00:00 x", "2024-01-01T00:00:00 ", "2024-01-01T00:00:00 +24:00",
    "2024-01-01T00:00:00 +25:00", "2024-01-01T00:00:00 +01:60", "2024-01-01T00:00:00 Z", "2024-01-01T00:00:00xZ",
    "2024-01-01T00:00:00+09:00 Z", "2024-01-01t00:00:00Z", "2024-01-01T00:00:00z", "2024-01-01T24:00:00",
    "2024-12-31T24:00:00Z", "2023-12-31 24:00 +01:00", "2024-01-01T24:00:01", "2024-01-01T23:60:00",
    "2024-01-01T23:59:60", "2024-01-01T12", "2024-01-01T1230", "2024-01-01T123045", "2024-01-01T1", "2024-01-01T123",
    "2024-01-01T12:3:4", "2024-01-01T-1:00", "2024-01-01T+1:00", "2024-01-01T+12", "2024-01-01T-0",
    "2024-01-01T12:-0:00",
    "2024-01-01T 10:00", "2024-01-01T10:00:00.5", "2024-01-01T10:00:00,5Z", "2024-01-01  10:00:00",
    "2024-W01-1", "2024W011", "2024-W01", "2024-W00-1", "2024-W53-1", "2020-W53-5", "2020-W53-7T12:00:00Z",
    "2024-W01-0", "2024-W01-8", "0000-W01-1", "0001-W01-1", "0000-W52-7", "-5-W10-1", "9999-W52-7", "2021-W52-7",
    "2024-W-1-1", "2024-w01-1", "EPOCH", "Epoch/2024-01-01", "epoch x", "epochs", "epoc", "T10:00", "10:00",
    "2024-01-01T00:00:00 \t+09:00", "2024-01-01T00:00:00 \x0b\x0c\r\n-09:00", "2024-01-01T00:00:00\t+09:00",
    "2024-01-01\t10:00:00", "2147483647-01-01 00:00:00 +00:00", "2147483646-365", "2147483647-365",
    "4294967297-01-01", "99999999999-01-01", "2024-01-01T00:00:00 +é",
]

DURATION_TEXTS = [
    "", "P", "P ", "P/", "P1Y", "P1M", "P1W", "P1D", "PT1H", "PT1M", "PT1S", "P2Y5MT6M", "P1Y2M3W4DT5H6M7S",
    "P-1H", "P-1M", "P+1D", "P:1D", "P--1D", "P1", "P1X", "PY", "P0D", "PT0S", "PT", "PTT1S", "P1DT", "P1Y1Y", "P1M2M",
    "P1D1D", "P1W1D", "PT1M1M", "P1S", "P1H", "P1.5D", "P.5D", "P1,5D", "p1D", "1D", " P1D", "P1D ", "P1D x",
    "P1D/2024", "P1D\tx", "P1D\x0bx", "P1D\nx",
    "P 1D", "P1D1", "P2147483647D", "P2147483648D", "P2147483647D1D", "P-2147483647D", "P-2147483647D-2D",
    "P2147483647Y", "P306783378W", "P306783379W", "PT596523H", "PT596524H", "PT35791394M", "PT35791395M",
    "PT2147483647S1S", "P12345678901D", "P0000000001D", "P00000000001D", "P2024-01-01", "P1y", "P1Dé",
]


def time(year: int, day: int, seconds: int, offset: int) -> dict[str, int]:
    return {"year": year, "day": day, "seconds": seconds, "offset": offset}


def duration(years: int, months: int, days: int, seconds: int) -> dict[str, int]:
    return {"years": years, "months": months, "days": days, "seconds": seconds}


def many_years(days: int) -> bool:
    """Whether so many days take the C code, which goes year by year, a good part of a second."""
    return abs(days) > 10**8


def boundary_times() -> Iterator[dict[str, int]]:
    """Every boundary year, day and time of day; the offsets take turns."""
    offsets = itertools.cycle(OFFSETS)
    for year, day, seconds in itertools.product(YEARS, DAYS, SECONDS):
        yield time(year, day, seconds, next(offsets))


# The random inputs are not mutated: see the same mark in difftest/scores.py. What matters of them
# is checked by test_random_requests_reach_the_kinds_of_input (tests/scripts/test_difftest_dates.py).
# pragma: no mutate start
def random_time(rng: random.Random) -> dict[str, int]:
    year = rng.choice(YEARS) if rng.random() < 0.3 else rng.randint(1, 9999)
    last = 365 + calendar.isleap(year)
    day = min(rng.choice(DAYS), last) if rng.random() < 0.3 else rng.randint(1, last)
    seconds = rng.choice(SECONDS) if rng.random() < 0.3 else rng.randint(0, DAY)
    kind = rng.randrange(4)
    if kind == 0:
        offset = rng.choice([1, -1]) * (DAY - seconds) % DAY * rng.choice([1, -1])  # to midnight UTC
    elif kind == 1:
        offset = rng.randint(1 - DAY, DAY - 1)
    else:
        offset = rng.choice(OFFSETS)
    return time(year, day, seconds, offset)


def nearby(rng: random.Random, t: dict[str, int]) -> dict[str, int]:
    """A time close to another or naming the same instant in another time zone, as far as the day
    and the year allow."""
    offset = rng.choice(OFFSETS)
    seconds = t["seconds"] - t["offset"] + offset + rng.choice([0, 0, 1, -1])
    day = t["day"] + seconds // DAY
    return time(t["year"], min(max(day, 1), 365), seconds % DAY, offset)


def random_amount(rng: random.Random, unit: str) -> int:
    kind = rng.randrange(4)
    if kind == 0:
        return rng.choice(AMOUNTS[:17]) * rng.choice([1, -1])
    if kind == 1:
        return rng.randint(-2000, 2000)
    days = {"years": 366, "months": 31, "weeks": 7, "days": 1}.get(unit, 1 / DAY * UNITS[unit])
    most = min(4000000 / days, INT_MAX)  # some 10,000 years, so that the loops over years stay short
    return rng.randint(-int(most), int(most))


def random_text(rng: random.Random) -> str:
    year = rng.choice(YEARS) if rng.random() < 0.3 else rng.randint(1, 9999)
    date = rng.choice([
        f"{year:04}-{rng.randint(1, 12):02}-{rng.randint(1, 31):02}",
        f"{year:04}{rng.randint(1, 12):02}{rng.randint(1, 31):02}",
        f"{year:04}-{rng.randint(1, 366):03}",
        f"{year:04}-W{rng.randint(1, 53):02}-{rng.randint(1, 7)}",
    ])
    h, m, s = rng.randint(0, 24), rng.choice([0, rng.randint(0, 60)]), rng.choice([0, rng.randint(0, 60)])
    clock = rng.choice([f"{h:02}:{m:02}:{s:02}", f"{h:02}{m:02}{s:02}", f"{h:02}:{m:02}", f"{h:02}"])
    zone = rng.choice(["", "Z", " Z", "+", "-", " +", " -"])
    if zone[-1:] in ("+", "-"):
        zone += rng.choice([f"{rng.randint(0, 24):02}:{rng.randint(0, 60):02}", f"{rng.randint(0, 14):02}"])
    text = rng.choice(["", date, *[date + sep + clock + zone for sep in ("T", "T", " ")]])
    if rng.random() < 0.25:  # a slip of the pen
        i = rng.randint(0, len(text))
        text = text[:i] + rng.choice([*"0123456789-+:TWZ /x\t", ""]) + text[i + rng.randrange(2):]
    return text


def random_duration_text(rng: random.Random) -> str:
    def parts(units: str) -> str:
        return "".join(
            rng.choice(["", "", "-", "+"])
            + str(rng.choice([rng.randint(0, 99), rng.randint(0, INT_MAX + 9)]))
            + rng.choice(units) for _ in range(rng.randint(0, 3)))

    text = "P" + parts("YMWD") + rng.choice(["", "T" + parts("HMS")])
    if rng.random() < 0.2:
        i = rng.randint(0, len(text))
        text = text[:i] + rng.choice([*"0123456789-+:PTYx /.", ""]) + text[i + rng.randrange(2):]
    return text


def random_duration(rng: random.Random) -> dict[str, int]:
    def some(unit: str) -> int:
        return random_amount(rng, unit) if rng.random() < 0.6 else 0

    return duration(some("years"), some("months"), some("days"), some("seconds"))


# pragma: no mutate end
def requests(seed: int, count: int) -> Iterator[dict[str, Any]]:
    """Every boundary case, then `count` random requests of each operation."""
    for text in UPSTREAM_TEXTS + EDGE_TEXTS:
        for clock in OFFSETS:
            yield {"op": "date_parse", "input": {"text": text, "clock": clock}}
    for text in DURATION_TEXTS:
        yield {"op": "date_duration", "input": {"text": text}}
    for t in boundary_times():
        yield {"op": "date_seconds", "input": {"time": t}}
        yield {"op": "date_calendar", "input": {"time": t}}
    times = [time(y, d, s, o) for y, d in ((1, 1), (2023, 365), (2024, 60), (2024, 61), (2024, 366), (9999, 365))
             for s in (0, DAY - 1, DAY) for o in (0, 3600, -3600)]
    for t in times:
        ends = t in (times[0], times[-1])  # the only ones to which amounts of millions of years are added
        for unit, n in itertools.product(UNITS, AMOUNTS):
            if unit in ("days", "weeks") and many_years(n * UNITS[unit]) and not ends:
                continue
            yield {"op": "date_add", "input": {"time": t, "unit": unit, "amount": n}}
        for n in (0, 1, -1, 13, INT_MAX, INT_MIN):
            for d in (duration(n, 0, 0, 0), duration(0, n, 0, 0), duration(0, 0, n, 0), duration(0, 0, 0, n),
                      duration(1, n, 0, 0), duration(0, 1, n, n)):
                if many_years(d["days"]) and not ends:
                    continue
                yield {"op": "date_add_duration", "input": {"time": t, "duration": d}}
                yield {"op": "date_subtract_duration", "input": {"time": t, "duration": d}}
        for n in (1, 366, -1) if ends else ():  # days around the last year that a C int holds
            for op in ("date_add_duration", "date_subtract_duration"):
                yield {"op": op, "input": {"time": t, "duration": duration(INT_MAX, 0, n, 0)}}
        for u in times:
            yield {"op": "date_compare", "input": {"a": t, "b": u}}

    rng = random.Random(seed)
    for _ in range(count):
        t = random_time(rng)
        unit = rng.choice(list(UNITS))
        yield {"op": "date_parse", "input": {"text": random_text(rng), "clock": rng.choice(OFFSETS)}}
        yield {"op": "date_duration", "input": {"text": random_duration_text(rng)}}
        yield {"op": "date_add", "input": {"time": t, "unit": unit, "amount": random_amount(rng, unit)}}
        d = random_duration(rng)
        yield {"op": "date_add_duration", "input": {"time": t, "duration": d}}
        yield {"op": "date_subtract_duration", "input": {"time": t, "duration": d}}
        other = nearby(rng, t) if rng.random() < 0.7 else random_time(rng)
        yield {"op": "date_compare", "input": {"a": t, "b": other}}
        yield {"op": "date_seconds", "input": {"time": t}}
        yield {"op": "date_calendar", "input": {"time": t}}


def to_oracle(req: dict[str, Any]) -> str:
    """The harness line for a request (see difftest.scores.to_oracle)."""
    op, inp = req["op"], req["input"]

    def members(key: str) -> str:
        return " ".join(str(v) for v in inp[key].values())

    if op == "date_parse":
        return f'parse {inp["clock"]} {encode_str(inp["text"])}'
    if op == "date_duration":
        return f'duration {encode_str(inp["text"])}'
    if op == "date_add":
        return f'add {inp["unit"]} {inp["amount"]} {members("time")}'
    if op == "date_add_duration":
        return f'plus {members("time")} {members("duration")}'
    if op == "date_subtract_duration":
        return f'minus {members("time")} {members("duration")}'
    if op == "date_compare":
        return f'compare {members("a")} {members("b")}'
    if op == "date_seconds":
        return f'seconds {members("time")}'
    if op == "date_calendar":
        return f'calendar {members("time")}'
    raise ValueError(f"not an operation on dates: {op}")
