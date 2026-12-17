# SPDX-License-Identifier: GPL-2.0-or-later
"""Requests for score arithmetic (lib/common/scores.c) and their oracle lines.

The oracle is oracle/harness/scores.c; see its header for the line format.
"""

from __future__ import annotations

import random
from collections.abc import Iterator
from typing import Any

INF = 1000000
INT_MIN = -(2**31)
INT_MAX = 2**31 - 1

# Integers around every bound the code compares against.
BOUNDARY_INTS = sorted(
    {0, 1, -1, 2, -2, 10, -10, 999999, -999999, INF, -INF, INF + 1, -INF - 1, 2 * INF, -2 * INF,
     2**30, -(2**30), INT_MIN, INT_MIN + 1, INT_MAX, INT_MAX - 1}
)

# Inputs of upstream's unit tests (lib/common/tests/scores/char2score_test.c and
# pcmk_parse_score_test.c @ Pacemaker-2.1.11).
UPSTREAM_STRINGS = [
    "PQRST", "3.141592", "0xf00d", "-INFINITY", "INFINITY", "+INFINITY", "red", "green",
    "yellow", "ReD", "GrEeN", "yElLoW", "100000000", "-100000000", "1234", "-1234",
    "1000000", "-1000000", "999999", "-999999", "", "  ", "abc", "-", "+",
]

# Hand-written strings around the edges of strtoll and the named scores.
EDGE_STRINGS = [
    " 7", "\t\n\v\f\r-7", "+7", "+-5", "-+5", "--5", "- 5", "7abc", "7 8", "0", "-0", "+0",
    "000000123", "-000001000001", "infinity", "Infinity", "INFINITY ", " INFINITY", "-infinity",
    "+-INFINITY", "INF", "RED", "red ", " red", "redd", "gre", "YELLOW", "Green",
    "9223372036854775807", "9223372036854775808", "-9223372036854775808",
    "-9223372036854775809", "99999999999999999999999999", "-99999999999999999999999999",
    "  -99999999999999999999999999", "  +99999999999999999999999999", "1e6", "0x10", "١٢٣",
    "é", "1\u0000", "2147483647", "2147483648", "-2147483649",
]

WORDS = ["INFINITY", "+INFINITY", "-INFINITY", "red", "yellow", "green"]
SPACES = " \t\n\v\f\r"


# The random inputs are not mutated (pyproject.toml, [tool.mutmut]): most mutants change a
# weight or a range, which gives another valid sequence of requests that no test can call
# wrong. What matters of these functions, that every kind of input occurs, is checked by
# test_random_requests_reach_the_kinds_of_input (tests/scripts/test_difftest.py).
# pragma: no mutate start
def health(rng: random.Random) -> dict[str, Any]:
    def pick() -> int:
        return rng.choice([0, 0, rng.choice(BOUNDARY_INTS), rng.randint(-INF, INF)])

    return {"red": pick(), "yellow": pick(), "green": pick()}


def random_int(rng: random.Random) -> int:
    kind = rng.randrange(4)
    if kind == 0:
        return rng.choice(BOUNDARY_INTS)
    if kind == 1:
        return rng.choice(BOUNDARY_INTS) + rng.randint(-3, 3)  # beyond C int near INT_MIN/MAX
    if kind == 2:
        return rng.randint(-2 * INF, 2 * INF)
    return rng.randint(INT_MIN, INT_MAX)


def random_case(rng: random.Random, word: str) -> str:
    return "".join(c.upper() if rng.random() < 0.5 else c.lower() for c in word)


def random_string(rng: random.Random) -> str:
    kind = rng.randrange(5)
    if kind == 0:
        w = rng.choice(WORDS)
        return random_case(rng, w) if rng.random() < 0.5 else w
    if kind == 1:
        return "".join(rng.choice(SPACES + "+-0123456789aI ") for _ in range(rng.randint(0, 8)))
    if kind == 2:
        return "".join(chr(rng.randint(1, 127)) for _ in range(rng.randint(0, 6)))
    prefix = "".join(rng.choice(SPACES) for _ in range(rng.choice([0, 0, 1, 3])))
    sign = rng.choice(["", "", "-", "+"])
    digits = "".join(rng.choice("0123456789") for _ in range(rng.randint(1, 25 if kind == 3 else 7)))
    suffix = rng.choice(["", "", "", "x", " ", ".5", "e3", "INFINITY"])
    return prefix + sign + digits + suffix


# pragma: no mutate end
def requests(seed: int, count: int) -> Iterator[dict[str, Any]]:
    """Every boundary case, then `count` random requests of each operation."""
    strings: list[Any] = [None] + UPSTREAM_STRINGS + EDGE_STRINGS
    for a in BOUNDARY_INTS:
        yield {"op": "readable_score", "input": {"score": a}}
        for b in BOUNDARY_INTS:
            yield {"op": "add_scores", "input": {"a": a, "b": b}}
    colours = {"red": 10, "yellow": 20, "green": -30}
    for s in strings:
        yield {"op": "char2score", "input": {"score": s}}
        yield {"op": "char2score", "input": {"score": s, "health": colours}}
        for d in (0, 5, INF + 1, -INF - 1, INT_MIN):
            yield {"op": "parse_score", "input": {"score": s, "default": d, "health": colours}}

    rng = random.Random(seed)
    for _ in range(count):
        yield {"op": "add_scores", "input": {"a": random_int(rng), "b": random_int(rng)}}
        yield {"op": "readable_score", "input": {"score": random_int(rng)}}
        s = random_string(rng)
        yield {"op": "char2score", "input": {"score": s, "health": health(rng)}}
        yield {"op": "parse_score",
               "input": {"score": s, "default": random_int(rng), "health": health(rng)}}


def encode_str(s: str | None) -> str:
    """A string argument of the harness: `null` or `x` and the hex of its UTF-8 bytes."""
    if s is None:
        return "null"
    return "x" + s.encode("utf-8").hex()


def to_oracle(req: dict[str, Any]) -> str:
    """The harness line for a request. The driver asks only for requests pcmk-model does not
    answer `unsupported`; one it answers with an error still gets a line (the harness may
    answer it with an error too), and counts as a disagreement."""
    op, inp = req["op"], req["input"]
    h = inp.get("health", {})
    if not isinstance(h, dict):
        h = {}  # pcmk-model answers error, which is a disagreement whatever the harness says
    colours = f'{h.get("red", 0)} {h.get("yellow", 0)} {h.get("green", 0)}'
    if op == "add_scores":
        return f'add {inp["a"]} {inp["b"]}'
    if op == "readable_score":
        return f'readable {inp["score"]}'
    if op == "char2score":
        return f'char2score {encode_str(inp["score"])} {colours}'
    if op == "parse_score":
        return f'parse {encode_str(inp["score"])} {inp["default"]} {colours}'
    raise ValueError(f"not a score operation: {op}")
