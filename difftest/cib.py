# SPDX-License-Identifier: GPL-2.0-or-later
"""Requests for the CIB versions (lib/cib/cib_ops.c:cib_process_replace and
lib/common/patchset.c:xml_apply_patchset) and their oracle lines.

The oracle is oracle/harness/cib.c; see its header for the line format.
"""

from __future__ import annotations

import itertools
import random
from collections.abc import Iterator
from typing import Any

from difftest.scores import encode_str

INT_MIN = -(2**31)
INT_MAX = 2**31 - 1

FIELDS = ("admin_epoch", "epoch", "num_updates")

# Attribute values around what crm_element_value_int reads: the bounds of int and long long,
# negative values, and strings that are not (only) a decimal integer.
EDGE_VALUES: list[str | None] = [
    None, "0", "1", "-1", "2", "-2", str(INT_MAX), str(INT_MAX - 1), str(INT_MIN),
    str(INT_MIN + 1), str(INT_MAX + 1), str(INT_MIN - 1), "9223372036854775807",
    "9223372036854775808", "-9223372036854775809", "", " ", "abc", "-", "+", " 5", "\t7",
    "+3", "007", "5x", "5 ", "1e3", "0x10", "3.9",
]

# Formats of a patchset: absent (read as 1), the two known ones, and what reads otherwise.
FORMATS: list[str | None] = [None, "1", "2", "0", "3", "-1", "x", "", " 2", "2x", "01", "1 "]


def version(a: str | None, e: str | None, n: str | None) -> dict[str, Any]:
    return {"admin_epoch": a, "epoch": e, "num_updates": n}


# The hand-written patchsets: current versions (plain, absent, negative and invalid, just
# below the overflow and at it), and versions of deletions and additions around (1, 1, 1)
# (one field lower or higher, one field absent), one of additions lexicographically lower
# than its deletions but with a greater num_updates.
PATCH_CURRENT = [version("1", "1", "1"), version(None, None, None), version("-5", "x", "-1"),
                 version("0", "0", str(INT_MAX - 1)), version("0", "0", str(INT_MAX))]
PATCH_REMOVED = [version("1", "1", "0"), version("1", "1", "2"), version("0", "1", "1"),
                 version("1", "2", "1"), version("1", None, "1")]
PATCH_ADDED = [version("1", "1", "2"), version("1", "0", "9")]


# The random inputs are not mutated (pyproject.toml, [tool.mutmut]), for the reason given
# in difftest/scores.py; test_cib_random_requests_reach_the_kinds_of_input
# (tests/scripts/test_difftest.py) checks that every kind of input occurs.
# pragma: no mutate start
def small(rng: random.Random) -> str:
    return str(rng.randint(0, 3))


def value(rng: random.Random) -> str | None:
    kind = rng.randrange(6)
    if kind <= 2:
        return small(rng)
    if kind == 3:
        return rng.choice(EDGE_VALUES)
    if kind == 4:
        return str(rng.randint(0, 10**6))
    return str(rng.randint(INT_MIN, INT_MAX))


def random_version(rng: random.Random) -> dict[str, Any]:
    return version(value(rng), value(rng), value(rng))


def near(rng: random.Random, v: dict[str, Any]) -> dict[str, Any]:
    """A version that differs from `v` in one field, often by one: the cases where the
    order of the comparisons matters."""
    w = dict(v)
    f = rng.choice(FIELDS)
    old = w[f]
    if old is not None and old.lstrip("-").isdigit() and rng.randrange(3):
        w[f] = str(int(old) + rng.choice([-1, 1]))
    else:
        w[f] = value(rng)
    return w


def related(rng: random.Random, v: dict[str, Any]) -> dict[str, Any]:
    kind = rng.randrange(4)
    if kind == 0:
        return dict(v)
    if kind == 1:
        return random_version(rng)
    return near(rng, v)


def element(rng: random.Random, current: dict[str, Any]) -> dict[str, Any] | None:
    return None if rng.randrange(4) == 0 else related(rng, current)


def random_patch(rng: random.Random) -> dict[str, Any]:
    current = random_version(rng)
    fmt = rng.choice(["1", "2", "2", rng.choice(FORMATS)])
    return {"current": current, "format": fmt, "removed": element(rng, current),
            "added": element(rng, current), "in_cib": rng.random() < 0.5}


# pragma: no mutate end
def requests(seed: int, count: int) -> Iterator[dict[str, Any]]:
    """Every boundary case, then `count` random requests of each operation."""
    grid = [version(*(str(x) for x in t)) for t in itertools.product(range(3), repeat=3)]
    for a in grid:
        for b in grid:
            yield {"op": "cib_replace", "input": {"existing": a, "replacement": b}}
    base = version("1", "1", "1")
    for f in FIELDS:
        for s in EDGE_VALUES:
            w = {**base, f: s}
            yield {"op": "cib_replace", "input": {"existing": base, "replacement": w}}
            yield {"op": "cib_replace", "input": {"existing": w, "replacement": base}}
    for current in PATCH_CURRENT:
        for fmt in FORMATS:
            for removed in (None, current, *PATCH_REMOVED):
                for added in (None, current, *PATCH_ADDED):
                    for in_cib in (False, True):
                        yield {"op": "cib_apply_patchset",
                               "input": {"current": current, "format": fmt, "removed": removed,
                                         "added": added, "in_cib": in_cib}}

    rng = random.Random(seed)
    for _ in range(count):
        a = random_version(rng)
        yield {"op": "cib_replace", "input": {"existing": a, "replacement": related(rng, a)}}
        yield {"op": "cib_apply_patchset", "input": random_patch(rng)}


def encode_version(v: Any) -> str:
    """The three tokens of a version; anything that is not an object reads as absent
    attributes (pcmk-model answers error for it, which is a disagreement anyway)."""
    if not isinstance(v, dict):
        v = {}
    return " ".join(encode_str(v.get(f)) for f in FIELDS)


def to_oracle(req: dict[str, Any]) -> str:
    """The harness line for a request (see difftest/scores.py: to_oracle)."""
    op, inp = req["op"], req["input"]
    if op == "cib_replace":
        return f'replace {encode_version(inp.get("existing"))} {encode_version(inp.get("replacement"))}'
    if op == "cib_apply_patchset":
        removed, added = inp.get("removed"), inp.get("added")
        return " ".join([
            "patch", encode_version(inp.get("current")), encode_str(inp.get("format")),
            "1" if inp.get("in_cib") is True else "0",
            "0" if removed is None else "1", encode_version(removed),
            "0" if added is None else "1", encode_version(added),
        ])
    raise ValueError(f"not a CIB operation: {op}")
