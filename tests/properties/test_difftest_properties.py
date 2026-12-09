# SPDX-License-Identifier: GPL-2.0-or-later
"""Properties of the differential-test driver (difftest/).

- The score requests are plain JSON: they read back unchanged, and the same seed gives the
  same requests.
- Every score request becomes one harness line with the fields the harness reads, and every
  string reaches the harness intact.
- compare() accounts for every request once, and splitting the requests does not change the
  totals.
"""

from __future__ import annotations

import json
from typing import Any

from hypothesis import given
from hypothesis import settings as hsettings
from hypothesis import strategies as st

from difftest import driver, scores

INTS = st.integers(-2**63, 2**63 - 1)
TEXT = st.none() | st.text(max_size=30)
HEALTH = st.fixed_dictionaries({"red": INTS, "yellow": INTS, "green": INTS})
REQUEST = st.one_of(
    st.builds(lambda a, b: {"op": "add_scores", "input": {"a": a, "b": b}}, INTS, INTS),
    st.builds(lambda a: {"op": "readable_score", "input": {"score": a}}, INTS),
    st.builds(lambda s, h: {"op": "char2score", "input": {"score": s, "health": h}}, TEXT, HEALTH),
    st.builds(lambda s, d, h: {"op": "parse_score", "input": {"score": s, "default": d, "health": h}},
              TEXT, INTS, HEALTH))
FIELDS = {"add_scores": 3, "readable_score": 2, "char2score": 5, "parse_score": 6}
ANSWER = st.one_of(st.builds(lambda v: {"ok": v}, st.integers(-5, 5) | st.text(max_size=3)),
                   st.just({"unsupported": "x"}), st.just({"error": "x"}), st.none())


@hsettings(max_examples=20)
@given(st.integers(0, 2**32), st.integers(0, 30))
def test_requests_are_json_and_repeatable(seed: int, count: int) -> None:
    reqs = list(scores.requests(seed, count))
    assert json.loads(json.dumps(reqs)) == reqs
    assert list(scores.requests(seed, count)) == reqs
    assert all(r["op"] in FIELDS for r in reqs)


@given(REQUEST)
def test_one_line_per_request(req: dict[str, Any]) -> None:
    line = scores.to_oracle(req)
    assert "\n" not in line
    fields = line.split(" ")
    assert len(fields) == FIELDS[req["op"]], line
    if "score" in req["input"] and not isinstance(req["input"]["score"], int):
        s = req["input"]["score"]
        back = None if fields[1] == "null" else bytes.fromhex(fields[1][1:]).decode()
        assert back == s


@given(st.lists(st.tuples(REQUEST, ANSWER, ANSWER), max_size=12), st.integers(0, 12))
def test_compare_accounts_for_every_request(rows: list[tuple[dict[str, Any], object, object]], cut: int) -> None:
    reqs = [r for r, _, _ in rows]
    model = [m for _, m, _ in rows]
    oracle = [o for _, _, o in rows]
    whole = driver.compare(reqs, model, oracle)
    assert whole.agree + whole.skipped + len(whole.disagreements) == len(rows)
    assert sum(sum(t.values()) for t in whole.by_op.values()) == len(rows)
    parts = driver.compare(reqs[:cut], model[:cut], oracle[:cut])
    parts.add(driver.compare(reqs[cut:], model[cut:], oracle[cut:]))
    assert (parts.agree, parts.skipped, parts.disagreements, parts.by_op) == \
        (whole.agree, whole.skipped, whole.disagreements, whole.by_op)
    same = driver.compare(reqs, model, model)
    assert len(same.disagreements) == sum(
        1 for m in model if not (isinstance(m, dict) and set(m) <= {"ok", "unsupported"}))
