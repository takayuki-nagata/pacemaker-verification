# SPDX-License-Identifier: GPL-2.0-or-later
"""Properties of the inventory (scripts/inventory/).

- A record of any shape never makes the check raise: replacing any one value of a finding,
  an area, the fault vocabulary, a campaign or a corpus line of a valid inventory with any
  JSON value makes the check return, and the report of a valid inventory works.
- Each value of each record replaced by a value of another type is reported (the few
  values the schema leaves open are listed).
- The schema's validation is total: any JSON value gets a list of problems for every kind of
  record.
- A marker that states a value other than the record's is always reported.
- What write_finding writes, parse_finding reads back unchanged.
"""

from __future__ import annotations

import copy
import json
import tempfile
from pathlib import Path
from typing import Any

from hypothesis import given
from hypothesis import settings as hsettings
from hypothesis import strategies as st

from scripts import inventory
from scripts.inventory.records import parse_finding, write_finding
from scripts.inventory.schema import problems
from tests.scripts.test_inventory import Fixture

# small numbers, also as floats (JSON Schema counts 1.0 as an integer), are what records hold
SMALL = st.integers(-2, 300)
JSON = st.recursive(
    st.none() | st.booleans() | SMALL | SMALL.map(float) | st.integers(-2**63, 2**63)
    | st.floats(allow_nan=False, allow_infinity=False) | st.text(max_size=12),
    lambda c: st.lists(c, max_size=3) | st.dictionaries(st.text(max_size=8), c, max_size=3),
    max_leaves=8)
KINDS = ("finding", "area", "faults", "campaign", "corpus_entry")


def records(fx: Fixture) -> list[tuple[str, Any]]:
    """(name, record) of every record of the fixture, to change in place."""
    return [*((f"finding {k}", v) for k, v in fx.findings.items()),
            *((f"area {k}", v) for k, v in fx.areas.items()),
            ("faults", fx.faults),
            *((f"campaign {k}", v) for k, v in fx.campaigns.items()),
            ("corpus", fx.corpus)]


def replace_some_value(record: Any, data: st.DataObject) -> None:
    """Walk down from the record to some value and replace it with any JSON value."""
    node = record
    while True:
        keys = list(node) if isinstance(node, dict) else list(range(len(node)))
        if not keys:
            return
        key = data.draw(st.sampled_from(keys), label="key")
        child = node[key]
        if not isinstance(child, (dict, list)) or not child or data.draw(st.booleans(), label="stop here"):
            node[key] = data.draw(JSON, label="new value")
            return
        node = child


@hsettings(max_examples=150)
@given(st.data())
def test_any_value_never_raises(data: st.DataObject) -> None:
    with tempfile.TemporaryDirectory() as d:
        fx = Fixture(Path(d))
        fx.campaigns["C-0004"] = copy.deepcopy(fx.campaigns["C-0001"]) | {"id": "C-0004"}
        fx.docs["a.md"] = '<!-- inv {"C-0001": {"result.compared": 12}} -->\n'
        _, record = data.draw(st.sampled_from(records(fx)), label="record")
        replace_some_value(record, data)
        inv = fx.check()  # returns, whatever the change
        if not inv.errors:
            inventory.report(inv)


def other_type(value: Any) -> Any:
    """A value like `value` but of another JSON type: 3 -> 3.0, "x" -> None, [..] -> {}."""
    if isinstance(value, bool):
        return int(value)
    if isinstance(value, int):
        return float(value)
    if isinstance(value, float):
        return str(value)
    if isinstance(value, str):
        return None
    if isinstance(value, list):
        return {}
    if isinstance(value, dict):
        return []
    return "x"


def paths(node: Any, prefix: tuple[Any, ...] = ()) -> list[tuple[Any, ...]]:
    """The path of every value below `node`."""
    keys = list(node) if isinstance(node, dict) else list(range(len(node))) if isinstance(node, list) else []
    return [p for k in keys for p in [(*prefix, k), *paths(node[k], (*prefix, k))]]


# values the schema leaves open: a corpus line's request is what the subsystem's driver reads
OPEN = {("corpus", (0, "request")), ("corpus", (0, "request", "op"))}


def test_every_value_of_another_type_is_reported() -> None:
    """Deterministic and exhaustive where the random walk above is not: each value of each
    record, one at a time, replaced by one of another type, is reported, and never raises."""
    with tempfile.TemporaryDirectory() as d:
        fx = Fixture(Path(d))
        fx.findings["F-0001"]["evidence"].append(
            {"type": "upstream", "path": "lib/common/scores.c", "function": "pcmk__add_scores",
             "lines": [1, 6], "excerpt": "int result = a + b;"})
        for name, record in records(fx):
            for path in paths(record):
                parent = record
                for k in path[:-1]:
                    parent = parent[k]
                old = parent[path[-1]]
                parent[path[-1]] = other_type(old)
                where = f"{name} {list(path)} = {parent[path[-1]]!r}"
                try:
                    errors = fx.check().errors
                except Exception as e:  # noqa: BLE001 -- the failure names the path
                    raise AssertionError(f"{where}: {e!r}") from e
                finally:
                    parent[path[-1]] = old
                assert errors or (name, path) in OPEN, f"{where}: not reported"


@given(JSON)
def test_validation_is_total(value: Any) -> None:
    for kind in KINDS:
        assert isinstance(problems(kind, value), list)


def near(value: Any) -> st.SearchStrategy[Any]:
    """The value itself, values that are equal or look alike but differ in type, or any value."""
    alike = [value, str(value), [value]] + ([float(value), value + 1] if isinstance(value, int) else [])
    return st.sampled_from(alike) | JSON


@hsettings(max_examples=60)
@given(st.sampled_from(["result.compared", "result.agree", "params.seed", "params.count", "commit"]), st.data())
def test_a_marker_is_reported_when_wrong(key: str, data: st.DataObject) -> None:
    """A marker is reported exactly when its value differs from the record's, in value or type."""
    with tempfile.TemporaryDirectory() as d:
        fx = Fixture(Path(d))
        record: Any = fx.campaigns["C-0001"]
        for part in key.split("."):
            record = record[part]
        value = data.draw(near(record), label="value")
        fx.docs["a.md"] = "<!-- inv " + json.dumps({"C-0001": {key: value}}) + " -->\n"
        errors = fx.errors()
        same = value == record and type(value) is type(record)
        assert bool(errors) != same, (value, errors)


@given(st.dictionaries(st.text(max_size=8), JSON, max_size=5), st.text(max_size=40))
def test_findings_read_back(meta: dict[str, Any], body: str) -> None:
    with tempfile.TemporaryDirectory() as d:
        path = Path(d) / "F-0001.md"
        write_finding(path, meta, "\n" + body)
        assert parse_finding(path.read_bytes().decode("utf-8")) == (meta, "\n" + body, None)
