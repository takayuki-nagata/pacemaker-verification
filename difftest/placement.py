# SPDX-License-Identifier: GPL-2.0-or-later
"""Requests for the placement of one resource (lib/pacemaker/pcmk_sched_location.c,
pcmk_scheduler.c, pcmk_sched_primitive.c and what they use of lib/pengine) and their oracle lines.

The oracle is oracle/harness/placement.c, which has the scheduler read a CIB: `cib` writes the one
of a request. See the header of the harness for the line format.
"""

from __future__ import annotations

import itertools
import random
import re
import xml.etree.ElementTree as ET
from collections.abc import Iterator
from typing import Any

from difftest.rules import (
    CHANGING,
    NOON,
    attribute_condition,
    block,
    on_node,
    random_condition,
    random_now,
    random_value,
    rule,
    shifted,
)
from difftest.scores import encode_str

RSC = "db.1"
BOUNDS = ["0", "1", "-1", "100", "-100", "999999", "-999999", "INFINITY", "-INFINITY"]
SCORE_TEXTS = [*BOUNDS, "+INFINITY", "1000001", "-1000001", "", "x", "10x", " 5", "red", "Yellow", "GREEN"]
STRATEGIES = [None, "none", "migrate-on-red", "only-green", "progressive", "custom", "Custom", "other", ""]
STATES = [{}, {"online": False}, {"standby": True}, {"maintenance": True}, {"shutdown": True}, {"unclean": True}]
ROLES = [None, "Started", "Unpromoted", "slave", "Promoted", "Master", "Stopped", "stopped", "Unknown", "x", ""]
DISCOVERIES = [None, "always", "never", "exclusive", "Exclusive", "x"]
PATTERNS = ["db", "^db.1$", "x", "!x", "!db", "(d)(b)", "([a-z])b[.](.)", "(x)?b", "!(x)", "^(db)[.]([0-9])$"]
CONTROL = re.compile(r"[\x00-\x08\x0b\x0c\x0e-\x1f]")  # not allowed in XML, not even escaped
T0 = 1709294400  # NOON in seconds since the epoch


def node(name: str, **members: Any) -> dict[str, Any]:
    """A node; only what differs from one that is online and has no attributes needs to be given."""
    return {"name": name, "id": f"id-{name}", "score": None, "online": True, "standby": False, "maintenance": False,
            "shutdown": False, "unclean": False, "attributes": {}, **members}


def options(**members: Any) -> dict[str, Any]:
    return {"symmetric": True, "stop_all": False, "maintenance": False, "fencing": False, "device": False,
            "strategy": None, "base": None, "red": None, "yellow": None, "green": None, **members}


def location(name: str | None = None, score: str | None = None, **members: Any) -> dict[str, Any]:
    return {"pattern": None, "node": name, "score": score, "role": None, "discovery": None, "rules": [], **members}


def scored(condition: dict[str, Any], score: str | None = None, attribute: str | None = None,
           role: str | None = None) -> dict[str, Any]:
    """A rule of a location constraint; `condition` is made with `difftest.rules.rule`."""
    return {"score": score, "score_attribute": attribute, "role": role, "rule": condition["rule"]}


def pattern(text: str) -> dict[str, Any]:
    """A pattern with where it matches the ID, for patterns that Python and POSIX match alike."""
    found = re.search(text.removeprefix("!"), RSC)
    spans = [] if found is None else [list(found.span(i)) for i in range(found.re.groups + 1)]
    return {"text": text, "matched": found is not None, "submatches": spans}


def assign(nodes: list[dict[str, Any]], locations: list[dict[str, Any]] | None = None, *,
           now: dict[str, int] = NOON, clock: int = 0, active: str | None = None, meta: dict[str, str] | None = None,
           params: dict[str, str] | None = None, **opts: Any) -> dict[str, Any]:
    return {"op": "placement_assign", "input": {
        "now": now, "clock": clock, "options": options(**opts), "nodes": nodes, "id": RSC, "params": params or {},
        "meta": meta or {}, "active": active, "locations": locations or []}}


def failcount(attributes: dict[str, str], timeout: str | None = None, rsc: str = RSC) -> dict[str, Any]:
    return {"op": "placement_failcount", "input": {
        "now": NOON, "id": rsc, "timeout": timeout, "attributes": attributes}}


def meta_request(own: list[dict[str, Any]], defaults: list[dict[str, Any]], xml: dict[str, str] | None = None,
                 now: dict[str, int] = NOON, clock: int = 0) -> dict[str, Any]:
    plain = {"id": RSC, "class": "ocf", "provider": "pacemaker", "type": "Dummy"}
    return {"op": "placement_meta", "input": {"now": now, "clock": clock, "xml": {**plain, **(xml or {})}, "own": own,
                                              "defaults": defaults}}


def everywhere() -> dict[str, Any]:
    """A rule that is satisfied on every node."""
    return rule("and", attribute_condition("#uname", "defined"))


# --- fixed requests ------------------------------------------------------------------------

def location_requests() -> Iterator[dict[str, Any]]:
    """Constraints: their scores, in both orders, and everything else that they may say."""
    for symmetric in (True, False):
        for a, b in itertools.product(SCORE_TEXTS, SCORE_TEXTS):
            yield assign([node("n1"), node("n2")], [location("n1", a), location("n1", b)], symmetric=symmetric)
        for a, b, c in itertools.product(["600000", "-600000", "999999", "1", "INFINITY", "-INFINITY"], repeat=3):
            yield assign([node("n1"), node("n2")], [location("n1", x) for x in (a, b, c)], symmetric=symmetric)
        for a, b in itertools.product(BOUNDS, BOUNDS):
            for current in (None, "n1", "n2"):
                yield assign([node("n1"), node("n2")], [location("n1", a), location("n2", b)], active=current,
                             symmetric=symmetric)
        for role, discovery in itertools.product(ROLES, DISCOVERIES):
            for stopped in ({}, {"target-role": "Stopped"}):
                nodes = [node("n1"), node("n2"), node("n3")]
                yield assign(nodes, [location("n2", "5", role=role, discovery=discovery)], meta=stopped,
                             symmetric=symmetric)
                yield assign(nodes, [location(discovery=discovery, rules=[scored(everywhere(), "5", role=role)])],
                             meta=stopped, symmetric=symmetric)
        for one, two in itertools.product(DISCOVERIES, DISCOVERIES):
            yield assign([node("n1"), node("n2")], [location("n1", "5", discovery=one),
                                                     location("n1", "6", discovery=two)], symmetric=symmetric)
        for name in ("N1", "n3", "", "n1 "):
            yield assign([node("n1"), node("n2")], [location(name, "-INFINITY", discovery="exclusive")],
                         symmetric=symmetric)
        yield from rule_requests(symmetric)


def rule_requests(symmetric: bool) -> Iterator[dict[str, Any]]:
    """Constraints with rules and with patterns."""
    nodes = [node("n1", attributes={"a": "100", "b": "x", "db": "7", "d-b": "8"}), node("n2", attributes={"a": "-5"}),
             node("n3", attributes={"a": "INFINITY", "b": "red", "1": "9"})]
    for name in ("a", "b", "c", "#uname", "%1%2", "%1-%2", "%2", "%0", ""):
        for score in (None, "3", "x"):
            for text in (None, *PATTERNS):
                target = None if text is None else pattern(text)
                yield assign(nodes, [location(pattern=target, rules=[scored(everywhere(), score, name)])],
                             symmetric=symmetric)
    for text in PATTERNS:
        yield assign(nodes, [location("n2", "50", pattern=pattern(text), discovery="exclusive")], symmetric=symmetric)
        yield assign(nodes, [location(pattern=pattern(text), rules=[
            scored(rule("and", attribute_condition("%1%2", "defined")), "9")])], symmetric=symmetric)
    never = rule("and", attribute_condition("none", "defined"))
    for combine in (None, "and", "or", "OR", "x"):
        for score in (None, "10"):
            yield assign(nodes, [location(rules=[scored(rule(combine, *on_node("n1")[0]["rule"]["conditions"],
                                                             attribute_condition("b", "defined")), score)])],
                         symmetric=symmetric)
    yield assign(nodes, [location(discovery="exclusive", rules=[scored(never, "10")])], symmetric=symmetric)
    yield assign(nodes, [location("n1", rules=[scored(everywhere(), "10")]), location(score="5"), location("n2")],
                 symmetric=symmetric)
    yield assign(nodes, [location("n1", "5", rules=[scored(everywhere(), "10")])], symmetric=symmetric)
    yield assign(nodes, [location(rules=[scored(everywhere(), "10"), scored(never, "20"), scored(everywhere(), "30"),
                                         scored(everywhere(), "40", role="x")])], symmetric=symmetric)
    for one, two in itertools.product(CHANGING, CHANGING):
        yield assign(nodes, [location(rules=[scored(rule("or", one), "1"), scored(rule("and", two), "2")]),
                             location(rules=[scored(rule("and", two, one), "4")])], symmetric=symmetric)
    for condition in ({"rsc_expression": {"class": "ocf", "provider": None, "type": None}},
                      {"rsc_expression": {"class": None, "provider": None, "type": None}},
                      attribute_condition("a", "eq", "v", None, "param"),
                      attribute_condition("a", "eq", "v", None, "meta"),
                      attribute_condition("#kind", "eq", "cluster"), attribute_condition("#is_dc", "eq", "false"),
                      attribute_condition("#id", "eq", "id-n2"),
                      attribute_condition("#uname", "ne", "id", None, "meta")):
        yield assign(nodes, [location(rules=[scored(rule("and", condition), "1")])], params={"v": "100"},
                     meta={"v": "-5"}, symmetric=symmetric)


def default_requests() -> Iterator[dict[str, Any]]:
    """The value `#default`, which no node and no resource keeps."""
    for text in ("#default", "#Default", "#defaults"):
        nodes = [node("n1", attributes={"a": text, "#health-a": text}),
                 node("n2", attributes={"a": "5", "#health-a": "red"})]
        yield assign(nodes, [location(rules=[scored(everywhere(), None, "a")])])
        yield assign(nodes, [location(rules=[scored(rule("and", attribute_condition("a", "defined")), "5")])])
        yield assign(nodes, strategy="migrate-on-red")
        for source in ("param", "meta"):
            compared = rule("and", attribute_condition("a", "gt", "v", None, source))
            yield assign(nodes, [location(rules=[scored(compared, "5")])], params={"v": text}, meta={"v": text})


def health_requests() -> Iterator[dict[str, Any]]:
    colours: list[dict[str, str]] = [
        {}, {"#health-a": "red"}, {"#health-a": "yellow"}, {"#health-a": "green"}, {"#health-a": "Red"},
        {"#health-a": "green", "#health-b": "yellow"}, {"#health-a": "10"}, {"#health-a": "-10"}, {"#health-a": "x"},
        {"#health": "-5"}, {"#healthy": "-5"}, {"#Health-a": "-5"}, {"health-a": "-5"}, {"#health-a": "INFINITY"},
        {"#health-a": "3", "#health-b": "-3"}, {"#health-a": "red", "#health-b": "INFINITY"}]
    worth: list[dict[str, Any]] = [{}, {"base": "7", "red": "-20", "yellow": "2", "green": "4"}]
    for strategy, attributes in itertools.product(STRATEGIES, colours):
        for symmetric, allow in itertools.product((True, False), (None, "true", "false", "YES", "maybe")):
            meta = {} if allow is None else {"allow-unhealthy-nodes": allow}
            for values in worth:
                yield assign([node("n1", attributes=attributes), node("n2")], strategy=strategy, symmetric=symmetric,
                             meta=meta, **values)
    for text in [*SCORE_TEXTS, "9999999999999999999", "1.5"]:
        for option in ("base", "red", "yellow", "green"):
            given: dict[str, Any] = {option: text}
            yield assign([node("n1", attributes={"#health-a": "red" if option == "base" else option}), node("n2")],
                         [location("n1", "red"), location("n2", "yellow")], strategy="progressive", **given)
    yield assign([node("n1", attributes={"#health-a": "red"}), node("n2")], [location("n1", "INFINITY")],
                 strategy="migrate-on-red")


def failure(operation: str = "monitor_10000", rsc: str = RSC, kind: str = "fail-count") -> str:
    return f"{kind}-{rsc}#{operation}"


def failcount_requests() -> Iterator[dict[str, Any]]:
    names = [failure(), failure(rsc="db-1"), failure(rsc="dbx1"), failure(rsc="db.11"), failure(rsc="xdb.1"),
             failure("monitor"), failure("monitor_"), failure("_0"), failure("x_0"), failure("x_0a"), failure("#_0"),
             failure("a_b_12"), f"fail-count-{RSC}", "fail-count-db.1:0#x_0", "fail-count-db.#x_0", "fail-count-db.1_0",
             "Fail-count-db.1#x_0", failure(kind="last-failure"), failure("x_0\n"), failure("\n_0")]
    yield failcount({failure(): "#default", failure("start_0"): "#Default", failure("stop_0"): "4"})
    for name in names:
        yield failcount({name: "3"})
        yield failcount({name: "3", failure("start_0"): "4"})
        yield failcount({name.replace("fail-count", "last-failure"): str(T0 - 100), failure("start_0"): "4"}, "60s")
    for text in [*SCORE_TEXTS, "9999999999999999999", "-5"]:
        yield failcount({failure(): text})
        yield failcount({failure(): text, failure("start_0"): "2"})
    for rsc, other in itertools.product(["a", "a.b", "a-b", "a_b", ".", "..", "A.b"], repeat=2):
        yield failcount({failure(rsc=other): "2"}, rsc=rsc)
    for timeout in (None, "0", "1", "60", "60s", "1min", "PT1M", "-1", "x", "", "500ms", "1500ms"):
        for last in (-61, -60, -59, -2, -1, 0, 5):
            yield failcount({failure(): "2", failure(kind="last-failure"): str(T0 + last)}, timeout)
    for written in ("0", "-5", "x", "", "99999999999999999999", f"{T0 - 61}x"):
        yield failcount({failure(): "2", failure(kind="last-failure"): written}, "60s")
    yield failcount({failure(): "2", failure(kind="last-failure"): str(T0 - 100),
                     failure("start_0", kind="last-failure"): str(T0 - 10)}, "60s")


def state_requests() -> Iterator[dict[str, Any]]:
    """What the nodes can do, where the resource is active, and what is said of the resource."""
    metas: list[dict[str, str]] = [
        {}, {"is-managed": "false"}, {"maintenance": "true"}, {"target-role": "Stopped"},
        {"resource-stickiness": "100"}, {"is-managed": "false", "target-role": "Stopped"},
        {"is-managed": "false", "resource-stickiness": "INFINITY"}]
    cluster: list[dict[str, Any]] = [
        {"stop_all": True}, {"maintenance": True}, {"fencing": True}, {"fencing": True, "device": True},
        {"device": True}, {"stop_all": True, "maintenance": True}]
    for symmetric, (one, two) in itertools.product((True, False), itertools.product(STATES, STATES)):
        for current, meta in itertools.product((None, "n1", "n2"), metas):
            for where in ([], [location("n2", "50")]):
                yield assign([node("n1", **one), node("n2", **two)], where, active=current, meta=meta,
                             symmetric=symmetric)
    for current, meta in itertools.product((None, "n1", "n2"), metas):
        for members in cluster:
            for symmetric in (True, False):
                yield assign([node("n1"), node("n2")], [location("n1", "50")], active=current, meta=meta,
                             symmetric=symmetric, **members)
    for name, texts in {
            "is-managed": ["true", "TRUE", "on", "yes", "y", "1", "false", "0", "", "x", "default", "Default"],
            "maintenance": ["true", "ON", "false", "x"],
            "target-role": ["Started", "stopped", "Promoted", "Slave", "Unpromoted", "default", "x", ""],
            "resource-stickiness": [*SCORE_TEXTS, "default", "50", "51", "49"],
            "migration-threshold": [*SCORE_TEXTS, "default", "2", "3", "4"]}.items():
        failed = {failure(): "3"}
        for text, symmetric in itertools.product(texts, (True, False)):
            for where in ([], [location("n1", "50")]):
                yield assign([node("n1"), node("n2", attributes=failed)], where, active="n2", meta={name: text},
                             symmetric=symmetric)
    for text in SCORE_TEXTS:  # a node's own score
        for symmetric, state in itertools.product((True, False), STATES):
            for meta in ({}, {"is-managed": "false"}, {"target-role": "Stopped"}):
                yield assign([node("n1", score=text, **state), node("n2")], active="n1", meta=meta, symmetric=symmetric)
    for threshold, count in itertools.product(["0", "1", "3", "INFINITY", "-1"],
                                              ["0", "1", "2", "3", "4", "INFINITY", "-1"]):
        for where in ([], [location("n1", "10", discovery="exclusive")]):
            yield assign([node("n1", attributes={failure(): count}), node("n2")], where, symmetric=False,
                         meta={"migration-threshold": threshold})
    for names in itertools.permutations(["n1", "N2", "n10", "a"]):  # nodes with the same score
        for current in (None, "n10"):
            yield assign([node(name) for name in names], active=current)
    yield assign([])


def meta_requests() -> Iterator[dict[str, Any]]:
    def pairs(value: str, score: str | None = None, *rules: dict[str, Any], name: str | None = "b") -> dict[str, Any]:
        return block(name, score, list(rules), ("a", value), ("only-" + value, "1"), element="meta_attributes")

    dated = [rule("and", c) for c in CHANGING]
    for own, defaults in itertools.product([[], [pairs("o")], [pairs("o", "1"), pairs("p", "2")], [pairs("#default")]],
                                           [[], [pairs("d")], [pairs("d", "1"), pairs("e", "2")], [pairs("#Default")]]):
        for xml in ({}, {"a": "x"}, {"a": ""}, {"a": "#default"}):
            yield meta_request(own, defaults, xml)
    for one, two in itertools.product(dated, dated):
        yield meta_request([pairs("o", None, one)], [pairs("d", None, two)])
    for kind in ("class", "provider", "type"):
        agent: dict[str, str | None] = {"class": None, "provider": None, "type": None, kind: "ocf"}
        yield meta_request([pairs("o", None, rule("and", {"rsc_expression": agent}))], [pairs("d")])
    yield meta_request([pairs("o", None, everywhere())],
                       [pairs("d", None, rule("and", attribute_condition("a", "not_defined")))])
    yield meta_request([pairs("o", "1", name=None), pairs("p", "2")], [])


# --- random requests -----------------------------------------------------------------------

# Not mutated, as in difftest/scores.py.
# pragma: no mutate start
def random_score(rng: random.Random) -> str:
    return rng.choice([rng.choice(SCORE_TEXTS), str(rng.randint(-200, 200)), str(rng.randint(0, 200)),
                       str(rng.randint(-1000000, 1000000))])


def random_attributes(rng: random.Random) -> dict[str, str]:
    result = {n: rng.choice([random_value(rng), random_score(rng)])
              for n in ("a", "b", "c", "db", "x1") if rng.random() < 0.5}
    if rng.random() < 0.3:
        for name in ("#health-cpu", "#health-disk", "#health"):
            if rng.random() < 0.6:
                result[name] = rng.choice(["red", "yellow", "green", "green", random_score(rng)])
    if rng.random() < 0.3:
        for operation in ("monitor_10000", "start_0"):
            if rng.random() < 0.7:
                who = rng.choice([RSC, RSC, "db-1", "dc.1"])
                result[failure(operation, who)] = rng.choice(["1", "2", "3", "5", "INFINITY", random_score(rng)])
                if rng.random() < 0.7:
                    result[failure(operation, who, "last-failure")] = str(T0 + rng.choice([-61, -60, -59, -1000, 0]))
    return result


def random_node(rng: random.Random, name: str) -> dict[str, Any]:
    state = {k: rng.random() < 0.06 for k in ("standby", "maintenance", "shutdown", "unclean")}
    return node(name, online=rng.random() < 0.93, score=random_score(rng) if rng.random() < 0.1 else None,
                attributes=random_attributes(rng), **state)


def random_scored(rng: random.Random, dates: list[dict[str, int]]) -> dict[str, Any]:
    conditions = [rng.choice([attribute_condition("#uname", rng.choice(["eq", "ne"]), rng.choice(["n1", "n2", "n3"])),
                              random_condition(rng, 2, dates)]) for _ in range(rng.choice([1, 1, 2, 3]))]
    score = random_score(rng) if rng.random() < 0.6 else None
    return scored(rule(rng.choice(["and", "or", None]), *conditions), score,
                  rng.choice(["a", "b", "%1%2", "x%2"]) if rng.random() < 0.6 else None,
                  rng.choice(ROLES) if rng.random() < 0.1 else None)


def random_location(rng: random.Random, dates: list[dict[str, int]]) -> dict[str, Any]:
    members: dict[str, Any] = {"discovery": rng.choice(DISCOVERIES) if rng.random() < 0.15 else None,
                               "role": rng.choice(ROLES) if rng.random() < 0.1 else None,
                               "pattern": pattern(rng.choice(PATTERNS)) if rng.random() < 0.3 else None}
    if rng.random() < 0.6:
        return location(rng.choice(["n1", "n2", "n3", "n4"]), random_score(rng), **members)
    return location(rules=[random_scored(rng, dates) for _ in range(rng.choice([1, 1, 1, 2]))], **members)


def random_assign(rng: random.Random) -> dict[str, Any]:
    names = ["n1", "n2", "n3"][:rng.choice([1, 2, 2, 3, 3, 3])]
    rng.shuffle(names)
    dates: list[dict[str, int]] = []
    locations = [random_location(rng, dates) for _ in range(rng.choice([0, 1, 2, 2, 3, 4]))]
    settings = {"resource-stickiness": random_score,
                "migration-threshold": lambda r: r.choice(["0", "1", "2", "3", "-1"]),
                "failure-timeout": lambda r: r.choice(["60s", "0", "1h"]), "allow-unhealthy-nodes": lambda _: "true",
                "v": random_value, "w": random_value}
    meta = {k: f(rng) for k, f in settings.items() if rng.random() < 0.4}
    for name, text in (("is-managed", "false"), ("maintenance", "true"), ("target-role", "Stopped")):
        if rng.random() < 0.05:
            meta[name] = text
    health = {k: random_score(rng) for k in ("base", "red", "yellow", "green") if rng.random() < 0.4}
    now = NOON if not dates or rng.random() < 0.5 else random_now(rng, rng.choice(dates))
    return assign([random_node(rng, n) for n in names], locations, now=now, clock=rng.choice([0, 0, 32400, -18000]),
                  active=rng.choice([None, *names]), meta=meta, params={n: random_value(rng) for n in ("v", "w")},
                  symmetric=rng.random() < 0.7, stop_all=rng.random() < 0.03, maintenance=rng.random() < 0.03,
                  fencing=rng.random() < 0.1, device=rng.random() < 0.5, strategy=rng.choice(STRATEGIES), **health)


def random_failcount(rng: random.Random) -> dict[str, Any]:
    alphabet = "ab.-_1"
    rsc = "a" + "".join(rng.choice(alphabet) for _ in range(rng.randint(0, 4)))
    attributes: dict[str, str] = {}
    for _ in range(rng.choice([1, 2, 3])):
        who = "".join(rng.choice(alphabet) if rng.random() < 0.15 else c for c in rsc)
        operation = rng.choice(["monitor_10000", "start_0", "stop_0", "x", "a_b_1", "_1", "m_1x"])
        attributes[failure(operation, who)] = rng.choice([str(rng.randint(0, 9)), random_score(rng)])
        if rng.random() < 0.6:
            attributes[failure(operation, who, "last-failure")] = str(T0 + rng.randint(-100, 10))
    return failcount(attributes, rng.choice([None, "0", "10s", "60s", "1min", f"{rng.randint(0, 100)}s"]), rsc)


def random_meta(rng: random.Random) -> dict[str, Any]:
    dates: list[dict[str, int]] = []

    def blocks() -> list[dict[str, Any]]:
        result = []
        for i in range(rng.choice([0, 1, 1, 2, 3])):
            rules = [rule(rng.choice(["and", "or"]), random_condition(rng, 1, dates))] if rng.random() < 0.5 else []
            values = [(rng.choice(["a", "b", "c", "v"]), rng.choice(["1", "2", "3", "#default", "", "x y"]))
                      for _ in range(rng.randint(0, 3))]
            result.append(block(f"b{i}", rng.choice([None, "1", "2", "-1", "INFINITY", "x"]), rules, *values,
                                element="meta_attributes"))
        return result
    own, defaults = blocks(), blocks()
    now = random_now(rng, rng.choice(dates)) if dates else shifted(NOON, rng.randint(0, 9), 0)
    xml = {k: rng.choice(["x", "", "#default"]) for k in ("a", "b") if rng.random() < 0.2}
    return meta_request(own, defaults, xml, now, rng.choice([0, 32400]))
# pragma: no mutate end


def requests(seed: int, count: int) -> Iterator[dict[str, Any]]:
    """Every fixed case, then `count` random requests of each operation."""
    yield from location_requests()
    yield from default_requests()
    yield from health_requests()
    yield from state_requests()
    yield from failcount_requests()
    yield from meta_requests()
    rng = random.Random(seed)
    for _ in range(count):
        for req in (random_assign(rng), random_failcount(rng), random_meta(rng)):
            if not CONTROL.search(cib(req)):
                yield req


# --- the CIB of a request ------------------------------------------------------------------

def child(parent: ET.Element, tag: str, **attributes: str | None) -> ET.Element:
    """A child element with the attributes that are not None; `_` in a name stands for `-`, `class_` for `class`."""
    names = {k: "class" if k == "class_" else k.replace("_", "-") for k in attributes}
    return ET.SubElement(parent, tag, {names[k]: v for k, v in attributes.items() if v is not None})


def nvpairs(parent: ET.Element, tag: str, name: str, values: dict[str, str]) -> None:
    if values:
        element = child(parent, tag, id=name)
        for i, (k, v) in enumerate(values.items()):
            child(element, "nvpair", id=f"{name}-{i}", name=k, value=v)


def add_condition(parent: ET.Element, condition: dict[str, Any], name: str, **attributes: str | None) -> None:
    (kind, e), = condition.items()
    if kind == "rule":
        element = child(parent, "rule", id=name, boolean_op=e["combine"], **attributes)
        for i, c in enumerate(e["conditions"]):
            add_condition(element, c, f"{name}-{i}")
    elif kind == "date_expression":
        element = child(parent, kind, id=name, operation=e["operation"], start=e["start"], end=e["end"])
        for tag in ("duration", "date_spec"):
            if e[tag] is not None:
                child(element, tag, id=f"{name}-{tag}", **e[tag])
    elif kind == "other":
        child(parent, e, id=name)
    else:
        ET.SubElement(parent, kind, {"id": name, **{k: v for k, v in e.items() if v is not None}})


def add_blocks(parent: ET.Element, blocks: list[dict[str, Any]]) -> None:
    for b in blocks:
        element = child(parent, b["element"], id=b["id"], score=b["score"])
        for i, r in enumerate(b["rules"]):
            add_condition(element, r, f"rule-{i}")
        for name, value in b["pairs"]:
            child(element, "nvpair", id="nvpair", name=name, value=value)


def add_location(parent: ET.Element, where: dict[str, Any], name: str) -> None:
    target = {"rsc": RSC} if where["pattern"] is None else {"rsc_pattern": where["pattern"]["text"]}
    element = child(parent, "rsc_location", id=name, node=where["node"], score=where["score"], role=where["role"],
                    resource_discovery=where["discovery"], **target)
    for i, r in enumerate(where["rules"]):
        add_condition(element, {"rule": r["rule"]}, f"{name}-rule-{i}", score=r["score"],
                      score_attribute=r["score_attribute"], role=r["role"])


def flag(value: bool) -> str:
    return "true" if value else "false"


def cib(req: dict[str, Any]) -> str:
    """The CIB of a request. The names of the nodes are as in the request, and a fence device is never started."""
    op, inp = req["op"], req["input"]
    root = ET.Element("cib", {"crm_feature_set": "3.19.6", "validate-with": "pacemaker-3.10", "have-quorum": "1",
                              "epoch": "1", "num_updates": "0", "admin_epoch": "0"})
    configuration = child(root, "configuration")
    config, nodes, resources, constraints, defaults = (
        child(configuration, tag) for tag in ("crm_config", "nodes", "resources", "constraints", "rsc_defaults"))
    status = child(root, "status")
    o = inp.get("options", options())
    # A rule is evaluated for every resource that a pattern names, which a fence device would be: a watchdog
    # does as well for it.
    watchdog = o["device"] and any(w["pattern"] for w in inp["locations"])
    settings = {"have-watchdog": flag(watchdog), "symmetric-cluster": flag(o["symmetric"]),
                "stop-all-resources": flag(o["stop_all"]), "maintenance-mode": flag(o["maintenance"]),
                "stonith-enabled": flag(o["fencing"]),
                "node-health-strategy": o["strategy"],
                **{f"node-health-{k}": o[k] for k in ("base", "red", "yellow", "green")}}
    nvpairs(config, "cluster_property_set", "cib-bootstrap-options",
            {k: v for k, v in settings.items() if v is not None})
    for n in inp.get("nodes", [node("n1", attributes=inp.get("attributes", {}))]):
        element = child(nodes, "node", id=n["id"], uname=n["name"], score=n["score"])
        states = {k: "true" for k in ("standby", "maintenance") if n[k]}
        nvpairs(element, "instance_attributes", f'{n["id"]}-attributes', {**n["attributes"], **states})
        since = "1700000000" if n["online"] else "0"  # a time, as "true" would mean the time of the request
        joined = "member" if n["online"] else "down"
        state = child(status, "node_state", id=n["id"], uname=n["name"], crmd=since, join=joined, expected=joined)
        state.set("in_ccm", since)
        nvpairs(child(state, "transient_attributes", id=n["id"]), "instance_attributes", f'{n["id"]}-transient',
                {"shutdown": "1"} if n["shutdown"] else {})
    xml = inp.get("xml", {"id": inp.get("id"), "class": "ocf", "provider": "pacemaker", "type": "Dummy"})
    resource = ET.SubElement(resources, "primitive", xml)
    nvpairs(resource, "meta_attributes", "own", inp.get("meta", {}))
    nvpairs(resource, "instance_attributes", "params", inp.get("params", {}))
    if op == "placement_failcount" and inp["timeout"] is not None:
        nvpairs(resource, "meta_attributes", "own", {"failure-timeout": inp["timeout"]})
    add_blocks(resource, inp.get("own", []))
    add_blocks(defaults, inp.get("defaults", []))
    if o["device"] and not watchdog:
        device = child(resources, "primitive", id="fencing", class_="stonith", type="fence_dummy")
        nvpairs(device, "meta_attributes", "fencing-meta", {"target-role": "Stopped"})
    for i, where in enumerate(inp.get("locations", [])):
        add_location(constraints, where, f"location-{i}")
    return ET.tostring(root, encoding="unicode")


def to_oracle(req: dict[str, Any]) -> str:
    """The harness line for a request (see difftest.scores.to_oracle)."""
    op, inp = req["op"], req["input"]
    now = " ".join(str(v) for v in inp["now"].values())
    if op == "placement_assign":
        unclean = [n["name"] for n in inp["nodes"] if n["unclean"]]
        return " ".join(["assign", str(inp["clock"]), now, encode_str(cib(req)), encode_str(inp["id"]),
                         encode_str(inp["active"]), str(len(unclean)), *map(encode_str, unclean)])
    if op == "placement_failcount":
        return f'failcount {now} {encode_str(cib(req))} {encode_str(inp["id"])} {encode_str("n1")}'
    if op == "placement_meta":
        return f'meta {inp["clock"]} {now} {encode_str(cib(req))} {encode_str(inp["xml"]["id"])}'
    raise ValueError(f"not an operation on placement: {op}")
