# SPDX-License-Identifier: GPL-2.0-or-later
"""Scenarios, the plans generated from them, and the client commands of a plan.

A scenario (testbed/scenarios/<name>.json) says how long the activity lasts, which client
operations each node issues and how often, which faults are injected and how, and which
inventory target its runs count for; `properties` overrides cluster properties the driver
sets (testbed/run.py PROPERTIES, for example stonith-enabled). `plan(scenario, seed, nodes)` turns it into a
schedule of commands and faults, deterministic for a seed; running the schedule is not
deterministic (the cluster's timing is not).

Faults are placed in disjoint windows of the activity, so that each heals before the next
starts; client commands run concurrently, one client per node, at the planned times.
"""

from __future__ import annotations

import json
import random
from collections.abc import Sequence
from pathlib import Path
from typing import Any

HERE = Path(__file__).resolve().parent
SCENARIO_KEYS = {
    "name", "description", "target", "nodes", "duration", "think", "ops", "attributes",
    "waits", "faults", "quiesce_timeout", "env", "expect_failure", "properties",
}
OPS = (
    "attrd-update", "attrd-update-both", "attrd-update-delay", "attrd-delete", "attrd-query",
    "attrd-update-other", "crm-attribute-reboot", "standby", "ban",
)
WAITS = ("no", "local", "cluster")
PRIMITIVES = ("p1", "p2")


class ScenarioError(ValueError):
    pass


def load(name: str) -> dict[str, Any]:
    path = HERE / "scenarios" / f"{name}.json"
    if not path.exists():
        raise ScenarioError(f"no scenario {path}")
    s: dict[str, Any] = json.loads(path.read_text(encoding="utf-8"))
    check(s, name)
    return s


def check(s: dict[str, Any], name: str) -> None:
    extra = set(s) - SCENARIO_KEYS
    if extra:
        raise ScenarioError(f"scenario {name}: unknown keys {sorted(extra)}")
    if s.get("name") != name:
        raise ScenarioError(f"scenario {name}: 'name' must be {name!r}")
    for op in s.get("ops", {}):
        if op not in OPS:
            raise ScenarioError(f"scenario {name}: unknown operation {op!r}")
    for w in s.get("waits", WAITS):
        if w not in WAITS:
            raise ScenarioError(f"scenario {name}: unknown --wait value {w!r}")
    for f in s.get("faults", []):
        if not isinstance(f, dict) or "id" not in f:
            raise ScenarioError(f"scenario {name}: a fault needs an 'id'")
    props = s.get("properties", {})
    if not isinstance(props, dict) or not all(isinstance(k, str) and isinstance(v, str) for k, v in props.items()):
        raise ScenarioError(f"scenario {name}: 'properties' must map cluster property names to strings")


def nodes_of(n: int) -> list[str]:
    return [f"node{i}" for i in range(1, n + 1)]


def command(op: str, node: str, rng: random.Random, attrs: list[str], all_nodes: list[str],
            serial: int, waits: Sequence[str] = WAITS) -> list[str]:
    """The argv of one client operation issued on `node`; values are unique per command.
    Attribute updates wait for one of `waits` (attrd_updater --wait)."""
    value = f"v{serial}"
    attr = rng.choice(attrs)
    wait = ["-W", rng.choice(waits)]
    if op == "attrd-update":
        return ["attrd_updater", "-n", attr, "-U", value, *wait]
    if op == "attrd-update-both":
        return ["attrd_updater", "-n", attr, "-B", value, "-d", f"{rng.choice((1, 3, 5))}s", *wait]
    if op == "attrd-update-delay":
        return ["attrd_updater", "-n", attr, "-Y", "-d", f"{rng.choice((0, 2, 4))}s", *wait]
    if op == "attrd-delete":
        return ["attrd_updater", "-n", attr, "-D", *wait]
    if op == "attrd-query":
        return ["attrd_updater", "-n", attr, "-Q", "-A", "--output-as=xml"]
    if op == "attrd-update-other":
        other = rng.choice([n for n in all_nodes if n != node] or all_nodes)
        return ["attrd_updater", "-n", attr, "-N", other, "-U", value, *wait]
    if op == "crm-attribute-reboot":
        return ["crm_attribute", "-N", rng.choice(all_nodes), "-n", f"r-{attr}", "-l", "reboot",
                "-v", value]
    if op == "standby":
        return ["crm_attribute", "-N", rng.choice(all_nodes), "-n", "standby", "-l", "forever",
                "-v", rng.choice(("on", "off", "off"))]
    if op == "ban":
        rsc = rng.choice(PRIMITIVES)
        if rng.random() < 0.5:
            return ["crm_resource", "--ban", "-r", rsc, "-N", rng.choice(all_nodes)]
        return ["crm_resource", "--clear", "-r", rsc]
    raise ScenarioError(f"unknown operation {op}")


def fault_instance(spec: dict[str, Any], rng: random.Random, nodes: list[str], window: float) -> dict[str, Any]:
    """A concrete fault from a scenario's fault spec, lasting at most `window` seconds."""
    fid = spec["id"]
    lo, hi = spec.get("duration", [5, 20])
    duration = min(rng.uniform(lo, hi), window)
    f: dict[str, Any] = {"id": fid, "duration": round(duration, 3)}
    if fid == "partition":
        alone = rng.choice(nodes)
        f["groups"] = [[alone], [n for n in nodes if n != alone]]
        if spec.get("asymmetric"):
            f["asymmetric"] = True
    elif fid in ("hang", "delay", "crash-reboot", "daemon-crash"):
        f["node"] = rng.choice(nodes)
    if fid == "delay":
        f["ms"] = rng.choice(spec.get("ms", [50, 200, 1000]))
        f["jitter_ms"] = f["ms"] // 2
    elif fid == "crash-reboot":
        f["disk"] = rng.choice(spec.get("disk", ["keep"]))
    elif fid == "daemon-crash":
        f["daemon"] = rng.choice(spec.get("daemons", ["pacemaker-attrd"]))
    elif fid == "fence-failure":
        f["mode"] = rng.choice(spec.get("modes", ["fail", "hang", "late"]))
        f["node"] = spec.get("node") or rng.choice(nodes)
        if f["mode"] == "late":
            f["late_by"] = spec.get("late_by", 20)
    elif fid == "agent-failure":
        f["rsc"] = rng.choice(PRIMITIVES)
        f["nodes"] = list(nodes)
        f["rules"] = dict(rng.choice(spec.get("rules", [{"monitor": "fail 1"}])))
    return f


def plan(s: dict[str, Any], seed: int) -> dict[str, Any]:
    """The schedule of a run: {"ops": [...], "faults": [...]}, times in seconds from the start."""
    rng = random.Random(f"{s['name']}:{seed}")
    nodes = nodes_of(s.get("nodes", 3))
    duration = float(s["duration"])
    think_lo, think_hi = s.get("think", [0.5, 3.0])
    attrs = s.get("attributes", ["a1", "a2", "a3"])
    weights = s.get("ops", {})
    ops = []
    serial = 0
    if weights:
        names, w = zip(*sorted(weights.items()), strict=True)
        for node in nodes:
            t = rng.uniform(0, think_hi)
            while t < duration:
                serial += 1
                op = rng.choices(names, w)[0]
                ops.append({"at": round(t, 3), "node": node, "op": op,
                            "argv": command(op, node, rng, attrs, nodes, serial,
                                            s.get("waits", list(WAITS)))})
                t += rng.uniform(think_lo, think_hi)
    specs = []
    for spec in s.get("faults", []):
        specs.extend([spec] * int(spec.get("count", 1)))
    rng.shuffle(specs)
    faults = []
    if specs:
        slot = duration / len(specs)
        for i, spec in enumerate(specs):
            start = i * slot + rng.uniform(0, slot / 4)
            f = fault_instance(spec, rng, nodes, window=slot * 0.75)
            f["at"] = round(start, 3)
            faults.append(f)
    ops.sort(key=lambda o: (o["at"], o["node"]))
    return {"scenario": s["name"], "seed": seed, "nodes": nodes, "duration": duration,
            "ops": ops, "faults": faults}


def workload_names(s: dict[str, Any]) -> list[str]:
    return sorted(op for op, w in s.get("ops", {}).items() if w > 0)
