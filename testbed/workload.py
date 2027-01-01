# SPDX-License-Identifier: GPL-2.0-or-later
"""Scenarios, the plans generated from them, and the client commands of a plan.

A scenario (testbed/scenarios/<name>.json) says how long the activity lasts, which client
operations each node issues and how often, which faults are injected and how, and which
inventory target its runs count for; `properties` overrides cluster properties the driver
sets (testbed/run.py PROPERTIES, for example stonith-enabled); `two_node` sets Corosync's
option of that name, for two nodes. `plan(scenario, seed, nodes)` turns it into a
schedule of commands and faults, deterministic for a seed; running the schedule is not
deterministic (the cluster's timing is not).

Faults are placed in disjoint windows of the activity, so that each heals before the next
starts; client commands run concurrently, one client per node, at the planned times.

A scenario with `steps` instead of `ops` and `faults` is a fixed sequence, carried out one
step after the other (testbed/run.py run_steps), for a reproduction that should not depend
on timing. A step is one of:

    {"command": [argv...], "node": N, "rc": 0}  run a command on node N; another exit
                                                 status ends the run with an error ("rc"
                                                 may be a list of the statuses allowed)
    {"command": ..., "background": true}         start it and go on; a later wait of kind
                                                 "command" waits for it and checks "rc"
    {"fault": {"id": ..., ...}}                  inject a fault, given as fault_instance
                                                 makes them (without "at" and "duration";
                                                 the fields of fault_fields are required),
                                                 with an optional "name"
    {"heal": NAME}                               heal the fault with that name (its id when
                                                 it has none)
    {"fault": {"id": "delay", "daemon": D, "point": {"function": F}, "nodes": [N...]}}
                                                 stop D of one of the nodes N when it enters
                                                 function F ("return": true: returns from
                                                 it; "object": a library of testbed/probe.py
                                                 OBJECTS that has F; "max_stop": S, the most
                                                 seconds the stop may last), through the
                                                 host's helper (testbed/host-probe.sh)
    {"wait": "node-offline", "node": N, "timeout": s}
    {"wait": "node-online", "node": N, "timeout": s}
    {"wait": "settled", "timeout": s}
    {"wait": "attribute", "node": N, "name": A, "host": H, "value": V, "timeout": s}
    {"wait": "command", "of": I, "timeout": s}
    {"wait": "log", "node": N, "daemon": D, "text": T, "timeout": s}
    {"wait": "stopped", "stop": NAME, "timeout": s}

node-offline: every other running, unfrozen node sees N offline; node-online: every node
sees N online; settled: as after the activity; attribute: the attribute manager of N gives
A[H] = V; command: the background command of step I has ended; log: a line of daemon D
containing T (as it is, no pattern) was written to N's pacemaker.log since the step before
this one began (so that a line the previous step causes at once is not missed); stopped:
the daemon of the stop at a point with that name has stopped (the fault takes effect, and
is recorded, only then; a stop must be waited for before it is healed). A wait that times
out ends the run with an error.

A delay with a `daemon` pauses that daemon of the node (SIGSTOP) until it is healed
(SIGCONT): its messages and requests wait meanwhile, as a slow process's would. Keep the
pause well under half a minute, unless the scenario is about a longer one: pacemakerd checks
each subdaemon over IPC every few seconds and kills one that has not answered five times,
about 30 s or more after the pause began. A stop at a point is such a pause, begun by
the daemon's own progress rather than by the test bed; the helper ends one that lasts longer
than its `max_stop` (testbed/probe.py MAX_STOP by default), and the run then ends with an
error. When pacemakerd kills the daemon first, there is no such error: the check `crash`
reports the daemon's respawn.
"""

from __future__ import annotations

import json
import random
from collections.abc import Sequence
from pathlib import Path
from typing import Any, NoReturn

from testbed.faults import DAEMONS
from testbed.probe import STOP_WAIT, point_problem

HERE = Path(__file__).resolve().parent
SCENARIO_KEYS = {
    "name", "description", "target", "nodes", "duration", "think", "ops", "attributes",
    "waits", "faults", "quiesce_timeout", "env", "expect_failure", "properties", "steps", "two_node",
}
OPS = (
    "attrd-update", "attrd-update-both", "attrd-update-delay", "attrd-delete", "attrd-query",
    "attrd-update-other", "crm-attribute-reboot", "standby", "ban",
)
WAITS = ("no", "local", "cluster")
# The fields Injector (testbed/faults.py) reads of each fault, which fault_instance fills in
# for planned faults and a fault step must give (fault_fields: a delay of a daemon is a pause)
FAULT_FIELDS = {
    "delay": {"node", "ms"},
    "partition": {"groups"},
    "hang": {"node"},
    "crash-reboot": {"node"},
    "daemon-crash": {"node", "daemon"},
    "fence-failure": {"mode"},
    "agent-failure": {"rsc", "nodes", "rules"},
}
PAUSE_FIELDS = {"node", "daemon"}
POINT_FIELDS = {"daemon", "point", "nodes"}
STEP_WAITS = {
    "node-offline": {"node"},
    "node-online": {"node"},
    "settled": set(),
    "attribute": {"node", "name", "host", "value"},
    "command": {"of"},
    "log": {"node", "daemon", "text"},
    "stopped": {"stop"},
}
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
    if "two_node" in s and (s["two_node"] is not True or s.get("nodes", 3) != 2):
        raise ScenarioError(f"scenario {name}: 'two_node' must be true, with 2 nodes")
    if "steps" in s:
        check_steps(s, name)


def fault_fields(f: dict[str, Any]) -> set[str]:
    """The fields a fault of a step must give: a delay with a daemon is a pause of it, at
    once or, with a `point`, when the daemon reaches it."""
    if f["id"] == "delay" and "point" in f:
        return POINT_FIELDS
    if f["id"] == "delay" and "daemon" in f:
        return PAUSE_FIELDS
    return FAULT_FIELDS[f["id"]]


def allowed_statuses(step: dict[str, Any]) -> list[Any]:
    """The exit statuses a command step may end with: its `rc`, one or a list (0 by default)."""
    rc = step.get("rc", 0)
    return rc if isinstance(rc, list) else [rc]


def check_steps(s: dict[str, Any], name: str) -> None:
    """Refuses steps a run could not carry out as written (see the module's docstring)."""
    if s.get("ops") or s.get("faults"):
        raise ScenarioError(f"scenario {name}: 'steps' excludes 'ops' and 'faults'")
    steps = s["steps"]
    if not isinstance(steps, list) or not steps:
        raise ScenarioError(f"scenario {name}: 'steps' must be a non-empty list")
    nodes = set(nodes_of(s.get("nodes", 3)))
    in_effect: dict[str, dict[str, Any]] = {}
    background: set[int] = set()  # background commands not waited for yet
    unstopped: set[str] = set()  # stops at a point not waited for yet

    def bad(i: int, why: str) -> NoReturn:
        raise ScenarioError(f"scenario {name}: step {i}: {why}")

    def node(i: int, value: Any) -> None:
        if value not in nodes:
            bad(i, f"unknown node {value!r}")

    for i, step in enumerate(steps):
        if not isinstance(step, dict):
            bad(i, "a step must be an object")
        kinds = {"command", "fault", "heal", "wait"} & set(step)
        if len(kinds) != 1:
            bad(i, "a step needs exactly one of command, fault, heal, wait")
        kind = kinds.pop()
        if kind == "command":
            allowed = {"command", "node", "rc", "background"}
            argv = step["command"]
            if not isinstance(argv, list) or not argv or not all(isinstance(a, str) for a in argv):
                bad(i, "'command' must be a non-empty list of strings")
            node(i, step.get("node"))
            if not allowed_statuses(step) or not all(isinstance(rc, int) for rc in allowed_statuses(step)):
                bad(i, "'rc' must be an integer or a non-empty list of integers")
            if not isinstance(step.get("background", False), bool):
                bad(i, "'background' must be true or false")
            if step.get("background"):
                background.add(i)
        elif kind == "fault":
            allowed = {"fault"}
            f = step["fault"]
            if not isinstance(f, dict) or f.get("id") not in FAULT_FIELDS:
                bad(i, f"'fault' must be an object with an 'id' of {sorted(FAULT_FIELDS)}")
            missing = fault_fields(f) - set(f)
            if missing:
                bad(i, f"fault {f['id']} needs {sorted(missing)}")
            if "node" in f and not (f["id"] == "fence-failure" and str(f["node"]).startswith("@")):
                node(i, f["node"])  # fence-failure may name the node of a resource, "@<rsc>"
            if f["id"] == "delay" and "daemon" in f and f["daemon"] not in DAEMONS:
                bad(i, f"unknown daemon {f['daemon']!r}")
            if f["id"] == "delay" and "point" in f:
                problem = point_problem(f)
                if problem:
                    bad(i, problem)
                for n in f["nodes"]:
                    node(i, n)
            handle = f.get("name", f["id"])
            if not isinstance(handle, str):
                bad(i, "a fault's 'name' must be a string")
            if handle in in_effect:
                bad(i, f"fault {handle} is already in effect")
            if f["id"] == "delay" and any(g["id"] == "delay" and fault_nodes(g) & fault_nodes(f)
                                          and g.get("daemon") == f.get("daemon")
                                          for g in in_effect.values()):
                # the heal of one would end both: one qdisc, one process to continue
                bad(i, f"a delay of the same kind on {sorted(fault_nodes(f))} is already in effect")
            in_effect[handle] = f
            if "point" in f:
                unstopped.add(handle)
        elif kind == "heal":
            allowed = {"heal"}
            if step["heal"] not in in_effect:
                bad(i, f"no fault {step['heal']!r} in effect to heal")
            if step["heal"] in unstopped:
                bad(i, f"the stop {step['heal']!r} is healed before a wait for it")
            del in_effect[step["heal"]]
        else:
            what = step["wait"]
            if what not in STEP_WAITS:
                bad(i, f"unknown wait {what!r}")
            allowed = {"wait", "timeout"} | STEP_WAITS[what]
            missing = STEP_WAITS[what] - set(step)
            if missing:
                bad(i, f"wait {what} needs {sorted(missing)}")
            node(i, step.get("node", next(iter(nodes))))
            if what == "attribute":
                node(i, step["host"])
                if not isinstance(step["name"], str) or not isinstance(step["value"], str):
                    bad(i, "'name' and 'value' must be strings")
            elif what == "command":
                if step["of"] not in background:
                    bad(i, f"no background command at step {step['of']!r} left to wait for")
                background.discard(step["of"])
            elif what == "stopped":
                if step["stop"] not in unstopped:
                    bad(i, f"no stop at a point {step['stop']!r} left to wait for")
                unstopped.discard(step["stop"])
                if isinstance(step.get("timeout"), int | float) and step["timeout"] > STOP_WAIT:
                    bad(i, f"the helper waits for a stop for {STOP_WAIT} s at most")
            elif what == "log":
                if step["daemon"] not in ("pacemakerd", *DAEMONS):
                    bad(i, f"unknown daemon {step['daemon']!r}")
                if not isinstance(step["text"], str) or not step["text"]:
                    bad(i, "'text' must be a non-empty string")
            t = step.get("timeout")
            if isinstance(t, bool) or not isinstance(t, int | float) or t <= 0:
                bad(i, "'timeout' must be a positive number of seconds")
        extra = set(step) - allowed
        if extra:
            bad(i, f"unknown keys {sorted(extra)}")
    if unstopped:
        raise ScenarioError(f"scenario {name}: no wait for the stops {sorted(unstopped)}")
    if background:
        raise ScenarioError(f"scenario {name}: no wait for the background commands of steps "
                            f"{sorted(background)}")


def fault_nodes(f: dict[str, Any]) -> set[str]:
    """The nodes a fault of a step may act on: its node, or a stop's candidate nodes."""
    return {f["node"]} if "node" in f else set(f.get("nodes", []))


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
    if "steps" in s:
        return {"scenario": s["name"], "seed": seed, "nodes": nodes, "duration": 0.0,
                "ops": [], "faults": [], "steps": json.loads(json.dumps(s["steps"]))}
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
    """The operations a scenario issues: for steps, the programs its commands run."""
    if "steps" in s:
        return sorted({st["command"][0] for st in s["steps"] if "command" in st})
    return sorted(op for op, w in s.get("ops", {}).items() if w > 0)
