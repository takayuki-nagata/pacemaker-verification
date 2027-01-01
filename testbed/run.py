#!/usr/bin/env python3
# SPDX-License-Identifier: GPL-2.0-or-later
"""Run the multi-node test bed: a Pacemaker cluster in namespaces of this container.

    python3 -I testbed/run.py up [--nodes N] [--out DIR] [--hold SECONDS]
    python3 -I testbed/run.py run SCENARIO [--seed N] [--runs K] [--out DIR] [--resume]
                                  [--campaign FILE [--commit SHA] [--image TAG]]

Needs root with CAP_SYS_ADMIN, CAP_NET_ADMIN and CAP_NET_RAW, unmasked /proc and /sys,
and the oracle image (corosync and the sanitizer build in /opt/pacemaker-san); see
testbed/README.md.

`up` starts a cluster, configures it, waits until it settles, checks it and stops it.
`run` makes K runs of a scenario with seeds N, N+1, ...: each run starts a fresh cluster,
issues the planned client commands and faults (or carries out the scenario's steps, in
order; a step that fails is an error of the run), heals every fault, waits until the cluster
settles, takes a snapshot, stops the cluster and checks the run (testbed/checks.py). The
files of a run are in DIR/<scenario>-<seed>/ (summary.json, plan.json, events.jsonl, the
nodes' disks and logs). A run that cannot be carried out (the cluster does not start or
settle, a command of the test bed fails) is recorded as failed with its `error`, and the
next seed runs. `--resume` takes the summary of a run that has one instead of running it
again (one stamped with another commit or image is an error; a run without a summary,
cut short, is made again). `--campaign FILE` writes a `testbed` campaign record of the runs
(coverage/README.md) for scripts/inventory add-campaign; it records a committed tree.

Exit status: 0 when every run passed (for a self-test scenario: when the checks it expects
to fail failed in every run), 1 otherwise, 2 on a usage error or when some run could not be
carried out.
"""

from __future__ import annotations

import argparse
import datetime
import json
import shutil
import sys
import threading
import time
import xml.etree.ElementTree as ET
from pathlib import Path
from subprocess import TimeoutExpired
from typing import Any

if __package__ in (None, ""):  # run as a file (python3 -I path/to/this.py): import from the top level
    sys.path.insert(0, str(Path(__file__).resolve().parents[1]))

from difftest.run import campaign_commit  # noqa: E402
from testbed import checks, trace, workload  # noqa: E402
from testbed.faults import FenceService, Injector, netem_works  # noqa: E402
from testbed.lab import Lab, LabError, Node  # noqa: E402
from testbed.probe import Probes  # noqa: E402

ROOT = Path(__file__).resolve().parents[1]
DEFAULT_OUT = ROOT / ".lake" / "testbed" / "runs"
OP_TIMEOUT = 60.0

RESOURCES = [
    '<primitive id="fence" class="stonith" type="fence_testbed">'
    '<instance_attributes id="fence-ia"><nvpair id="fence-hosts" name="pcmk_host_list" value="{hosts}"/>'
    '</instance_attributes><operations><op id="fence-mon" name="monitor" interval="60s"/></operations>'
    '</primitive>',
    *(f'<primitive id="{p}" class="ocf" provider="testbed" type="Probe"><operations>'
      f'<op id="{p}-mon" name="monitor" interval="10s" timeout="20s"/></operations></primitive>'
      for p in ("p1", "p2")),
    '<clone id="c1"><primitive id="pc" class="ocf" provider="testbed" type="Probe"><operations>'
    '<op id="pc-mon" name="monitor" interval="10s" timeout="20s"/></operations></primitive></clone>',
]
PROPERTIES = {"stonith-enabled": "true", "stonith-timeout": "40s",
              "cluster-recheck-interval": "1min"}


def log(msg: str) -> None:
    print(f"{datetime.datetime.now(datetime.UTC):%H:%M:%S} testbed: {msg}", flush=True)


# ---- cluster state ----

def cluster_view(lab: Lab, n: Node) -> tuple[str | None, set[str | None]] | None:
    """(DC, nodes online) as node n sees them, or None if it cannot tell."""
    try:
        p = lab.exec(n, ["crm_mon", "-1", "--output-as=xml"], timeout=20)
    except (TimeoutExpired, LabError):
        return None
    try:
        root = ET.fromstring(p.stdout)
    except ET.ParseError:
        return None
    dc = root.find(".//current_dc")
    name = dc.get("name") if dc is not None and dc.get("present") == "true" else None
    return name, {e.get("name") for e in root.iter("node") if e.get("online") == "true"}


def settled(lab: Lab) -> bool:
    names = {n.name for n in lab.nodes}
    views = [cluster_view(lab, n) for n in lab.nodes]
    dcs = {v[0] for v in views if v is not None and v[1] == names}
    if len(dcs) != 1 or None in dcs or any(v is None or v[1] != names for v in views):
        return False
    dc = lab.node(dcs.pop() or "")
    try:
        p = lab.exec(dc, ["crmadmin", "-S", dc.name], timeout=20)
    except (TimeoutExpired, LabError):
        return False
    return "S_IDLE" in p.stdout + p.stderr


def wait_settled(lab: Lab, timeout: float, rounds: int = 2) -> bool:
    """Waits until the cluster is settled in `rounds` consecutive polls."""
    deadline, ok = time.monotonic() + timeout, 0
    while time.monotonic() < deadline:
        ok = ok + 1 if settled(lab) else 0
        if ok >= rounds:
            return True
        time.sleep(3)
    return False


def configure(lab: Lab, properties: dict[str, str] | None = None) -> None:
    """Sets the cluster properties (PROPERTIES, overridden by `properties`) and creates the
    resources."""
    n = lab.nodes[0]

    def run_ok(argv: list[str], what: str) -> None:
        try:
            p = lab.exec(n, argv)
        except TimeoutExpired as e:
            raise LabError(f"{what}: no answer within {e.timeout} s") from e
        if p.returncode:
            raise LabError(f"{what}: {p.stderr.strip()}")

    for name, value in {**PROPERTIES, **(properties or {})}.items():
        run_ok(["crm_attribute", "-t", "crm_config", "-n", name, "-v", value], f"setting {name}")
    hosts = " ".join(m.name for m in lab.nodes)
    for xml in RESOURCES:
        run_ok(["cibadmin", "--create", "--scope", "resources", "--xml-text",
                xml.format(hosts=hosts)], "creating a resource")


def query_attr(lab: Lab, n: Node, name: str, host: str | None = None) -> list[list[str | None]]:
    """[host, value] pairs of attribute `name` as node n's attribute manager gives them (of
    every host, or of `host`); [["?", "exit <status>"]] when its answer cannot be read."""
    where = ["-N", host] if host else ["-A"]
    p = lab.exec(n, ["attrd_updater", "-n", name, "-Q", *where, "--output-as=xml"], timeout=30)
    try:
        root = ET.fromstring(p.stdout)
    except ET.ParseError:
        return [["?", f"exit {p.returncode}"]]
    return sorted([e.get("host"), e.get("value")] for e in root.iter("attribute"))


def take_snapshot(lab: Lab, attrs: list[str]) -> dict[str, Any]:
    snap: dict[str, Any] = {}
    for n in lab.nodes:
        s: dict[str, Any] = {"daemons": [], "attrs": {}}
        snap[n.name] = s
        if not n.running:
            continue
        try:
            for d in checks.DAEMONS:
                pattern = "^pacemakerd" if d == "pacemakerd" else f"libexec/pacemaker/{d}( |$)"
                argv = ["pgrep", "-x", d] if d == "pacemakerd" else ["pgrep", "-f", pattern]
                if lab.exec(n, argv, timeout=10).returncode == 0:
                    s["daemons"].append(d)
            s["crm_mon"] = lab.exec(n, ["crm_mon", "-1", "--output-as=xml"], timeout=30).stdout
            s["cib"] = lab.exec(n, ["cibadmin", "-Q", "-l"], timeout=30).stdout
            for a in attrs:
                s["attrs"][a] = query_attr(lab, n, a)
        except TimeoutExpired:
            s["error"] = "timeout while taking the snapshot"
        except LabError as e:  # the node went down meanwhile
            s["error"] = f"while taking the snapshot: {e}"
    return snap


# ---- one run ----

def issue(lab: Lab, rec: trace.Recorder, i: int, node: str, op: str, argv: list[str]) -> int | None:
    """Runs one client command, recorded as op-start and op-end; returns its exit status, or
    None when it timed out or could not run."""
    n = lab.node(node)
    rec.event("driver", "op-start", op_id=i, node=n.name, op=op, argv=argv)
    try:
        p = lab.exec(n, argv, timeout=OP_TIMEOUT)
    except TimeoutExpired:
        rec.event("driver", "op-end", op_id=i, node=n.name, rc=None, timeout=True)
        return None
    except LabError as e:
        rec.event("driver", "op-end", op_id=i, node=n.name, rc=None, error=str(e))
        return None
    rec.event("driver", "op-end", op_id=i, node=n.name, rc=p.returncode,
              stdout=p.stdout[-2000:], stderr=p.stderr[-2000:])
    return int(p.returncode)


def client(lab: Lab, rec: trace.Recorder, ops: list[tuple[int, dict[str, Any]]], start: float) -> None:
    for i, op in ops:
        delay = start + op["at"] - time.monotonic()
        if delay > 0:
            time.sleep(delay)
        issue(lab, rec, i, op["node"], op["op"], op["argv"])


STEP_POLL = 2.0
LOG_POLL = 0.1  # a log line is cheap to look for, and the steps after it may be in a hurry


def pacemaker_log(n: Node) -> Path:
    """Node n's pacemaker.log, as the driver sees it on the node's disk."""
    return n.disk / "var-log" / "pacemaker" / "pacemaker.log"


def log_sizes(lab: Lab) -> dict[str, int]:
    """How long each node's pacemaker.log is now (0 when there is none yet)."""
    sizes = {}
    for n in lab.nodes:
        try:
            sizes[n.name] = pacemaker_log(n).stat().st_size
        except FileNotFoundError:
            sizes[n.name] = 0
    return sizes


def logged(lab: Lab, node: str, since: int, daemon: str, text: str) -> bool:
    """Whether a line of `daemon` whose message contains `text` was written to the node's
    pacemaker.log after its first `since` bytes (lines read as testbed/trace.py reads them)."""
    try:
        with open(pacemaker_log(lab.node(node)), "rb") as f:
            f.seek(since)
            new = f.read().decode("utf-8", "replace")
    except FileNotFoundError:
        return False
    return any((m := trace.PCMK_LINE.match(line)) is not None and m["prog"] == daemon
               and text in m["msg"] for line in new.splitlines())


def step_condition(lab: Lab, step: dict[str, Any], since: dict[str, int] | None = None) -> bool:
    """Whether the condition a wait step waits for holds now (testbed/workload.py); `since`
    gives the lengths of the logs when the step before began, for a wait of kind log."""
    what = step["wait"]
    if what == "log":
        return logged(lab, step["node"], (since or {}).get(step["node"], 0), step["daemon"], step["text"])
    if what == "attribute":
        try:
            got = query_attr(lab, lab.node(step["node"]), step["name"], step["host"])
        except (TimeoutExpired, LabError):
            return False
        return got == [[step["host"], step["value"]]]
    x = step["node"]
    if what == "node-offline":
        seers = [n for n in lab.nodes if n.name != x and n.running and not n.frozen()]
        views = [cluster_view(lab, n) for n in seers]
        return bool(seers) and all(v is not None and x not in v[1] for v in views)
    views = [cluster_view(lab, n) for n in lab.nodes]  # node-online
    return all(v is not None and x in v[1] for v in views)


def run_steps(lab: Lab, rec: trace.Recorder, inj: Injector, steps: list[dict[str, Any]],
              probes: Probes | None = None) -> list[dict[str, Any]]:
    """Carries out a scenario's steps in order (testbed/workload.py); returns the faults that
    were injected. A command with another exit status than the step's, or a wait that times
    out, raises LabError: the run cannot reproduce what the steps set up. A stop at a point
    goes through `probes` (testbed/probe.py)."""
    probes = Probes() if probes is None else probes
    injected: list[dict[str, Any]] = []
    armed: set[str] = set()  # stops at a point asked for that have not happened
    in_effect: dict[str, dict[str, Any]] = {}
    background: dict[int, tuple[threading.Thread, list[int | None]]] = {}
    sizes = previous = log_sizes(lab)

    def ended(i: int, cmd: dict[str, Any], rc: int | None) -> None:
        allowed = workload.allowed_statuses(cmd)
        if rc not in allowed:
            raise LabError(f"step {i}: {' '.join(cmd['command'])} on {cmd['node']} "
                           f"exited with {rc}, not {' or '.join(map(str, allowed))}")

    try:
        for i, step in enumerate(steps):
            previous, sizes = sizes, log_sizes(lab)
            rec.event("driver", "step-start", step=i, **step)
            if "command" in step and step.get("background"):
                result: list[int | None] = []
                t = threading.Thread(target=in_background, args=(lab, rec, i, step, result), daemon=True)
                t.start()
                background[i] = (t, result)
            elif "command" in step:
                ended(i, step, issue(lab, rec, i, step["node"], "step", step["command"]))
            elif "fault" in step and "point" in step["fault"]:
                f = dict(step["fault"])
                handle = str(f.get("name", f["id"]))
                probes.arm(handle, f)
                armed.add(handle)
                rec.event("driver", "probe-armed", fault=f)
                in_effect[handle] = f
            elif "fault" in step:
                f = dict(step["fault"])
                inj.inject(f)
                injected.append(f)
                in_effect[str(f.get("name", f["id"]))] = f
            elif "heal" in step:
                f = in_effect[step["heal"]]
                if "point" in f:
                    probes.check_held(step["heal"])
                inj.heal(f)
                del in_effect[step["heal"]]
            elif step["wait"] == "stopped":
                f = in_effect[step["stop"]]
                node, begun = probes.wait_stopped(step["stop"], float(step["timeout"]))
                armed.discard(step["stop"])
                if node not in f["nodes"]:
                    raise LabError(f"step {i}: {f['daemon']} stopped on {node}, "
                                   f"not one of {f['nodes']}")
                f["node"] = node
                rec.event("driver", "fault", begun=begun, **f)
                injected.append(f)
            elif step["wait"] == "settled":
                if not wait_settled(lab, float(step["timeout"])):
                    raise LabError(f"step {i}: the cluster did not settle within {step['timeout']} s")
            elif step["wait"] == "command":
                t, result = background[step["of"]]
                t.join(timeout=float(step["timeout"]))
                if t.is_alive():  # left in `background`, for the join below
                    raise LabError(f"step {i}: the command of step {step['of']} did not end "
                                   f"within {step['timeout']} s")
                del background[step["of"]]
                ended(step["of"], steps[step["of"]], result[0] if result else None)
            else:
                wait_for(lab, i, step, previous)
            rec.event("driver", "step-end", step=i)
        for handle, f in in_effect.items():  # stops heal_all will end: still held?
            if "point" in f:
                probes.check_held(handle)
    finally:
        for handle in armed:  # a run that failed before the stop: the helper detaches
            probes.cancel(handle)
        # A run that failed: let its commands end before the lab goes, first letting paused
        # daemons go on (a command may wait for one, and pacemakerd would kill it).
        if background:
            for f in in_effect.values():
                if f["id"] == "delay" and "daemon" in f and "node" in f:
                    try:
                        inj.heal(f)
                    except (LabError, OSError, TimeoutExpired) as e:
                        rec.event("driver", "fault-error", what="heal", fault=f, error=str(e))
        for t, _ in background.values():
            t.join(timeout=OP_TIMEOUT + 10)
    return injected


def in_background(lab: Lab, rec: trace.Recorder, i: int, step: dict[str, Any],
                  result: list[int | None]) -> None:
    """Runs the command of background step i; its exit status goes to `result` (None when
    it did not end normally)."""
    try:
        result.append(issue(lab, rec, i, step["node"], "step", step["command"]))
    except Exception:  # noqa: BLE001 (any failure of the thread is the command's failure)
        result.append(None)


def wait_for(lab: Lab, i: int, step: dict[str, Any], since: dict[str, int]) -> None:
    """Polls the condition of wait step i until it holds; LabError when it times out."""
    deadline = time.monotonic() + float(step["timeout"])
    poll = LOG_POLL if step["wait"] == "log" else STEP_POLL
    while not step_condition(lab, step, since):
        if time.monotonic() >= deadline:
            raise LabError(f"step {i}: wait {step['wait']} did not hold within {step['timeout']} s")
        time.sleep(poll)


def execute(lab: Lab, rec: trace.Recorder, inj: Injector, plan: dict[str, Any],
            probes: Probes | None = None) -> list[dict[str, Any]]:
    """Issues the plan's commands and faults, or carries out its steps; returns the faults
    that were injected."""
    if plan.get("steps"):
        return run_steps(lab, rec, inj, plan["steps"], probes)
    start = time.monotonic()
    by_node: dict[str, list[tuple[int, dict[str, Any]]]] = {}
    for i, op in enumerate(plan["ops"]):
        by_node.setdefault(op["node"], []).append((i, op))
    threads = [threading.Thread(target=client, args=(lab, rec, ops, start), daemon=True)
               for ops in by_node.values()]
    for t in threads:
        t.start()
    actions = []
    for f in plan["faults"]:
        actions.append((f["at"], 0, "inject", f))
        actions.append((f["at"] + f["duration"], 1, "heal", f))
    actions.sort(key=lambda a: (a[0], a[1]))
    injected = []
    for at, _, what, f in actions:
        delay = start + at - time.monotonic()
        if delay > 0:
            time.sleep(delay)
        try:
            if what == "inject":
                inj.inject(f)
                injected.append(f)
            elif f in injected:
                inj.heal(f)
        except (LabError, OSError, TimeoutExpired) as e:
            rec.event("driver", "fault-error", what=what, fault=f, error=str(e))
    for t in threads:
        t.join(timeout=OP_TIMEOUT + 30)
    return injected


def one_run(s: dict[str, Any], seed: int, out: Path, resume: bool = False,
            stamp: dict[str, str] | None = None) -> dict[str, Any]:
    """Makes one run and returns its summary, also written to summary.json. A run that cannot
    be carried out (LabError, OSError, a timeout of the test bed) fails with its `error`.

    `stamp` (the commit and the image, where known) is written into the summary. With
    `resume`, a run that has a summary is taken from it, if its stamp is the same (a
    resumed series records one tree), and a run that was interrupted before it had one is
    made again."""
    run_dir = out / f"{s['name']}-{seed}"
    stamp = stamp or {}
    if resume and (run_dir / "summary.json").exists():
        summary: dict[str, Any] = json.loads((run_dir / "summary.json").read_text(encoding="utf-8"))
        for k in ("commit", "image"):
            if summary.get(k) != stamp.get(k):
                raise LabError(f"{run_dir.name} was run with {k} {summary.get(k)}, not {stamp.get(k)}")
        log(f"{run_dir.name}: resumed ({'PASS' if summary['passed'] else 'FAIL'})")
        return summary
    if resume and run_dir.exists():
        log(f"{run_dir.name}: interrupted before; running it again")
        shutil.rmtree(run_dir)
    if run_dir.exists():
        raise LabError(f"{run_dir} exists; remove it, choose another --out, or --resume")
    run_dir.mkdir(parents=True)
    started = datetime.datetime.now(datetime.UTC)
    summary = {"scenario": s["name"], "seed": seed, "target": s.get("target"),
               "started": started.isoformat(), **stamp}
    snap: dict[str, Any] = {}
    quiesced = False
    try:
        snap, quiesced = carry_out(s, seed, run_dir, summary)
    except (LabError, OSError, TimeoutExpired) as e:
        summary.update(error=str(e) or type(e).__name__, passed=False)
        log(f"{run_dir.name}: ERROR: {summary['error']}")
    nodes: list[str] = summary.get("nodes", [])
    events: list[dict[str, Any]] = []
    try:
        if nodes:  # the trace of whatever the run did, error or not
            events = trace.collect(run_dir, nodes, started)
            summary["events"] = len(events)
    except OSError as e:
        summary.update(error=summary.get("error") or f"collecting the trace: {e}", passed=False)
    if "error" not in summary:
        results = checks.run_all(run_dir, nodes, events, snap, quiesced)
        expect = set(s.get("expect_failure", []))
        failed = sorted(k for k, r in results.items() if not r["ok"])
        summary.update(checks=results, failed_checks=failed,
                       passed=expect <= set(failed) if expect else not failed)
        log(f"{run_dir.name}: {'PASS' if summary['passed'] else 'FAIL'}"
            f" (failed checks: {', '.join(failed) or 'none'}; {len(events)} events)")
    (run_dir / "summary.json").write_text(json.dumps(summary, indent=1) + "\n")
    return summary


def carry_out(s: dict[str, Any], seed: int, run_dir: Path,
              summary: dict[str, Any]) -> tuple[dict[str, Any], bool]:
    """Boots the cluster, runs the plan, heals, settles and takes the snapshot; returns the
    snapshot and whether the cluster settled. Adds to `summary` as it goes: `nodes` as soon
    as the lab exists, so that a run that ends in an error still has its trace collected."""
    plan = workload.plan(s, seed)
    lab = Lab(run_dir, nodes=len(plan["nodes"]), env=s.get("env", {}),
              two_node=s.get("two_node", False))
    rec = trace.Recorder(run_dir / "driver.jsonl")
    fence = None
    try:
        lab.setup()
        summary["nodes"] = [n.name for n in lab.nodes]
        (lab.ctl / "nodes").write_text("\n".join(plan["nodes"]) + "\n")
        netem = netem_works(lab)
        skipped = []
        if not netem:
            skipped = [f for f in plan["faults"] if f["id"] == "delay"]
            plan["faults"] = [f for f in plan["faults"] if f["id"] != "delay"]
        (run_dir / "plan.json").write_text(json.dumps({**plan, "skipped": skipped}, indent=1) + "\n")
        summary.update(netem=netem, skipped_faults=[f["id"] for f in skipped])
        fence = FenceService(lab, rec)
        fence.start()
        inj = Injector(lab, rec, fence, netem)
        log(f"{run_dir.name}: booting {len(lab.nodes)} nodes")
        for n in lab.nodes:
            lab.boot(n)
            rec.event("driver", "power", node=n.name, state="on", reason="start")
        if not wait_settled(lab, 240):
            raise LabError("the cluster did not settle after start")
        configure(lab, s.get("properties"))
        if not wait_settled(lab, 120):
            raise LabError("the cluster did not settle after configuration")
        inj.snapshot()
        if plan.get("steps"):
            log(f"{run_dir.name}: {len(plan['steps'])} steps")
        else:
            log(f"{run_dir.name}: {len(plan['ops'])} commands, {len(plan['faults'])} faults "
                f"over {plan['duration']} s")
        rec.event("driver", "activity-start")
        probes = Probes()
        try:
            injected = execute(lab, rec, inj, plan, probes)
        finally:
            if probes.ids:  # the helper's bpftrace, for the campaign
                summary["bpftrace"] = probes.version()
        rec.event("driver", "activity-end")
        inj.heal_all()
        quiesced = wait_settled(lab, float(s.get("quiesce_timeout", 180)))
        time.sleep(6)  # the longest dampening delay of the workload
        # the cluster may have moved meanwhile: it must still be settled for the snapshot
        quiesced = quiesced and wait_settled(lab, 60)
        attrs = sorted(set(s.get("attributes", ["a1", "a2", "a3"]))
                       | {f"r-{a}" for a in s.get("attributes", ["a1", "a2", "a3"])})
        snap = take_snapshot(lab, attrs)
        (run_dir / "snapshot.json").write_text(json.dumps(snap, indent=1) + "\n")
        summary["faults"] = sorted({f["id"] for f in injected})
    finally:
        try:
            if fence is not None:
                fence.close()
            lab.teardown()
        finally:
            rec.event("driver", "stopped")
            rec.close()
    return snap, quiesced


def campaign(s: dict[str, Any], summaries: list[dict[str, Any]], commit: str, image: str | None) -> dict[str, Any]:
    record = {
        "date": datetime.date.today().isoformat(),
        "kind": "testbed",
        "area": s["target"].split("/")[0],
        "targets": [s["target"]],
        "commit": commit,
        "pacemaker": "2.1.11",
        "params": {
            "scenario": s["name"],
            "faults": sorted({f for r in summaries for f in r.get("faults", [])}),
            "workload": workload.workload_names(s),
            "runs": len(summaries),
            "seeds": [r["seed"] for r in summaries],
        },
        "result": {
            "events": sum(r.get("events", 0) for r in summaries),
            "passed": sum(1 for r in summaries if r["passed"]),
            "failed": sum(1 for r in summaries if not r["passed"]),
        },
    }
    bpftrace = sorted({r["bpftrace"] for r in summaries if "bpftrace" in r})
    if bpftrace:  # the host's helper stopped daemons at points (testbed/probe.py)
        record["params"]["bpftrace"] = bpftrace
    errors = sum(1 for r in summaries if "error" in r)
    if errors:  # runs that could not be carried out, among the failed ones
        record["result"]["errors"] = errors
    if image:
        record["image"] = image
    return record


def main(argv: list[str] | None = None) -> int:
    ap = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    sub = ap.add_subparsers(dest="cmd", required=True)
    up = sub.add_parser("up", help="start, configure, check and stop a cluster")
    up.add_argument("--nodes", type=int, default=3)
    up.add_argument("--out", type=Path, default=DEFAULT_OUT)
    up.add_argument("--hold", type=float, default=0, help="seconds to keep it running")
    up.add_argument("--selftest-sanitizer", action="store_true",
                    help="also run a program with a signed and a heap overflow on node1; the sanitizer "
                         "check must see both")
    r = sub.add_parser("run", help="runs of a scenario")
    r.add_argument("scenario")
    r.add_argument("--seed", type=int, default=0)
    r.add_argument("--runs", type=int, default=1)
    r.add_argument("--out", type=Path, default=DEFAULT_OUT)
    r.add_argument("--resume", action="store_true",
                   help="take the summary of a run that has one instead of running it again")
    r.add_argument("--campaign", type=Path, help="write a testbed campaign record here")
    r.add_argument("--commit", help="commit that runs, where git cannot tell (with --campaign)")
    r.add_argument("--image", help="oracle image tag to record (with --campaign)")
    args = ap.parse_args(argv)

    if args.cmd == "up":
        return cmd_up(args)
    try:
        s = workload.load(args.scenario)
    except (workload.ScenarioError, ValueError) as e:
        print(f"testbed: {e}", file=sys.stderr)
        return 2
    commit = args.commit
    if args.campaign:
        if s.get("expect_failure") or not s.get("target"):
            print("testbed: --campaign: a self-test scenario is not recorded", file=sys.stderr)
            return 2
        try:
            commit = campaign_commit(commit)
        except ValueError as e:
            print(f"testbed: --campaign: {e}", file=sys.stderr)
            return 2
    stamp = {k: v for k, v in (("commit", commit), ("image", args.image)) if v}
    summaries = []
    for seed in range(args.seed, args.seed + args.runs):
        try:
            summaries.append(one_run(s, seed, args.out, args.resume, stamp))
        except (LabError, OSError) as e:  # the run's directory or its summary: stop the series
            print(f"testbed: run {seed}: {e}", file=sys.stderr)
            return 2
    passed = sum(1 for x in summaries if x["passed"])
    errors = [x["seed"] for x in summaries if "error" in x]
    log(f"{s['name']}: {passed}/{len(summaries)} runs passed"
        + (f"; seeds {errors} could not be carried out" if errors else ""))
    if args.campaign:
        args.campaign.write_text(json.dumps(campaign(s, summaries, commit, args.image), indent=2) + "\n")
    return 2 if errors else 0 if passed == len(summaries) else 1


OVERFLOW_C = """#include <stdlib.h>
int main(int argc, char **argv) {
    int big = 2147483647;
    char *p = malloc(4);
    (void) argv;
    big += argc;  /* UBSan */
    p[4] = (char) big;  /* AddressSanitizer: ends the program */
    free(p);
    return 0;
}
"""
SELFTEST_REPORTS = {"asan": "heap-buffer-overflow", "ubsan": "signed integer overflow"}


def selftest_sanitizer(lab: Lab) -> bool:
    """A signed overflow and a heap overflow in one program, built with both sanitizers as the
    daemons are and run with a node's environment, must each leave a report that the check
    finds; the reports are then moved out of the way so that they do not count against the
    daemons."""
    n = lab.nodes[0]
    logs = n.disk / "var-log"
    (logs / "sanitizer-selftest.c").write_text(OVERFLOW_C)
    exe = "/tmp/overflow"
    p = lab.exec(n, ["cc", "-fsanitize=address,undefined", "-g", "-o", exe,
                     "/var/log/sanitizer-selftest.c"])
    if p.returncode:
        log(f"selftest-sanitizer: cannot build: {p.stderr.strip()}")
        return False
    lab.exec(n, [exe])
    _, details = checks.sanitizer(lab.dir, [n.name])
    ok = True
    for kind, text in SELFTEST_REPORTS.items():
        found = [d for d in details if f" {kind}." in d and text in d]
        ok = ok and bool(found)
        log(f"selftest-sanitizer: the check {'found' if found else 'did NOT find'} the {kind} "
            f"report: {found[:1]}")
        for f in (logs / "sanitizer").glob(f"{kind}.*"):
            if text in f.read_text(errors="replace"):
                f.rename(logs / f"selftest-{f.name}")
    return ok


def cmd_up(args: argparse.Namespace) -> int:
    run_dir = args.out / f"up-{int(time.time())}"
    lab = Lab(run_dir, nodes=args.nodes)
    try:
        lab.setup()
        rec = trace.Recorder(run_dir / "driver.jsonl")
        fence = FenceService(lab, rec)
        fence.start()
        for n in lab.nodes:
            lab.boot(n)
        ok = wait_settled(lab, 240)
        log(f"settled after start: {ok}")
        if ok:
            configure(lab)
            ok = wait_settled(lab, 120)
            log(f"settled after configuration: {ok}")
        for n in lab.nodes:
            view = cluster_view(lab, n)
            log(f"{n.name}: DC and online nodes: {view}")
        if args.hold:
            time.sleep(args.hold)
        snap = take_snapshot(lab, ["a1"])
        names = [n.name for n in lab.nodes]
        for name, fn in (("single-dc", checks.single_dc), ("cib-agree", checks.cib_agree)):
            res = fn(names, snap)
            ok = ok and res[0]
            log(f"{name}: {res}")
        if args.selftest_sanitizer:
            ok = selftest_sanitizer(lab) and ok
        res = checks.sanitizer(run_dir, names)
        ok = ok and res[0]
        log(f"sanitizer: {res}")
        fence.close()
        rec.close()
        return 0 if ok else 1
    except (LabError, OSError, TimeoutExpired) as e:
        print(f"testbed: {e}", file=sys.stderr)
        return 2
    finally:
        lab.teardown()
        log(f"files in {run_dir}")


if __name__ == "__main__":
    sys.exit(main())
