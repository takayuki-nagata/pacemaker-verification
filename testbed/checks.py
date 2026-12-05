# SPDX-License-Identifier: GPL-2.0-or-later
"""Checks of a run made from outside, without a model of Pacemaker.

Each check returns (ok, details). A run passes when every check passes. The checks read
the run directory (sanitizer logs, cores), the merged trace (events.jsonl) and the final
snapshot the driver took after every fault had healed and the cluster had settled.

    sanitizer       no AddressSanitizer or UBSan report from any process
    crash           no subdaemon exited unexpectedly (respawns on a node within 120 s after a
                    daemon was killed there on purpose are expected), no core file, and every
                    daemon runs at the end
    bad-news        no log line of the kinds that mean an internal error (crit, election
                    storms, assertions, I_ERROR); lost connections, and the controller's
                    recovery after losing the CIB manager, on a node within 120 s after a
                    daemon was killed there are expected. CIB digest mismatches, which the
                    CIB manager repairs by resending its CIB, are counted, not failed
    single-dc       at the end every node sees every node online and the same DC
    cib-agree       at the end every node has the same CIB (version and content)
    attrd-converge  at the end every node gives the same value of every attribute used
    exclusive       no primitive was active on two nodes at once: a start counts from when
                    it begins until a stop ends successfully or the node is powered off,
                    which the test bed does for real when it fences
    quiesce         the cluster settled (S_IDLE, all nodes online) after the faults healed

`error:` lines are counted in the summary but are not a failure by themselves: several are
expected under injected faults.
"""

from __future__ import annotations

import re
import xml.etree.ElementTree as ET
from collections import defaultdict
from pathlib import Path

DAEMONS = ("pacemakerd", "pacemaker-attrd", "pacemaker-based", "pacemaker-controld",
           "pacemaker-execd", "pacemaker-fenced", "pacemaker-schedulerd")
RESPAWN = re.compile(r"Respawning (\S+) subdaemon after unexpected exit")
BAD_NEWS = [re.compile(p) for p in (
    r"Election storm",
    r"We appear to be in an election loop",
    r"share the same cluster nodeid",
    r"Assertion .* failed",
    r"Triggered fatal assertion",
    r"I_ERROR",
    r"Shutting down cluster resource manager due to unrecoverable",
)]
# After an injected daemon-crash the other subdaemons of that node may lose their connection
# to it, exit and be respawned (or the node be fenced): expected for this long, on that node.
CASCADE_NS = 120 * 1_000_000_000
CASCADE_NEWS = re.compile(r"Lost connection to |Connection to .* (closed|lost)|shutting down"
                          r"|I_ERROR.*handle_cib_disconnect")
# The CIB manager compares digests with its peers and, when they differ, logs this and
# resends its CIB to them: the designed repair, expected after partitions and rejoins.
# Counted in the summary; whether the CIBs agree in the end is cib-agree's question.
CIB_RESYNC = re.compile(r"Local CIB .* differs from ")
VOLATILE_CIB_ATTRS = ("cib-last-written", "update-origin", "update-client", "update-user",
                      "execution-date", "have-quorum")
PRIMITIVES = ("p1", "p2")


def sanitizer(run_dir: Path, nodes: list[str]) -> tuple[bool, list[str]]:
    found = []
    for n in nodes:
        for p in sorted((run_dir / n / "var-log" / "sanitizer").glob("*")):
            if p.is_file() and p.stat().st_size > 0:
                head = p.read_text(errors="replace").strip().splitlines()[:3]
                found.append(f"{n}: {p.name}: {' | '.join(head)}")
    return not found, found


def cascades(events: list[dict]) -> list[tuple[str, int, int]]:
    """(node, from, to): the windows after each injected daemon-crash."""
    return [(ev["node"], ev["t"], ev["t"] + CASCADE_NS) for ev in events
            if ev.get("src") == "driver" and ev.get("type") == "fault" and ev.get("id") == "daemon-crash"]


def in_cascade(windows: list[tuple[str, int, int]], node: str, t: int) -> bool:
    return any(n == node and lo <= t <= hi for n, lo, hi in windows)


def crash(run_dir: Path, nodes: list[str], events: list[dict], snapshot: dict) -> tuple[bool, list[str]]:
    """Unexpected respawns: a respawn counts unless it is on a node within the window after an
    injected daemon-crash there (the killed daemon, or another one that lost it)."""
    allowed: dict[tuple[str, str], int] = defaultdict(int)
    windows = cascades(events)
    seen: dict[tuple[str, str], int] = defaultdict(int)
    for ev in events:
        if ev.get("type") == "log" and ev.get("src", "").endswith("/pacemakerd"):
            m = RESPAWN.search(ev.get("msg", ""))
            if m:
                node = ev["src"].split("/")[0]
                if in_cascade(windows, node, ev["t"]):
                    allowed[(node, m.group(1))] += 1
                seen[(node, m.group(1))] += 1
    problems = [f"{n}: {d} exited unexpectedly {k} time(s), {allowed[(n, d)]} killed on purpose"
                for (n, d), k in sorted(seen.items()) if k > allowed[(n, d)]]
    for n in nodes:
        for p in sorted((run_dir / n / "var-lib-pacemaker" / "cores").glob("*")):
            problems.append(f"{n}: core file {p.name}")
        missing = [d for d in DAEMONS if d not in snapshot.get(n, {}).get("daemons", [])]
        if missing:
            problems.append(f"{n}: not running at the end: {', '.join(missing)}")
    return not problems, problems


def bad_news(events: list[dict]) -> tuple[bool, list[str], int, int]:
    found, errors, resyncs = [], 0, 0
    windows = cascades(events)
    for ev in events:
        if ev.get("type") != "log":
            continue
        if ev.get("sev") == "error":
            errors += 1
        msg = ev.get("msg", ev.get("raw", ""))
        if CIB_RESYNC.search(msg):
            resyncs += 1
            continue
        if CASCADE_NEWS.search(msg) and in_cascade(windows, ev["src"].split("/")[0], ev.get("t", 0)):
            continue
        if ev.get("sev") in ("crit", "alert", "emerg") or any(p.search(msg) for p in BAD_NEWS):
            found.append(f"{ev['src']}: {ev.get('sev', '?')}: {msg[:200]}")
    return not found, found[:50], errors, resyncs


def _xml(text: str) -> ET.Element | None:
    try:
        return ET.fromstring(text)
    except ET.ParseError:
        return None


def single_dc(nodes: list[str], snapshot: dict) -> tuple[bool, list[str]]:
    problems, dcs = [], set()
    for n in nodes:
        root = _xml(snapshot.get(n, {}).get("crm_mon", ""))
        if root is None:
            problems.append(f"{n}: no crm_mon output")
            continue
        dc = root.find(".//current_dc")
        name = dc.get("name") if dc is not None and dc.get("present") == "true" else None
        dcs.add(name)
        online = {e.get("name") for e in root.iter("node") if e.get("online") == "true"}
        if set(nodes) - online:
            problems.append(f"{n}: sees offline: {', '.join(sorted(set(nodes) - online))}")
    if len(dcs) != 1 or None in dcs:
        problems.append(f"DCs seen: {sorted(str(d) for d in dcs)}")
    return not problems, problems


def _canonical(e: ET.Element) -> str:
    attrs = {k: v for k, v in e.attrib.items() if k not in VOLATILE_CIB_ATTRS}
    inner = "".join(_canonical(c) for c in sorted(e, key=lambda c: (c.tag, c.get("id", ""))))
    return f"<{e.tag} {sorted(attrs.items())}>{inner}</{e.tag}>"


def cib_agree(nodes: list[str], snapshot: dict) -> tuple[bool, list[str]]:
    versions, contents, problems = {}, {}, []
    for n in nodes:
        root = _xml(snapshot.get(n, {}).get("cib", ""))
        if root is None:
            problems.append(f"{n}: no CIB")
            continue
        versions[n] = tuple(root.get(k) for k in ("admin_epoch", "epoch", "num_updates"))
        contents[n] = _canonical(root)
    if len(set(versions.values())) > 1:
        problems.append(f"versions differ: {versions}")
    if len(set(contents.values())) > 1:
        problems.append("contents differ between " + ", ".join(sorted(contents)))
    return not problems, problems


def attrd_converge(nodes: list[str], snapshot: dict) -> tuple[bool, list[str]]:
    problems = []
    names = sorted({a for n in nodes for a in snapshot.get(n, {}).get("attrs", {})})
    for a in names:
        views = {n: tuple(sorted(map(tuple, snapshot.get(n, {}).get("attrs", {}).get(a, []))))
                 for n in nodes}
        if len(set(views.values())) > 1:
            problems.append(f"{a}: " + "; ".join(f"{n}={list(v)}" for n, v in views.items()))
    return not problems, problems


def exclusive(events: list[dict]) -> tuple[bool, list[str]]:
    """Overlapping activity of a primitive on two nodes, from the ledger and power events."""
    active: dict[str, dict[str, int]] = defaultdict(dict)  # rsc -> node -> since
    problems = []
    for ev in events:
        src, typ = ev.get("src"), ev.get("type")
        if typ == "ledger" and ev.get("rsc") in PRIMITIVES:
            rsc, node = ev["rsc"], ev["node"]
            if ev.get("op") == "start" and ev.get("phase") == "begin":
                others = [m for m in active[rsc] if m != node]
                if others:
                    problems.append(f"{rsc}: start on {node} at {ev['t']} while active on "
                                    f"{', '.join(others)}")
                active[rsc].setdefault(node, ev["t"])
            elif ev.get("op") == "stop" and ev.get("phase") == "end" and ev.get("rc") == 0:
                active[rsc].pop(node, None)
        elif src == "driver" and ((typ == "power" and ev.get("state") == "off")
                                  or (typ == "fault" and ev.get("id") == "crash-reboot")):
            for rsc in active:
                active[rsc].pop(ev["node"], None)
    return not problems, problems


def run_all(run_dir: Path, nodes: list[str], events: list[dict], snapshot: dict,
            quiesced: bool) -> dict:
    results = {}
    ok, d = sanitizer(run_dir, nodes)
    results["sanitizer"] = {"ok": ok, "details": d}
    ok, d = crash(run_dir, nodes, events, snapshot)
    results["crash"] = {"ok": ok, "details": d}
    ok, d, errors, resyncs = bad_news(events)
    results["bad-news"] = {"ok": ok, "details": d, "error_lines": errors, "cib_resyncs": resyncs}
    for name, fn in (("single-dc", single_dc), ("cib-agree", cib_agree),
                     ("attrd-converge", attrd_converge)):
        ok, d = fn(nodes, snapshot)
        results[name] = {"ok": ok, "details": d}
    ok, d = exclusive(events)
    results["exclusive"] = {"ok": ok, "details": d}
    results["quiesce"] = {"ok": quiesced, "details": [] if quiesced else ["did not settle"]}
    return results
