# SPDX-License-Identifier: GPL-2.0-or-later
"""The trace of a run: the driver's events, the agents' ledger and the daemons' logs.

During a run the driver appends its own events (commands, faults, fencing, power) to
`driver.jsonl` (Recorder). Afterwards `collect` merges them with the ledger of the Probe
agent and the log lines of every node into `events.jsonl`, ordered by time. Every event is
one JSON object with

    t     wall-clock time in nanoseconds since the epoch (all nodes share the kernel's clock)
    src   "driver", "ledger" or "<node>/<program>"
    type  the kind of event (see testbed/README.md)

and fields of its type. Log lines are kept whole (`msg`) with the parsed header; reducing
them to protocol events is left to the consumers of the trace.
"""

from __future__ import annotations

import calendar
import json
import re
import threading
import time
from pathlib import Path
from typing import Any

# Pacemaker's log file: "<Mon dd HH:MM:SS.mmm> <node> <daemon>[pid] (func[@file:line]) <tag> <sev>: <msg>"
PCMK_LINE = re.compile(
    r"(?P<ts>[A-Z][a-z]{2} [ \d]\d \d\d:\d\d:\d\d(?:\.\d+)?) (?P<host>\S+) (?P<prog>[\w.-]+)"
    r"\s*\[(?P<pid>\d+)\] \((?P<func>[^)@\s]*)(?:@(?P<loc>[^)]*))?\)\s+(?:(?P<tag>\S+)\s+)?"
    r"(?P<sev>trace|debug|info|notice|warning|error|crit|alert|emerg):\s?(?P<msg>.*)"
)
# corosync with `timestamp: hires`: "<Mon dd HH:MM:SS.mmm> <sev> [<subsys>] <msg>"
COROSYNC_LINE = re.compile(
    r"(?P<ts>[A-Z][a-z]{2} [ \d]\d \d\d:\d\d:\d\d(?:\.\d+)?) (?P<sev>\w+)\s+\[(?P<subsys>[^\]]+)\]\s?(?P<msg>.*)"
)
MONTHS = {m: i for i, m in enumerate(
    ("Jan", "Feb", "Mar", "Apr", "May", "Jun", "Jul", "Aug", "Sep", "Oct", "Nov", "Dec"), 1)}


def log_time(ts: str, year: int) -> int:
    """Nanoseconds since the epoch of a syslog-style UTC timestamp without a year."""
    mon, day, clock = ts.split()
    hms, _, frac = clock.partition(".")
    h, m, s = (int(x) for x in hms.split(":"))
    secs = calendar.timegm((year, MONTHS[mon], int(day), h, m, s, 0, 0, 0))
    return secs * 1_000_000_000 + int((frac + "000000000")[:9])


def parse_pacemaker_line(line: str, year: int) -> dict[str, Any] | None:
    m = PCMK_LINE.match(line)
    if not m:
        return None
    ev = {"t": log_time(m["ts"], year), "prog": m["prog"], "pid": int(m["pid"]),
          "func": m["func"], "sev": m["sev"], "msg": m["msg"]}
    if m["loc"]:
        ev["loc"] = m["loc"]
    return ev


def parse_corosync_line(line: str, year: int) -> dict[str, Any] | None:
    m = COROSYNC_LINE.match(line)
    if not m:
        return None
    return {"t": log_time(m["ts"], year), "prog": "corosync", "sev": m["sev"].lower(),
            "subsys": m["subsys"].strip(), "msg": m["msg"]}


class Recorder:
    """Appends the driver's events to a JSON-lines file, one line per event, thread-safe."""

    def __init__(self, path: Path):
        self.path = path
        self.lock = threading.Lock()
        self.f = path.open("a", encoding="utf-8")

    def event(self, src: str, type: str, **fields: Any) -> dict[str, Any]:
        ev = {"t": time.time_ns(), "mono": time.monotonic_ns(), "src": src, "type": type, **fields}
        with self.lock:
            self.f.write(json.dumps(ev, sort_keys=True) + "\n")
            self.f.flush()
        return ev

    def close(self) -> None:
        with self.lock:
            self.f.close()


def read_jsonl(path: Path) -> list[dict[str, Any]]:
    if not path.exists():
        return []
    out = []
    for line in path.read_text(encoding="utf-8", errors="replace").splitlines():
        line = line.strip()
        if line:
            try:
                out.append(json.loads(line))
            except json.JSONDecodeError:
                out.append({"type": "unparsed", "raw": line})
    return out


def node_log_events(node: str, disk: Path, year: int) -> list[dict[str, Any]]:
    """The log lines of a node's Pacemaker and corosync as events (unparsed lines kept raw)."""
    events = []
    for rel, parse in (("var-log/pacemaker/pacemaker.log", parse_pacemaker_line),
                       ("var-log/corosync/corosync.log", parse_corosync_line)):
        p = disk / rel
        if not p.exists():
            continue
        last_t = 0
        for line in p.read_text(encoding="utf-8", errors="replace").splitlines():
            ev = parse(line, year)
            if ev is None:  # a continuation: keep it, at the time of the line before
                ev = {"t": last_t, "prog": rel.split("/")[1], "raw": line}
            last_t = ev["t"]
            prog = ev.pop("prog")
            events.append({"src": f"{node}/{prog}", "type": "log", **ev})
    return events


def collect(run_dir: Path, nodes: list[str], year: int) -> list[dict[str, Any]]:
    """Merges the driver's events, the ledger and the nodes' logs into events.jsonl."""
    events = read_jsonl(run_dir / "driver.jsonl")
    for ev in read_jsonl(run_dir / "ctl" / "ledger.jsonl"):
        ev = dict(ev)
        events.append({"src": "ledger", "type": "ledger", **ev})
    for n in nodes:
        events.extend(node_log_events(n, run_dir / n, year))
    events.sort(key=lambda e: e.get("t", 0))
    with (run_dir / "events.jsonl").open("w", encoding="utf-8") as f:
        for ev in events:
            f.write(json.dumps(ev, sort_keys=True) + "\n")
    return events
