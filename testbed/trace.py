# SPDX-License-Identifier: GPL-2.0-or-later
"""The trace of a run: the driver's events, the agents' ledger and the daemons' logs.

During a run the driver appends its own events (commands, faults, fencing, power) to
`driver.jsonl` (Recorder). Afterwards `collect` merges them with the ledger of the Probe
agent and the log lines of every node into `events.jsonl`. Every event is one JSON object
with

    t     wall-clock time in nanoseconds since the epoch (all nodes share the kernel's clock)
    src   "driver", "ledger" or "<node>/<program>"
    seq   the position of the event in the file it comes from (driver.jsonl, the ledger, a
          node's pacemaker.log or corosync.log)
    type  the kind of event (see testbed/README.md)

and fields of its type. Log lines are kept whole (`msg`) with the parsed header; reducing
them to protocol events is left to the consumers of the trace.

The order: events.jsonl is sorted by time, then by the file an event comes from, then by
`seq`. Within one file, `seq` is the order in which things were written, a total order (a
node's daemons share one pacemaker.log, and `t` need not grow with `seq` there: use `seq`
for the order of one file). Between files it is only as good as the clocks:
log lines carry milliseconds, the driver and the ledger nanoseconds, so events of different
files within the same millisecond are not ordered by anything they did, and their order in
events.jsonl means nothing.
"""

from __future__ import annotations

import calendar
import datetime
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
# corosync 3 with `timestamp: hires`, to its log file:
# "<Mon dd HH:MM:SS.mmm> [<pid>] <node> corosync <sev> [<subsys>] <msg>" (sev and subsys
# padded with blanks); "[<pid>] <node> corosync " is missing in some versions' output
COROSYNC_LINE = re.compile(
    r"(?P<ts>[A-Z][a-z]{2} [ \d]\d \d\d:\d\d:\d\d(?:\.\d+)?) (?:\[(?P<pid>\d+)\] (?P<host>\S+) corosync )?"
    r"(?P<sev>\w+)\s+\[(?P<subsys>[^\]]+)\]\s?(?P<msg>.*)"
)
# a log line older than this before the run's start is of the next year (the logs carry none)
YEAR_SLACK_NS = 30 * 24 * 3600 * 1_000_000_000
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
    ev = {"t": log_time(m["ts"], year), "prog": m["prog"], "host": m["host"], "pid": int(m["pid"]),
          "func": m["func"], "sev": m["sev"], "msg": m["msg"]}
    if m["loc"]:
        ev["loc"] = m["loc"]
    return ev


def parse_corosync_line(line: str, year: int) -> dict[str, Any] | None:
    m = COROSYNC_LINE.match(line)
    if not m:
        return None
    ev = {"t": log_time(m["ts"], year), "prog": "corosync", "sev": m["sev"].lower(),
          "subsys": m["subsys"].strip(), "msg": m["msg"]}
    if m["pid"]:
        ev.update(host=m["host"], pid=int(m["pid"]))
    return ev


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


def node_log_events(node: str, disk: Path, started: datetime.datetime) -> list[list[dict[str, Any]]]:
    """The log lines of a node's Pacemaker and corosync as events, one list per file. A line
    that does not parse is a continuation: it is kept raw, with the time and the program of
    the line before (at the start of a file: time 0, the program the file is named after)."""
    files = []
    floor = int(started.timestamp()) * 1_000_000_000 - YEAR_SLACK_NS
    for rel, parse in (("var-log/pacemaker/pacemaker.log", parse_pacemaker_line),
                       ("var-log/corosync/corosync.log", parse_corosync_line)):
        p = disk / rel
        if not p.exists():
            continue
        events: list[dict[str, Any]] = []
        files.append(events)
        last_t, last_prog = 0, rel.split("/")[1]
        for seq, line in enumerate(p.read_text(encoding="utf-8", errors="replace").splitlines()):
            ev = parse(line, started.year)
            # the logs are made during the run, so a line is never of the year before
            if ev is not None and ev["t"] < floor:  # the run went past the new year
                ev = parse(line, started.year + 1)
            if ev is None:
                ev = {"t": last_t, "prog": last_prog, "raw": line}
            last_t, last_prog = ev["t"], ev["prog"]
            prog = ev.pop("prog")
            events.append({"src": f"{node}/{prog}", "type": "log", "seq": seq, **ev})
    return files


def collect(run_dir: Path, nodes: list[str], started: datetime.datetime) -> list[dict[str, Any]]:
    """Merges the driver's events, the ledger and the nodes' logs into events.jsonl, in the
    order of the module's docstring. `started` (UTC) is when the run started: it gives the
    year the log lines leave out."""
    files = [[{**ev, "seq": seq} for seq, ev in enumerate(read_jsonl(run_dir / "driver.jsonl"))],
             [{"src": "ledger", "type": "ledger", **ev, "seq": seq}
              for seq, ev in enumerate(read_jsonl(run_dir / "ctl" / "ledger.jsonl"))]]
    for n in nodes:
        files.extend(node_log_events(n, run_dir / n, started))
    keyed = [((ev.get("t", 0), i, ev["seq"]), ev) for i, evs in enumerate(files) for ev in evs]
    events = [ev for _, ev in sorted(keyed, key=lambda k: k[0])]
    with (run_dir / "events.jsonl").open("w", encoding="utf-8") as f:
        for ev in events:
            f.write(json.dumps(ev, sort_keys=True) + "\n")
    return events
