# SPDX-License-Identifier: GPL-2.0-or-later
"""Check runs of the test bed against two expected properties of the replicated CIB
(PcmkVerif/Model/Cib/Expect.lean), straight from the logs of the CIB managers, with no model.
They are expectations of this project that go beyond the documentation of Pacemaker.

    python3 -I testbed/expect_cib.py RUN_DIR...

prints, as JSON, for every property how many cases it judged (`judged`), how many it left open
because the log does not tell (`open`) and the violations; the exit status is 1 when there is one.

    epoch-asked       a modify, create, delete or commit that succeeds raises `epoch` only when it
                      changed the configuration section: a line of its own patchset, or for a
                      commit of the patchset of a request in it, names that section, other than as
                      a mere move of an element (judged: those that raised `epoch`; open: a commit
                      that raised it with no request logged)
    not-rolled-back   a CIB manager that takes a copy of a peer's CIB keeps the changes that both
                      made, where a change is a modify, create, delete or commit. One is lost when
                      the receiver's process answered it with success before the copy (its CIB may
                      have been so already), and it changed the CIB of the sender's process and
                      brought that to a version higher than that of the copy, so after making the
                      copy (judged: the copies taken from a peer; open: those with no loss found,
                      but perhaps one with a message or a change that cannot be told). A violation
                      is one copy, with the number of changes lost, how many of them in the
                      configuration section, and the clients that made these

The other two properties have external checks that look at them (testbed/checks.py):
cib-failed-create, and cib-agree for the state at the end of a run.

Which change is the same on two nodes is told by its message: the node and process that sent it and
its number, and, since a process after a reboot may have the process ID of an earlier one and
numbers its messages from 1 again, the time at which it was queued: the last at or before the
delivery. A message is not told when another of the same sender, process ID and number was queued
up to LAG ms before the delivery (in the runs looked at, a delivery came at most 8 s after). One
delivered later than that, to a process that was stopped, may be taken for another.

Limits, against the Lean statements:

- epoch-asked reports a modify that writes `epoch` itself, which the statement leaves out;
- not-rolled-back is about the changes that both made, not the elements they agree on: a lost change
  that a later one had overwritten counts as well, and one that a copy undid, another restored and
  a third undid counts once. Replacements of a section, erase, upgrade and the like are not looked at;
- the sender may make the change only after the receiver took the copy (corosync's order has it do so
  before it processes the copy itself), and may have died or lost the change to another copy;
- a client's replacement of the whole CIB counts as a copy of the CIB of the client's node.
"""

from __future__ import annotations

import sys
from bisect import bisect_right
from collections import Counter, defaultdict
from collections.abc import Iterable
from dataclasses import dataclass, field
from pathlib import Path
from typing import Any

if __package__ in (None, ""):
    sys.path.insert(0, str(Path(__file__).resolve().parents[1]))

from testbed import logcat  # noqa: E402
from testbed.design_cib import COMMIT, CONFIGURATION, DELETE, MODIFY, Report, Version, run_checks, version  # noqa: E402
from testbed.trace import read_jsonl  # noqa: E402

PROPERTIES = ("epoch-asked", "not-rolled-back")
CREATE = "cib_create"
MOVED = "+~ "  # how a line of a patchset that only reports a move begins, with " moved to offset "
LAG = 30_000

# the sender's node, process ID and number, and when it was queued (ns; None when it cannot be told)
Message = tuple[str, int, int, int | None]


@dataclass
class Change:
    """A request that one process carried out: `changed` if its CIB was not so already (None when
    the log does not tell)."""
    message: Message | None
    after: Version
    changed: bool | None
    config: bool
    client: str


@dataclass
class Copy:
    """A copy of a peer's CIB that a node took, and what its process had applied until then."""
    where: str
    t: int
    peer: str
    version: Version
    applied: list[Change]


@dataclass
class Process:
    """A process of a node's CIB manager."""
    start: int
    changes: list[Change] = field(default_factory=list)
    copies: list[Copy] = field(default_factory=list)


def asks_config(patch: list[str]) -> bool:
    """Whether the lines of a patchset change the configuration section, moves aside."""
    return any(CONFIGURATION in x and not (x.startswith(MOVED) and " moved to offset " in x)
               for x in patch)


class Sent:
    """When each message of the CIB managers was queued."""

    def __init__(self, logs: dict[str, list[tuple[dict[str, Any], logcat.Line]]]) -> None:
        self.times: dict[tuple[str, int, int], list[int]] = defaultdict(list)
        for node, lines in logs.items():
            for ev, line in lines:
                if line.kind == "cpg-send":
                    self.times[node, int(ev["pid"]), int(line.fields["id"])].append(int(ev["t"]))
        for times in self.times.values():
            times.sort()

    def message(self, f: dict[str, str], t: int) -> Message:
        """The message of a line `cpg-deliver` at `t`."""
        key = (f["sender"], int(f["pid"]), int(f["id"]))
        times = self.times.get(key, [])
        i = bisect_right(times, t)
        if i == 0 or (i > 1 and t - times[i - 2] <= LAG * 1_000_000):
            return (*key, None)
        return (*key, times[i - 1])


def processes(node: str, lines: list[tuple[dict[str, Any], logcat.Line]], sent: Sent,
              report: Report, name: str) -> list[Process]:
    """The processes of the CIB manager of `node`; judges epoch-asked on the way."""
    out = [Process(0)]
    held: Version | None = None
    message: Message | None = None
    patch: list[str] = []
    copy: Copy | None = None
    # for each request of a transaction, whether it changed anything, and the configuration
    asked: list[tuple[bool, bool]] = []
    for ev, line in lines:
        f, t, where = line.fields, int(ev["t"]), f"{name} {node} seq {ev['seq']}".strip()
        if line.kind == "dir-changed":
            out.append(Process(t))
            held, message, copy, patch, asked = None, None, None, [], []
        elif line.kind == "cpg-deliver":
            message = sent.message(f, t)
        elif line.kind == "cib-patchset":
            patch.append(f["text"])
        elif line.kind == "cib-replaced":
            copy = Copy(where, t, f["peer"], version(f), list(out[-1].changes))
        elif line.kind == "cib-completed":
            if f["origin"] == "local":  # a request of a transaction, on a working copy
                asked.append((bool(patch), asks_config(patch)))
                patch, copy = [], None  # a replacement in a transaction is no copy of a peer's
                continue
            op, before, held = f["op"], held, version(f)
            if f["rc"] == "0" and copy is not None:  # it can still fail once logged as replaced
                out[-1].copies.append(copy)
            elif f["rc"] == "0" and op in (MODIFY, CREATE, DELETE, COMMIT):
                changed: bool | None = bool(patch)
                config = asks_config(patch)
                if op == COMMIT:  # its own patchset may have moves that no request made (F-0014)
                    changed = any(c for c, _ in asked) if asked else None
                    config = any(c for _, c in asked)
                out[-1].changes.append(Change(message, held, changed, config, f["client"]))
                if before is not None and held[1] > before[1]:
                    if op == COMMIT and not asked:
                        report.open["epoch-asked"] += 1
                    else:
                        report.judge("epoch-asked", config, where,
                                     f"{op} of {f['origin']}/{f['client']} from {before} to {held} "
                                     "without a change of the configuration")
            message, copy, patch, asked = None, None, [], []
    return out


def perhaps(applied: set[Message | None], change: Change) -> bool:
    """Whether a change of the sender may be among those the receiver applied, or not."""
    if change.changed is None and change.message in applied:
        return True
    if None in applied or change.message is None:
        return bool(applied)
    key = change.message[:3]
    return any(m is not None and m[:3] == key and None in (m[3], change.message[3]) for m in applied)


def judge_copies(node: str, runs: dict[str, list[Process]], report: Report) -> None:
    for process in runs[node]:
        gone: set[Message | None] = set()  # what an earlier copy undid
        for copy in process.copies:
            if copy.peer == node:
                continue
            sender = max((p for p in runs.get(copy.peer, []) if p.start <= copy.t),
                         key=lambda p: p.start, default=None)
            applied = {c.message for c in copy.applied} - gone
            # as the sender changed its CIB: the receiver's may have been so already
            later = [c for c in (sender.changes if sender else [])
                     if c.changed is not False and c.after > copy.version]
            lost = [c for c in later if c.changed and c.message in applied
                    and c.message is not None and c.message[3] is not None]
            if not lost and any(perhaps(applied, c) for c in later):
                report.open["not-rolled-back"] += 1
                continue
            gone |= {c.message for c in lost}
            config = Counter(c.client for c in lost if c.config)
            report.judge("not-rolled-back", not lost, copy.where,
                         f"the copy {copy.version} of {copy.peer} undid {len(lost)} changes that both "
                         f"made, {config.total()} of the configuration"
                         + (f" ({', '.join(sorted(config))})" if config else ""))


def check(events: Iterable[dict[str, Any]], name: str = "") -> Report:
    """Check the log of one run (its events.jsonl). Raises logcat.LogFormatError for a line of
    a listed call that does not fit its format."""
    report = Report(PROPERTIES)
    logs: dict[str, list[tuple[dict[str, Any], logcat.Line]]] = defaultdict(list)
    for ev in events:
        node, _, daemon = str(ev.get("src", "")).partition("/")
        if ev.get("type") == "log" and daemon == "pacemaker-based":
            line = logcat.parse(ev)
            if line is not None:
                logs[node].append((ev, line))
    for lines in logs.values():
        lines.sort(key=lambda x: int(x[0]["seq"]))
    sent = Sent(logs)
    runs = {node: processes(node, lines, sent, report, name) for node, lines in sorted(logs.items())}
    for node in runs:
        judge_copies(node, runs, report)
    return report


def check_run(run_dir: Path) -> Report:
    return check(read_jsonl(run_dir / "events.jsonl"), run_dir.name)


def main(argv: list[str] | None = None) -> int:
    return run_checks("Check runs against expected properties of the CIB.", check_run, PROPERTIES, argv)


if __name__ == "__main__":
    sys.exit(main())
