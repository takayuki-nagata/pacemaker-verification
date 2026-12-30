# SPDX-License-Identifier: GPL-2.0-or-later
"""What the reducers (testbed/reduce_*.py) tell from the lines of a daemon's process group: which
message a daemon received (`Messages`), how the group changed, and with that which faults of the
driver took effect when (`Faults`)."""

from __future__ import annotations

from collections.abc import Callable, Collection
from typing import Any, NamedTuple

from testbed.reduce_common import UnsupportedError, parsed, spanned

NODE_DOWN, NODE_UP, PROC_JOIN = " via cluster exit", " via cluster join", " via cpg_join"
# How long (ms) after its first line a line of the process group belongs to the same change.
CHANGE = 1000
# How long (ms) before a partition the begin of a driver's fault may be its cause.
STALE = 30000


def beginnings(lines: list[dict[str, Any]]) -> set[int]:
    """The positions in a node's `lines`, in the order of its log, at which one of
    its daemon's processes begins: its line `dir-changed`, or its line `start` when that one is missing. The two of one
    process are one beginning, though a peer's line may fall between their times; a later process
    of the same process ID is another: its `dir-changed`, or a `start` after the `start` before it."""
    out: set[int] = set()
    opened: int | None = None  # the process ID of the last `dir-changed`, if no `start` came after it
    for i, ev in enumerate(lines):
        kind = None if (line := parsed(ev)) is None else line.kind
        if kind == "dir-changed" or (kind == "start" and opened != ev["pid"]):
            out.add(i)
        if kind in ("dir-changed", "start"):
            opened = ev["pid"] if kind == "dir-changed" else None
    return out


class Messages:
    """The messages that a daemon of the nodes, the `managers` below, queued for its process group,
    from its `lines` on each node, by the sender's node and process and its number for them, and
    when each manager began: to tell what kind of message a manager received, and from whom. `kind`
    gives the kind of a message from its sender and the start of its payload.

    A process numbers its messages from 1; after a reboot, its node's manager may have the same
    process ID (each node has its own PID namespace), so the same number may name messages of
    several processes. CPG delivers a process's messages to a member only after the member has
    seen it join, so a message a manager received from a peer is one queued, for the receiver or
    for all, by the latest of the peer's managers to begin by when the receiver had last logged,
    earlier in its log, that the peer's manager joined (`Node ... is now a peer`), before the
    peer's next manager began. This relies on a receiver seeing an earlier manager of the peer
    leave before a later one joins: the library logs a join only when the peer's process group
    flag was clear. A manager logs the join of every member as it connects, so only an
    incomplete log lacks the line; then every process of the peer counts. When no line fits, or
    more than one, the reducer cannot read the run. A manager receives its own messages only in
    the process that sent them. When a manager began is read from the lines `beginnings` knows: for a
    daemon that logs neither, every process of the peer counts."""

    def __init__(self, lines: dict[str, list[dict[str, Any]]],
                 kind: Callable[[str, str], str]) -> None:
        # (node, pid, number) -> [(ns, kind, target)], by time
        self.sent: dict[tuple[str, int, int], list[tuple[int, str, str]]] = {}
        # node -> [ns of the first line of each manager of it], by time
        self.began: dict[str, list[int]] = {}
        for me, evs in lines.items():
            self.began[me] = [evs[i]["t"] for i in beginnings(evs)]
            for ev in evs:
                line = parsed(ev)
                if line is not None and line.kind == "cpg-send":
                    f = line.fields
                    key = (me, int(ev.get("pid", 0)), int(f["id"]))
                    self.sent.setdefault(key, []).append(
                        (ev["t"], kind(me, f["payload"]), f["target"]))
        for v in self.sent.values():
            v.sort()
        for w in self.began.values():
            w.sort()

    def process(self, sender: str, join: int | None) -> tuple[int, int | None]:
        """When the manager of `sender` began that was the latest to begin at or before `join`
        (ns), and when the next one did (None: none yet); (0, None) without a join."""
        if join is None:
            return 0, None
        began = self.began.get(sender, [])
        begin = max((b for b in began if b <= join), default=0)
        return begin, next((b for b in began if b > begin), None)

    def received(self, me: str, t: int, since: int, joined: dict[str, int],
                 f: dict[str, str]) -> tuple[str, str, tuple[str, int, int, int]]:
        """The sender and the kind of the message of the line `cpg-deliver` with fields `f` that
        node `me` logged at `t` (ns), in a process that began at `since` and had logged by then
        that the managers of the peers in `joined` joined, last at those times (ns); and the
        line that queued it, as (node, pid, number, ns)."""
        sender, key = f["sender"], (f["sender"], int(f["pid"]), int(f["id"]))
        begin, end = (since, None) if sender == me else self.process(sender, joined.get(sender))
        found = [(x, k) for x, k, to in self.sent.get(key, [])
                 if begin <= x <= t and (end is None or x < end) and to in ("all", me)]
        if not found:
            raise UnsupportedError(f"{me}: message {f['id']} from {sender}[{f['pid']}], which no "
                                   "line of its sender queued")
        if len(found) > 1:
            raise UnsupportedError(f"{me}: message {f['id']} from {sender}[{f['pid']}], which "
                                   "processes of the same ID queued")
        x, kind = found[0]
        return sender, kind, (*key, x)


class GroupChange(NamedTuple):
    """One member's line about a change of the process group: when (ms), the member, the
    nodes that left and joined (with the reasons), the members after it, and the `seq` of its
    last line."""

    t: int
    seq: int
    observer: str
    left: dict[str, str]
    joined: dict[str, str]
    members: frozenset[str]


def group_changes(logs: dict[str, list[dict[str, Any]]], group: str) -> list[GroupChange]:
    """The changes of the process group `group`, as each member logged them, by time."""
    out = []
    for observer, lines in logs.items():
        current: dict[str, Any] | None = None
        for ev in lines:
            line = parsed(ev)
            if line is None or not line.kind.startswith("cpg-") or line.fields.get("group") != group:
                continue
            f = line.fields
            # The counter starts again in a new process, whose pid may be the old one's (a
            # container's), but a change's lines that leave and join come before its members.
            event = (ev.get("pid"), f["event"])
            if current is None or current["event"] != event or (
                    line.kind != "cpg-member" and current["members"]):
                if current is not None:
                    out.append(finish(observer, current))
                current = {"event": event, "t": 0, "left": {}, "joined": {}, "members": set()}
            current["t"], current["seq"] = ev["t"] // 1_000_000, ev["seq"]
            name = f"node{f['node']}"  # the test bed's node<i> has the node ID i
            if line.kind == "cpg-left":
                current["left"][name] = f["reason"]
            elif line.kind == "cpg-joined":
                current["joined"][name] = f["reason"]
            else:
                current["members"].add(name)
        if current is not None:
            out.append(finish(observer, current))
    return sorted(out, key=lambda c: c.t)


def finish(observer: str, c: dict[str, Any]) -> GroupChange:
    return GroupChange(c["t"], c["seq"], observer, c["left"], c["joined"], frozenset(c["members"]))


class Faults:
    """The faults of a run for the driver's sequence, and the parts of the process group of the
    `daemons` (what the errors call them) that they leave, to tell the groups of a partition and the
    parts a merge covers. A kill of a daemon in `killed` is not supported, nor, but with
    `alone`, is a daemon that leaves the group while its node stays. Beside the driver's events, `driver`
    may have `stopped`, a node on which Pacemaker ended for good: a crash until its next boot."""

    def __init__(self, nodes: list[str], driver: list[dict[str, Any]], changes: list[GroupChange],
                 daemons: str, killed: Collection[str], alone: bool = False) -> None:
        self.daemons, self.killed, self.alone = daemons, killed, alone
        self.index = {n: i for i, n in enumerate(nodes)}
        self.driver, self.changes = driver, changes
        self.parts: list[set[str]] = []
        self.out: list[dict[str, Any]] = []
        self.down_at: dict[str, list[tuple[int, int]]] = {}
        self.reboots: dict[str, list[tuple[int, int]]] = {}  # (crash, next boot), ms

    def events(self, cut: int | None) -> list[tuple[int, str, Any]]:
        """The faults to make, by the time they began: (t, kind, what)."""
        out: list[tuple[int, str, Any]] = []
        up: set[str] = set()
        fenced: set[str] = set()
        anchors: list[tuple[int, int]] = []  # (rank, begin): a delay ranks after the others
        for ev in self.driver:
            t, typ, node = ev["t"] // 1_000_000, ev["type"], str(ev.get("node"))
            begun = ev.get("begun", ev["t"]) // 1_000_000
            if cut is not None and ev["t"] >= cut:
                break
            if typ == "power" and ev.get("state") == "on" and node not in up:
                up.add(node)
                fenced.discard(node)
                out.append((t, "boot", node))
            elif typ == "power" and ev.get("state") == "off":
                fenced.add(node)
                if node in up:
                    up.discard(node)
                    out.append((t, "crash", node))
            elif typ == "stopped" and node in up:  # not the driver's: Pacemaker ended there for good
                up.discard(node)
                out.append((t, "crash", node))
            elif typ in ("fault", "heal") and ev.get("id") == "crash-reboot":
                if typ == "fault":
                    if ev.get("disk", "keep") != "keep":
                        raise UnsupportedError(f"a crash-reboot with the disk {ev.get('disk')}")
                    if node in up:
                        up.discard(node)
                        out.append((begun, "crash", node))
                elif node not in up and node not in fenced:
                    up.add(node)
                    out.append((begun, "boot", node))
            elif typ == "fault" and ev.get("id") == "daemon-crash" and ev.get("daemon") in self.killed:
                raise UnsupportedError(f"a kill of {ev.get('daemon')}")
            elif typ == "fault" and ev.get("id") in ("partition", "hang", "delay"):
                if ev.get("asymmetric"):
                    raise UnsupportedError("an asymmetric partition")
                anchors.append((ev.get("id") == "delay", begun))
        # A node's daemon is gone from its crash until it joined the group again, or
        # until the node's next crash if it did not before that: the others may see the old
        # one leave only after the node is powered on again. The node itself is down until it
        # boots.
        down_at: dict[str, list[tuple[int, int]]] = {}
        for t, kind, node in out:
            if kind == "crash":
                boot = next((b for b, k, n in out if n == node and k == "boot" and b > t), 2**62)
                again = next((b for b, k, n in out if n == node and k == "crash" and b > t), 2**62)
                back = next((c.t for c in self.changes if boot <= c.t < again
                             and c.joined.get(node) == PROC_JOIN), again)
                down_at.setdefault(node, []).append((t, back))
                self.reboots.setdefault(node, []).append((t, boot))
        self.down_at = down_at
        lefts = [c for c in self.changes if any(r == NODE_DOWN and not crashed(down_at, n, c.t)
                                                for n, r in c.left.items())]
        used: set[int] = set()
        for first, group in clusters(lefts):
            # the latest partition or hang before it, else the latest delay, that no earlier
            # partition began with: a delay begun between a partition and its detection is not
            # its cause
            near = [(r, a) for r, a in anchors if first - STALE <= a <= first and a not in used]
            begun = max((a for r, a in near if r == min(r for r, _ in near)), default=first)
            used.add(begun)
            out.append((begun, "partition", group))
        joins = [c for c in self.changes if NODE_UP in c.joined.values()]
        for _, group in clusters(joins):
            out.append((group[0].t, "merge", group))
        unexplained = [(c.observer, n, r) for c in self.changes for n, r in c.left.items()
                       if r != NODE_DOWN and not crashed(down_at, n, c.t)]
        if unexplained and not self.alone:
            observer, n, r = unexplained[0]
            raise UnsupportedError(f"{n} left the {self.daemons}' group{r} on {observer}")
        cut_ms = None if cut is None else cut // 1_000_000
        return sorted((e for e in out if cut_ms is None or e[0] < cut_ms), key=lambda e: e[0])

    def make(self, cut: int | None) -> list[dict[str, Any]]:
        """The driver's sequence. The parts change, and the observations are made, in the
        order the changes took effect: a boot when the node's daemon joined the group,
        which need not be the order of the boots. An observation whose begin is before the one
        above it begins with that one instead (its window ends where it did)."""
        events = self.events(cut)
        when = [self.joined(t, what) if kind == "boot" else t for t, kind, what in events]
        for _, (t, kind, what) in sorted(zip(when, events, strict=True), key=lambda x: x[0]):
            getattr(self, kind)(t, what)
        for above, o in zip(self.out, self.out[1:], strict=False):
            if o["t"] < above["t"]:
                end = o["t"] + o.pop("span", 0)
                o["t"] = above["t"]
                if end > o["t"]:
                    o["span"] = end - o["t"]
        return self.out

    def joined(self, t: int, node: str) -> int:
        """When (ms) the daemon of `node`, started at `t`, had joined the group, as its
        last member said so."""
        # until its next crash (a leave seen late may be the process before this one's)
        until = min((a for a, _ in self.down_at.get(node, []) if a > t), default=2**62)
        return max((c.t for c in self.changes if t <= c.t <= until
                    and c.joined.get(node) == PROC_JOIN), default=t)

    def ids(self, nodes: set[str] | frozenset[str]) -> list[int]:
        return sorted(self.index[n] for n in nodes)

    def part_of(self, node: str) -> set[str] | None:
        return next((p for p in self.parts if node in p), None)

    def boot(self, t: int, node: str) -> None:
        until = self.joined(t, node)
        own = next((c for c in self.changes if t <= c.t <= until and c.observer == node
                    and c.joined.get(node) == PROC_JOIN), None)
        others = set() if own is None else set(own.members) - {node}
        if others:
            part = next((p for p in self.parts if p == others), None)
            if part is None:
                raise UnsupportedError(f"{node} joined the {self.daemons} {sorted(others)}, not a part")
            part.add(node)
        else:
            self.parts.append({node})
        self.out.append(spanned(t, until, kind="boot", node=self.index[node]))

    def crash(self, t: int, node: str) -> None:
        part = self.part_of(node)
        if part is not None:
            part.discard(node)
            if not part:
                self.parts.remove(part)
        back = next((b for a, b in self.down_at.get(node, []) if a == t), 2**62)  # its daemon back
        seen = [c.t for c in self.changes if t <= c.t < back and node in c.left]
        until = max((x for x in seen if x <= (seen[0] if seen else t) + CHANGE), default=t)
        self.out.append(spanned(t, until, kind="crash", node=self.index[node]))

    def partition(self, t: int, group: list[GroupChange]) -> None:
        gone = {n for c in group for n, r in c.left.items() if r == NODE_DOWN}
        part = next((p for p in self.parts if gone & p), None)
        if part is None:
            raise UnsupportedError(f"{sorted(gone)} left a part they were not in")
        views = {c.observer: c.members for c in group if c.observer in part}
        groups = sorted({frozenset(v & part) for v in views.values()}, key=lambda g: sorted(g))
        rest = part - set().union(*groups)
        if rest:
            groups.append(frozenset(rest))
        if sum(len(g) for g in groups) != len(part) or len(groups) < 2:
            raise UnsupportedError(f"views {sorted(map(sorted, groups))} do not split the part {sorted(part)}")
        until = group[-1].t
        self.parts.remove(part)
        left = set(part)
        for g in groups[:-1]:
            left -= g
            self.out.append(spanned(t, until, kind="partition",
                                    groups=sorted([self.ids(g), self.ids(left)])))
        self.parts += [set(g) for g in groups]

    def merge(self, t: int, group: list[GroupChange]) -> None:
        view = frozenset().union(*(c.members for c in group))
        covered = [p for p in self.parts if p & view]
        if set().union(*covered) != view:
            raise UnsupportedError(f"the {self.daemons} {sorted(view)} merged, not whole parts")
        if len(covered) < 2:
            return
        covered.sort(key=lambda p: min(self.index[n] for n in p))
        joined = set(covered[0])
        for p in covered[1:]:
            joined |= p
            self.out.append(spanned(t, group[-1].t, kind="merge", part=self.ids(joined)))
        self.parts = [p for p in self.parts if not p & view] + [joined]


def crashed(down_at: dict[str, list[tuple[int, int]]], node: str, t: int) -> bool:
    """Whether `node` was down (from its crash until its daemon joined the group again,
    or until its next crash) at `t` (ms)."""
    return any(a <= t <= b for a, b in down_at.get(node, []))


def clusters(changes: list[GroupChange]) -> list[tuple[int, list[GroupChange]]]:
    """Lines of the group grouped into changes: each with the lines within CHANGE ms of its first."""
    out: list[tuple[int, list[GroupChange]]] = []
    for c in changes:
        if out and c.t - out[-1][0] <= CHANGE:
            out[-1][1].append(c)
        else:
            out.append((c.t, [c]))
    return out


def node_order(name: str) -> tuple[int, str]:
    """Nodes in the order of their IDs (node<i> has ID i, as in the test bed)."""
    tail = name.removeprefix("node")
    return (int(tail), "") if tail.isdigit() else (2**31, name)
