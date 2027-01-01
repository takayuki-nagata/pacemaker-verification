# SPDX-License-Identifier: GPL-2.0-or-later
"""Reduce a run of the test bed to a trace for the validator of the model of the controllers.

The trace (`PcmkVerif.Cli.ControldTrace` has its form) has one sequence per node, what its controller
logged about the election of the DC and the join in the order of its log, and one of the driver's
faults. The nodes are numbered in the order of their IDs. An observation has a time in milliseconds,
a kind and arguments: numbers, words, and nodes by their number.

**The lines of the controllers.** A line of the model (LINES, and those that `Node.read` takes apart)
is one observation, under the kind that testbed/logcat.py gives it. Passed over are the lines about
messages, inputs and timers that the model leaves out (MESSAGES, INPUTS, TIMERS), and about remote
nodes. A message that a controller got names no kind in its line: `Messages` finds the line that
queued it. The lines of one change of the process group make one `group`, with the nodes that left
and those that are members. A controller logs that it is itself in the group (`controller-peer`) some
time after it joined, and one that is killed in between never does, so that line is left out.

**What the environment gives a controller**, which the model takes from the trace:
* `start`, the start of the process, from its first line that the catalog has (`dir-changed`);
* `cpu`, the processor time that it read for a vote, in microseconds (`cpu-read`);
* `version`, the version of the node's CIB that the controller put into its answer to an offer. It asks
  the CIB manager of the node for it as it takes the offer, and no line says what it was told. So this
  names every version that the CIB manager logged from then on until the answer, and the one that it had
  before, the latest first: the validator takes any of them. When it had logged none before the offer,
  the run is refused;
* `table`, the order in which the process goes through the nodes that it knows, a hash table's. The
  offers to all nodes and the lists of the phases (`join-phase`, of which only this order is read, not
  the phases) show it, in full or in part. A process has one order here, put at its start; one that
  shows two of which neither contains the other makes the run unsupported;
* `downs`, the nodes that the transition of the DC is to take down, as the DC finds when it loses one
  (`down-expected`, `down-unexpected` right after the line about the loss, or after that of the node's
  attributes, which are deleted then, not where the DC asks that for a change of the CIB or an answer to
  its offer; the model takes the nodes to be fenced), and `fenced`, that a node was fenced.
`cpu` and `downs` come before the step that uses them: before its first line (BEGINS). Two readings of
the processor time with no such line between them make the run unsupported.

**Faults.** The crashes, boots, partitions and merges are those of `reduce_group.Faults`, by the
process group of the CIB managers: a controller may end alone. A kill of a daemon in KILLED makes the
run unsupported. Beside them:
* a merge begins when the first controller saw a node come back, if that was earlier;
* the driver's kill of a controller is a `kill`, from its begin to the first line that shows it;
* a controller that ends with a fatal error takes Pacemaker down on its node, and the node leaves the
  membership: a `crash`, after which the node may be fenced and boot;
* a membership that corosync formed of the nodes that the last one had is a `reform`, of the nodes
  whose controllers log it: no controller that had one before logs a change with it, and one had. (Not
  after a crash within the time between the two: there the others did not notice that the node was
  gone.)
A controller that pacemakerd kills, as it does not answer after a pause, has no `kill`: the trace has
its next `start` without a cause.

A run whose controllers did not log their messages (at trace level, testbed/lab.py) is not supported,
nor is one in which a node was fenced that a controller never saw. A node that shuts down in order is
not covered; the test bed's scenarios have none before the end of the activity, which ends the trace
(`activity_end`).

    python3 -I testbed/reduce_controld.py RUN_DIR

prints the trace of the run (its events.jsonl) as JSON; the exit status is 2, with the reason, when
the run is not supported.
"""

from __future__ import annotations

import re
import sys
from pathlib import Path
from typing import Any

if __package__ in (None, ""):
    sys.path.insert(0, str(Path(__file__).resolve().parents[1]))

from testbed import logcat, reduce_common  # noqa: E402
from testbed.reduce_common import UnsupportedError, activity_end, daemon_log, parsed  # noqa: E402
from testbed.reduce_group import CHANGE, NODE_UP, Faults, GroupChange, Messages, group_changes, node_order  # noqa: E402

CONTROLD, BASED = "pacemaker-controld", "pacemaker-based"
GROUP = "crmd"
# the daemons whose kill the model does not cover
KILLED = {"pacemakerd", "pacemaker-based", "pacemaker-execd", "pacemaker-schedulerd"}
# the messages of the model, by their operation; the others are passed over
MESSAGES = {"vote", "no-vote", "join_announce", "join_offer", "join_request", "join_ack_nack",
            "join_confirm", "noop"}
TASK = re.compile(r'\scrm_task="([^"]*)"')
# the inputs of the model; the lines of the others are passed over
INPUTS = {"I_NODE_JOIN", "I_JOIN_OFFER", "I_JOIN_REQUEST", "I_JOIN_RESULT", "I_ELECTION",
          "I_ELECTION_DC", "I_DC_TIMEOUT", "I_NOT_DC", "I_PENDING", "I_RELEASE_DC",
          "I_RELEASE_SUCCESS", "I_INTEGRATED", "I_FINALIZED", "I_ERROR", "I_FAIL"}
TIMERS = {"Election Trigger": "dc", "Integration Timer": "integration",
          "Finalization Timer": "finalization"}
WORDS = {"in": "inactive", "": "active", "Acknowledg": "ack", "Nack": "nack"}
# why a controller does no more with a vote than to log it
VOTES = {"Recorded": "counted", "Peer is not part of our cluster": "outside"}
# what a controller says of the state of a node that it has not seen. Only the news of its fencing makes
# such a node lost (crmd_peer_down), which is a step that the model does not have.
UNSEEN = "in unknown state"
OLDER = "Update was older than existing configuration"

# The lines that become an observation, with their fields: `n` a number, `i` a node, `o` a node by its
# ID, `w` a word, `s` a state.
LINES = {
    "accepted-count": "join:n count:n",
    "all-answered": "count:n",
    "announces": "",
    "check-complete": "join:n",
    "check-finalized": "join:n count:n",
    "check-integrated": "join:n count:n",
    "check-membership": "join:n",
    "check-no-cib": "join:n",
    "check-over": "join:n count:n",
    "check-welcomed": "join:n count:n",
    "cib-edited": "",
    "confirm-early": "join:n node:i",
    "confirm-ignored": "node:i",
    "confirm-other-round": "join:n node:i",
    "confirm-recorded": "join:n",
    "controller-node": "node:i state:w",
    "controller-peer": "node:i change:w",
    "controller-started": "",
    "count-all": "",
    "count-fewer": "count:n active:n",
    "count-membership": "",
    "count-more": "count:n active:n",
    "count-unconfirmed": "count:n",
    "dc-conflict": "dc:i",
    "dc-died": "dc:i",
    "dc-left": "dc:i",
    "dc-queried": "",
    "dc-recorded": "",
    "dc-release": "",
    "dc-released": "",
    "dc-set": "dc:i",
    "dc-takeover": "",
    "dc-unset": "was:i",
    "election-timed-out": "",
    "finalize-delayed": "join:n",
    "finalize-nobody": "join:n",
    "finalize-unanswered": "join:n count:n",
    "fsa-transition": "from:s to:s",
    "join-answered": "join:n dc:i",
    "join-generation": "admin_epoch:n epoch:n num_updates:n",
    "join-round": "join:n",
    "membership-changed": "",
    "not-electing": "",
    "not-voting": "state:s",
    "offer-discarded": "dc:i",
    "offer-forgotten": "join:n",
    "offer-inactive": "join:n node:i",
    "offer-known": "join:n node:i",
    "offer-made": "join:n node:i",
    "offer-membership": "join:n",
    "offers-all": "join:n count:n",
    "offers-appeared": "join:n",
    "offers-one": "join:n count:n",
    "other-dc": "peer:i op:w",
    "quorum-written": "quorum:w",
    "recovers": "",
    "request-ignored": "join:n node:i",
    "request-inactive": "join:n node:i",
    "request-rejected": "join:n node:i",
    "some-silent": "count:n",
    "sync-late": "join:n state:s",
    "sync-no-dc": "join:n",
    "sync-notifies": "join:n count:n",
    "te-active": "",
    "te-cancels": "in:w",
    "te-complete": "",
    "te-inactive": "",
    "te-runs": "",
    "verdict-confirmed": "join:n dc:i",
    "verdict-discarded": "dc:i",
    "verdict-own": "",
    "verdict-rejects": "join:n dc:i",
    "verdict-sent": "join:n node:i verdict:w",
    "vote-damped": "round:n peer:i",
    "vote-ignored": "round:n peer:i op:w",
    "vote-lost": "round:n peer:i op:w owner:o",
    "vote-pass": "round:n peer:i op:w owner:o",
    "vote-started": "round:n",
    "vote-won": "",
    "votes-missing": "missing:n members:n",
}
FIELDS = {kind: [(f[:-2], f[-1]) for f in fields.split()] for kind, fields in LINES.items()}
# the lines that show the order in which a controller goes through the nodes it knows
ORDERED = {"offer-made", "offer-inactive", "offer-known", "join-phase"}
# the lines about a node that appeared or was lost, after which a DC says whether it expected that
CHANGES = {"controller-peer", "controller-node"}
# the lines that begin a step in which the controller may read its processor time or lose a node
BEGINS = {"cpg-deliver", "group", "timer-popped", "election-timed-out", "controller-node", "cib-edited"}


def camel(name: str) -> str:
    """The model's name of a state or an input: S_FINALIZE_JOIN is finalizeJoin."""
    first, *rest = name.split("_")[1:]
    return first.lower() + "".join(w.capitalize() for w in rest)


def operation(me: str, payload: str) -> str:
    """The operation of a message, from the start of its payload."""
    if (m := TASK.search(payload.split(">", 1)[0])) is None:
        raise UnsupportedError(f"{me}: a message without an operation: {payload!r}")
    return m[1]


Queued = tuple[str, int, int, int]  # a line that queued a message: the node, pid, number and time (ns)
Pos = tuple[int, int]  # an observation: its sequence and index


class Node:
    """The observations of one node."""

    def __init__(self, me: str, index: dict[str, int], messages: Messages) -> None:
        self.me, self.index, self.messages = me, index, messages
        self.out: list[dict[str, Any]] = []
        # the observations of the messages, by the line that queued each
        self.sent: dict[Queued, dict[str, Any]] = {}
        self.got: list[tuple[dict[str, Any], Queued]] = []
        self.since = 0  # when the process began (ns)
        self.joined: dict[str, int] = {}  # when the process logged the join of each peer (ns)
        self.begin = 0  # where in `out` the last line of BEGINS is
        self.read_cpu = False  # whether the processor time was read since then
        self.changing = False  # whether the change of the membership that is read is not over
        self.offering = False  # whether the DC goes through the nodes to make an offer to all
        self.changed: str | None = None  # the node of the line of CHANGES just read
        self.event: tuple[Any, str] | None = None  # the change of the group that is read
        self.group: dict[str, Any] = {}
        # the versions of the CIB since the last offer, the one before included: the last is the present one
        self.cib: list[tuple[int, int, int]] = []
        self.cib_unknown = False  # whether the last offer came before any version of the CIB was logged
        self.table: list[int] = []  # the order of the nodes that the process showed so far
        self.table_at = 0  # where in `out` that order goes
        self.run: list[int] = []  # the nodes of the last lines, as far as they are one pass
        self.downs: set[int] = set()  # the nodes that the transition is to take down

    def node(self, name: str) -> int:
        if name not in self.index:
            raise UnsupportedError(f"{self.me}: a line about {name!r}, not a node")
        return self.index[name]

    def add(self, ev: dict[str, Any], kind: str, *args: Any) -> dict[str, Any]:
        obs = {"t": ev["t"] // 1_000_000, "kind": kind, "args": list(args)}
        self.out.append(obs)
        return obs

    def begins(self) -> None:
        """The next observation begins a step."""
        self.begin, self.read_cpu, self.changing = len(self.out), False, False

    def before(self, ev: dict[str, Any], kind: str, *args: Any) -> None:
        """Add an observation before the last line of BEGINS, or that of `ev` if there was none."""
        t = self.out[self.begin]["t"] if self.begin < len(self.out) else ev["t"] // 1_000_000
        self.out.insert(self.begin, {"t": t, "kind": kind, "args": list(args)})
        self.begin += 1

    def value(self, how: str, text: str) -> Any:
        """A field of a line in the form of the model (LINES)."""
        if how == "n":
            return int(text)
        if how in "io":
            return self.node(text if how == "i" else f"node{text}")
        return camel(text) if how == "s" else WORDS.get(text, text)

    def based(self, line: logcat.Line) -> None:
        """A line of the node's CIB manager."""
        f = line.fields
        if line.kind == "dir-changed":
            self.cib = []
        elif line.kind in ("cib-completed", "cib-replaced"):
            self.cib.append((int(f["admin_epoch"]), int(f["epoch"]), int(f["num_updates"])))

    def read(self, ev: dict[str, Any], line: logcat.Line) -> None:
        """A line of the node's controller."""
        kind, f = line.kind, line.fields
        if kind == "state-deleted":
            return  # also between the line about the loss of a node and whether that was expected
        changed, self.changed = self.changed, f["node"] if kind in CHANGES else None
        if kind == "dir-changed":
            self.finish_table()
            self.since, self.joined, self.table, self.downs = ev["t"], {}, [], set()
            self.event, self.offering = None, False
            self.add(ev, "start")
            self.begins()
            self.table_at = self.begin
        elif kind in ("cpg-left", "cpg-joined", "cpg-member"):
            self.group_line(ev, kind, f)
        elif kind == "cpg-send":
            if (op := operation(self.me, f["payload"])) in MESSAGES:
                self.sent[self.me, int(ev["pid"]), int(f["id"]), ev["t"]] = self.add(
                    ev, "sent", "all" if f["target"] == "all" else self.node(f["target"]), op)
        elif kind == "cpg-deliver":
            sender, op, queued = self.messages.received(self.me, ev["t"], self.since, self.joined, f)
            if op in MESSAGES:
                self.begins()
                self.got.append((self.add(ev, "got", self.node(sender), op), queued))
        elif kind == "fsa-input":
            if f["input"] == "I_JOIN_OFFER":
                self.cib = self.cib[-1:]
                self.cib_unknown = not self.cib
            if f["input"] in INPUTS:
                self.add(ev, kind, camel(f["input"]), camel(f["state"]))
        elif kind == "timer-popped":
            if f["timer"] in TIMERS:
                self.begins()
                self.add(ev, kind, TIMERS[f["timer"]])
        elif kind == "cpu-read":
            if self.read_cpu:
                raise UnsupportedError(f"{self.me}: two readings of the processor time from one event on")
            self.read_cpu = True
            self.before(ev, "cpu", int(f["sec"]) * 1_000_000 + int(f["usec"]))
        elif kind in ("down-expected", "down-unexpected"):
            if changed == f"node{f['node']}":  # by its ID
                down = {self.node(changed)}
                downs = self.downs | down if kind == "down-expected" else self.downs - down
                if downs != self.downs:
                    self.downs = downs
                    self.before(ev, "downs", sorted(downs))
        elif kind == "fenced":
            if not f["not"] and f["target"] in self.index:
                self.add(ev, kind, self.node(f["target"]))
        elif kind in ("cpu-more", "cpu-less"):
            self.add(ev, kind, *((int(f[p + "sec"]) * 1_000_000 + int(f[p + "usec"]) if "usec" in f
                                  else int(f[p + "sec"])) for p in ("", "peer_")))
        elif kind == "vote-done":
            if f["reason"] not in VOTES:
                raise UnsupportedError(f"{self.me}: a vote that is not counted: {f['reason']}")
            self.add(ev, kind, int(f["round"]), self.node(f["peer"]), f["op"], VOTES[f["reason"]])
        elif kind == "join-accepted":
            how = "better" if "best" in f else "first" if "first" in line.site.fmt else "plain"
            self.add(ev, kind, int(f["join"]), self.node(f["node"]), how)
        elif kind == "join-finalized":
            self.add(ev, kind, int(f["join"]), int(f["count"]), self.node(f.get("host", self.me)))
        elif kind == "sync-failed":
            self.add(ev, kind, int(f["join"]), self.node(f["host"]),
                     "old" if f["error"] == OLDER else "failed")
        elif kind == "confirm-taken":
            self.add(ev, kind, int(f["join"]), self.node(f.get("node", self.me)))
        elif kind == "controller-node" and f["type"] == "Remote":
            return
        elif kind == "controller-node" and f["state"] == "lost" and f["was"] == UNSEEN:
            raise UnsupportedError(f"{self.me}: {f['node']} was fenced before {self.me} ever saw it")
        else:
            if kind == "join-answered":
                if self.cib_unknown or not self.cib:
                    raise UnsupportedError(f"{self.me}: an offer or an answer before any version of the CIB")
                self.add(ev, "version", *(n for v in dict.fromkeys(reversed(self.cib)) for n in v))
            if kind in BEGINS and not (kind == "controller-node" and self.changing):
                self.begins()
            if kind in ("controller-node", "membership-changed"):
                self.changing = kind == "controller-node"
            if kind == "controller-peer":
                if f["change"] == "now":
                    self.joined[f["node"]] = ev["t"]
                if f["node"] == self.me and f["change"] == "now":
                    # It joins the group before it logs that, or may be killed in between: its start
                    # stands for both.
                    return
            if kind in LINES:
                self.add(ev, kind, *(self.value(how, f[name]) for name, how in FIELDS[kind]))
        if kind in ORDERED:
            self.order(self.node(f["node"]))
        elif not (self.offering and kind in ("cpg-send", "offer-membership")):
            self.end_run()
        if kind in ("join-round", "offers-all"):
            self.offering = kind == "join-round"

    def group_line(self, ev: dict[str, Any], kind: str, f: dict[str, str]) -> None:
        """A line of a change of the process group, whose lines have one event number; in the next
        process, which may have the same number and ID, those that leave or join come first."""
        if f["group"] != GROUP:
            return
        event = (ev.get("pid"), f["event"])
        if self.event != event or (kind != "cpg-member" and self.group["args"][1]):
            self.event = event
            self.begins()
            self.group = self.add(ev, "group", [], [])
        which = {"cpg-left": 0, "cpg-member": 1}.get(kind)
        if which is not None:
            self.group["args"][which].append(self.node(f"node{f['node']}"))
            self.group["args"][which].sort()

    def order(self, node: int) -> None:
        """A line of a pass through the nodes; a node that comes again begins another."""
        if node in self.run:
            self.end_run()
        self.run.append(node)

    def end_run(self) -> None:
        """Merge the order of the nodes that the last lines showed into that of the process."""
        run, self.run = self.run, []
        if len(run) < 2:
            return
        less, more = sorted((self.table, run), key=len)
        if less != [n for n in more if n in less]:
            raise UnsupportedError(f"{self.me}: the order of the nodes changed from {self.table} to {run}")
        self.table = more

    def finish_table(self) -> None:
        """Put the order that the process showed after its start."""
        self.end_run()
        if self.table:
            self.out.insert(self.table_at, {"t": self.out[self.table_at - 1]["t"], "kind": "table",
                                            "args": [self.table]})


def fault(o: dict[str, Any]) -> dict[str, Any]:
    """An observation of the driver's sequence in the form of the others."""
    args = o["groups"] if "groups" in o else [o["part"] if "part" in o else o["node"]]
    return {"t": o["t"], "kind": o["kind"], "args": args, **({"span": o["span"]} if "span" in o else {})}


def earlier(driver_seq: list[dict[str, Any]], logs: dict[str, list[dict[str, Any]]]) -> None:
    """Let the merges begin when the first controller saw them, if that was before the CIB managers did."""
    seen = sorted(ev["t"] // 1_000_000 for lines in logs.values() for ev in lines
                  if (line := parsed(ev)) is not None and (
                      (line.kind == "cpg-joined" and line.fields["reason"] == NODE_UP)
                      or (line.kind == "controller-node" and line.fields["state"] == "member")))
    for o in driver_seq:
        if o["kind"] == "merge":
            end = o["t"] + o.get("span", 0)
            o["t"] = min([o["t"], *(t for t in seen if o["t"] - CHANGE <= t)])
            o["span"] = max([end, *(t for t in seen if t <= end + CHANGE)]) - o["t"]


def kills(driver: list[dict[str, Any]], logs: dict[str, list[dict[str, Any]]], changes: list[GroupChange],
          index: dict[str, int], cut: int | None) -> list[dict[str, Any]]:
    """The driver's kills of controllers: each took effect before the first peer saw the controller
    leave, or the next one began."""
    out = []
    for ev in driver:
        if ev["type"] != "fault" or ev.get("id") != "daemon-crash" or ev.get("daemon") != CONTROLD or (
                cut is not None and ev["t"] >= cut):
            continue
        n, t = ev["node"], ev.get("begun", ev["t"]) // 1_000_000
        after = [c.t for c in changes if c.t >= t and n in c.left] + [
            x["t"] // 1_000_000 for x in logs[n] if x["t"] // 1_000_000 >= t
            and (line := parsed(x)) is not None and line.kind == "dir-changed"]
        out.append(reduce_common.spanned(t, min([ev["t"] // 1_000_000, *after]), kind="kill",
                                         args=[index[n]]))
    return out


def stops(logs: dict[str, list[dict[str, Any]]]) -> list[dict[str, Any]]:
    """The nodes that Pacemaker leaves for good as their controller ended with a fatal error, for `Faults`:
    its other daemons and corosync end too, which is a crash of the node for the others."""
    return [{"type": "stopped", "node": n, "t": ev["t"]} for n, lines in logs.items() for ev in lines
            if (line := parsed(ev)) is not None and line.kind == "exit" and line.fields["text"] == "CRM_EX_FATAL"]


def reforms(logs: dict[str, list[dict[str, Any]]], index: dict[str, int], cut: int | None,
            driver_seq: list[dict[str, Any]]) -> list[dict[str, Any]]:
    """The memberships that corosync formed of the same nodes as before: those that a controller logged
    which had one before, and for which none of these logged a change. Their nodes are those whose
    controllers logged them, also one that started later. (After a crash, a node may be back before
    corosync tells the others that it left: the model has a membership for that.)"""
    who: dict[str, set[int]] = {}  # seq -> the nodes that logged it
    changes: dict[str, bool] = {}  # seq -> whether a process that had one before logged a change
    since: dict[str, int] = {}  # seq -> when such a process had last seen another
    times: dict[str, list[int]] = {}  # seq -> when such processes logged it
    for n, lines in logs.items():
        changed, known, last = False, False, 0
        for ev in lines:
            if (line := parsed(ev)) is None:
                continue
            if cut is not None and ev["t"] >= cut:
                if line.kind == "membership-changed":
                    who.setdefault(line.fields["seq"], set()).add(index[n])  # of one before the end
                continue
            if line.kind == "dir-changed":
                changed, known = False, False
            elif line.kind == "controller-node":
                changed = True
            elif line.kind == "membership-changed":
                seq, t = line.fields["seq"], ev["t"] // 1_000_000
                who.setdefault(seq, set()).add(index[n])
                if known:
                    changes[seq] = changed or changes.get(seq, False)
                    times.setdefault(seq, []).append(t)
                    since[seq] = min(last, since.get(seq, last))
                last = t
                changed, known = False, True
    return [reduce_common.spanned(min(times[s]), max(times[s]), kind="reform", args=[sorted(who[s])])
            for s, change in changes.items() if not change
            and not any(o["kind"] == "crash" and since[s] <= o["t"] <= max(times[s]) for o in driver_seq)]


def message_links(nodes: list[Node]) -> dict[Pos, Pos]:
    """The observation `sent` of the message of every `got`."""
    at = {id(o): (j, i) for j, node in enumerate(nodes) for i, o in enumerate(node.out)}
    sent = {queued: at[id(o)] for node in nodes for queued, o in node.sent.items()}
    return {at[id(o)]: sent[queued] for node in nodes for o, queued in node.got if queued in sent}


def reduce(events: list[dict[str, Any]], links: dict[Pos, Pos] | None = None) -> dict[str, Any]:
    """The trace of a run's events (events.jsonl). `links` gets the observation `sent` of every `got`."""
    driver = [ev for ev in events if ev.get("src") == "driver"]
    nodes = sorted({ev["node"] for ev in driver if ev.get("type") == "power"}, key=node_order)
    if not nodes:
        raise UnsupportedError("no nodes")
    index = {n: i for i, n in enumerate(nodes)}
    cut = activity_end(driver)
    logs = {n: daemon_log(events, n, (CONTROLD, BASED)) for n in nodes}
    own = {n: [ev for ev in logs[n] if ev["src"].endswith(CONTROLD)] for n in nodes}
    kinds = {line.kind for lines in own.values() for ev in lines if (line := parsed(ev)) is not None}
    if kinds & {"vote-started", "offer-made"} and "cpg-send" not in kinds:
        raise UnsupportedError("the controllers did not log the messages that they sent")
    # The CIB managers' group tells what the driver's faults do to the membership: a controller may
    # end alone, and leave its own group with that.
    based = {n: [ev for ev in logs[n] if ev["src"].endswith(BASED)] for n in nodes}
    ends = sorted([*driver, *stops(own)], key=lambda e: e["t"])
    faults = Faults(nodes, ends, group_changes(based, "cib"), "CIB managers", KILLED, alone=True)
    driver_seq = [fault(o) for o in faults.make(cut)]
    changes = group_changes(own, GROUP)
    earlier(driver_seq, own)
    driver_seq += kills(driver, own, changes, index, cut)
    driver_seq += reforms(own, index, cut, driver_seq)
    driver_seq.sort(key=lambda o: o["t"])
    messages = Messages(own, operation)
    read = [Node(n, index, messages) for n in nodes]
    for n, node in zip(nodes, read, strict=True):
        for ev in logs[n]:
            if cut is not None and ev["t"] >= cut:
                break
            if (line := parsed(ev)) is None:
                continue
            if ev["src"].endswith(BASED):
                node.based(line)
            else:
                node.read(ev, line)
        node.finish_table()
    if links is not None:
        links.update(message_links(read))
    return {"nodes": len(nodes), "node_names": nodes, "sequences": [*(node.out for node in read), driver_seq]}


def main(argv: list[str] | None = None) -> int:
    return reduce_common.main("reduce_controld", reduce, __doc__ or "", argv)


if __name__ == "__main__":
    raise SystemExit(main())
