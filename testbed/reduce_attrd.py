# SPDX-License-Identifier: GPL-2.0-or-later
"""Reduce a run of the test bed to the trace of its attribute managers that
`pcmk-model validate --model attrd` reads (the form is in PcmkVerif/Cli/AttrdTrace.lean).

For every node, the lines of pacemaker-attrd in the order of the node's log become
observations; only lines of the calls testbed/logcat.py lists are read, by their kind there,
and every other line is left out. A line that names no call (logcat.names_call) makes the
run one the reducer cannot read: it might be one of those calls. The driver's faults become
one more sequence. Times are cut to milliseconds. The trace ends where the driver's activity ends (`activity-end`, or
`heal-all` in a run without it): what follows (healing every fault, the end of the run, the
shutdown) is not modelled.

    kind of line (testbed/logcat.py)    observation
    set, same, kept                     set, same, kept, with the peer that the value came from
    cpg-send                            sent: to the node of its target, or to all, and the
        kind of message, the task its payload shows (MESSAGES; the payload is cut at 200
        characters, but the task is on its first element), with the state of the sender's
        election if the payload reaches it (ELECTION_STATES; a vote has none)
    cpg-deliver                         delivered: from the sender's node, and the kind of the
        message, from the sender's line `cpg-send` of it (Messages)
    request, from a peer                processed (the tasks of TASKS), after the line
        `cpg-deliver` of a message from that peer
    peer                                peer
    broadcast                           client, with the client's ID from the next `request`
        from a client and the sync point from that client's `waitlist` line before it
    alert, timed-out                    alert, timed-out
    client-left                         gave-up: a waiting client closed its connection
    won, new-writer, other-writer,      the same
        lost-writer, lost-voter,
        election-started, presumed
    vote-started                        vote-started (this and the next four only of the
                                            election election-attrd)
    vote-done (Recorded | Peer is not part of our cluster), vote-ignored,
        vote-pass, vote-lost (of a vote, not a no-vote)    counted
    votes-missing                       waiting
    election-timed-out                  election-timed-out
    sync-to                             sync-to
    protocol-to, protocol-all           protocol-to; the version they send is the trace's
                                            `protocol`, and a run in which they send different
                                            ones is unsupported
    delay, no-delay                     delay
    query, then the reply's lines       query
    shutdown                            daemon-crash (stopped), in the driver's sequence: the manager
        stops by itself when it loses the CIB manager or when pacemakerd stops it, and
        leaves its process group as its process ends (at its `exit` line, or its last
        line before the next manager's `dir-changed` or `start`)

A line of a listed call whose message does not fit the call's format makes the run
unsupported, and so do a message received that no line queued, a request from a peer whose
message no line shows received (as in a log without the trace of lib/cluster/cpg.c), and a
message of another task. From corosync's log (whose lines name no call), also in the driver's sequence:

    A new membership (RING) was formed. Members joined: ...    merge

The line of a query does not name the attribute or the host asked for: they come from the
driver, from the command `attrd_updater -n A -Q (-A | -N H)` it was running on that node
(`op-start` to `op-end`), or from the wait step polling for an attribute there
(`step-start` to `step-end`, which asks with `-N`). A query that no such command or step, or
more than one, can explain makes the run unsupported. A reply's values are XML attributes,
unescaped.

Nor does the line of a client's request name the write delay it sets: it comes from the
command `attrd_updater -B V -d D` or `-Y -d D` the driver was running on that node for that
attribute (and value), in whole seconds. A request that sets a delay and that no such
command, or commands with different delays, can explain makes the run unsupported, and so
does a command that gives `-d` with `-U`. (A delay that something other than the driver gives
with a plain update is not seen: the model then creates the attribute without it. And a
request that is logged only after its own command ended, while another command for the same
attribute and value runs, would get that command's delay.)

A node's lines about itself as a peer are left out (the model's connection stands for
them). Value `(unset)`, `unset` and `(null)` mean no value (a client's value `unset` or
`(unset)` makes the run unsupported). A refused update-delay of an attribute the node does
not know is taken to be for the node itself (the workload gives no `-N` with `-Y`). The
driver's faults are timed when the driver began to inject or heal them (`begun`, or for
runs recorded without it the start of the step that injected them), with the `span` in ms until
it recorded the event: they take effect in between. Where a fault takes a node out of the
membership, the span reaches to when corosync on the other nodes noticed, as until then they go
on exchanging messages; a hang or a partition whose loss corosync did not notice before its heal,
or soon after, is left out (for the model, it only delays messages). Where an attribute manager
ends alone, killed or by itself, the span reaches to when the first peer logged that it left. (The
span covers what the rest of the cluster did before it noticed; that the node itself logs nothing
once it is dead or frozen is not checked.) They are: a crash and
reboot or a fencing power-off is `crash`, a kill of pacemaker-attrd `daemon-crash` (of
another daemon, nothing), a hang (or the freeze of the node a fence failure is to fence) and
its heal `hang` and `resume` (none when the node was powered off meanwhile), and a partition
`partition`, with the driver's groups as they are. Nodes merge not when the driver heals a fault
but when corosync forms a membership in which a node joins others: each such membership is one
`merge`, from the first node's line about it to the last one's, whatever it ends (a partition, a
hang, a reboot). A fault or a merge may change nothing for the attribute managers (a fenced node
may be off already, a booting one runs no manager yet): the validator consumes those without a
step where it can, and otherwise rejects the trace (`PcmkVerif.Model.Attrd.Trace`). (An asymmetric
partition, a removal of a node, clearing failures, regular expressions and requests of
several operations are not modelled: the run is unsupported, with the reason). A `delay` (netem,
or a pause of a daemon) is left out: for the model it only delays messages and requests.

    python3 -I testbed/reduce_attrd.py RUN_DIR

prints the trace of the run (its events.jsonl) as JSON; the exit status is 2, with the
reason, when the run is not supported.
"""

from __future__ import annotations

import argparse
import itertools
import json
import re
import sys
from pathlib import Path
from typing import Any, NamedTuple

if __package__ in (None, ""):
    sys.path.insert(0, str(Path(__file__).resolve().parents[1]))

from testbed import logcat  # noqa: E402
from testbed.trace import read_jsonl  # noqa: E402

PROTOCOL_ATTR = "#attrd-protocol"
NO_VALUE = {"(unset)", "unset", "(null)"}

MEMBERSHIP = re.compile(r"^A new membership \((\S+)\) was formed\. Members"
                        r"(?: joined:((?: \d+)+))?(?: left:((?: \d+)+))?")
# The faults that can take a node out of the membership, besides a power-off.
PARTING = ("crash-reboot", "hang", "partition", "fence-failure")
# How long (ms) after the end of an attribute manager a peer's line about it still tells when.
NOTICE = 1000
UNSUPPORTED_TASKS = {"peer-remove", "clear-failure", "refresh", "flush"}
TASKS = {"update": "update", "update-both": "update-both", "update-delay": "update-delay",
         "sync-response": "sync-response", "confirm": "confirm"}
CLIENT_TASKS = {"update", "update-both", "update-delay"}
ELECTION = "election-attrd"  # the name of the attribute managers' election
VOTE_RESULTS = {"Recorded": "recorded", "Peer is not part of our cluster": "foreign"}
# the kinds of messages between attribute managers (their payload's task)
MESSAGES = {"update", "update-both", "update-delay", "sync-response", "confirm", "vote", "no-vote"}
TASK = re.compile(r'\s(?:crm_)?task="([^"]*)"')
# the state of the sender's election in a message (attrd_xml_add_writer writes the number of its
# enum election_result): election_start, and election_error before the manager made its election
ELECTION_STATE = re.compile(r'\sattr_writer="([^"]*)"')
ELECTION_STATES = {"0": "none", "1": "in-progress", "2": "lost", "3": "won", "4": "none"}


class UnsupportedError(Exception):
    """The run has something the model does not cover."""


def query_args(argv: list[str]) -> tuple[str, str | None] | None:
    """The attribute and the host (None for all) an `attrd_updater -Q` command asks for, or
    None for another command. Raises UnsupportedError for a query it cannot read."""
    if not argv or Path(argv[0]).name != "attrd_updater" or not {"-Q", "--query"} & set(argv):
        return None
    opts: dict[str, str] = {}
    for i, a in enumerate(argv):
        for short, long in (("-n", "--name"), ("-N", "--node")):
            if a in (short, long) and i + 1 < len(argv):
                opts[short] = argv[i + 1]
            elif a.startswith(long + "="):
                opts[short] = a.split("=", 1)[1]
    if "-n" not in opts or ("-N" in opts) == bool({"-A", "--all"} & set(argv)):
        raise UnsupportedError(f"a query the reducer cannot read: {' '.join(argv)}")
    return opts["-n"], opts.get("-N")


def seconds(text: str | None) -> int | None:
    """A write delay in seconds (`5` or `5s`), or None for another form."""
    m = re.fullmatch(r"(\d+)s?", text or "")
    return int(m[1]) if m else None


def delay_args(argv: list[str]) -> tuple[str, str | None, int] | None:
    """The attribute, the value (None for `-Y`) and the write delay in seconds that an
    `attrd_updater -B` or `-Y` command sets, or None for another command. Raises
    UnsupportedError for one it cannot read."""
    if not argv or Path(argv[0]).name != "attrd_updater":
        return None
    opts: dict[str, str] = {}
    for i, a in enumerate(argv):
        for short, long in (("-n", "--name"), ("-B", "--update-both"), ("-d", "--delay")):
            if a in (short, long) and i + 1 < len(argv):
                opts[short] = argv[i + 1]
            elif a.startswith(long + "="):
                opts[short] = a.split("=", 1)[1]
            elif a.startswith(short) and len(a) > 2:  # a long option starts with "--"
                opts[short] = a[2:]
    only = bool({"-Y", "--update-delay"} & set(argv))
    if not only and "-B" not in opts and "-d" not in opts:
        return None
    delay = seconds(opts.get("-d"))
    if "-n" not in opts or delay is None or only == ("-B" in opts):
        raise UnsupportedError(f"a write delay the reducer cannot read: {' '.join(argv)}")
    return opts["-n"], opts.get("-B"), delay


def parsed(ev: dict[str, Any]) -> logcat.Line | None:
    """The line of the log event `ev` as testbed/logcat.py reads it, or None for a call it does
    not list. Raises UnsupportedError for a line of a listed call that does not fit its format."""
    try:
        return logcat.parse(ev)
    except logcat.LogFormatError as e:
        raise UnsupportedError(str(e)) from e


def value(text: str) -> str | None:
    return None if text in NO_VALUE else text


def running(start: int, end: int | None, t: int) -> bool:
    """Whether a command of the driver from `start` to `end` (None: never recorded) ran at
    the log time `t` (all in ns), which is cut to milliseconds."""
    ms = t // 1_000_000
    return start // 1_000_000 <= ms and (end is None or ms <= end // 1_000_000)


def message_kind(me: str, payload: str) -> str:
    """The kind of a message that node `me` queued, from the start of its payload: the task
    on its first element (`crm_task` for the election's)."""
    m = TASK.search(payload.split(">", 1)[0])
    if m is None:
        raise UnsupportedError(f"{me}: a message whose payload shows no task: {payload[:80]!r}")
    if m[1] in UNSUPPORTED_TASKS:
        raise UnsupportedError(f"{me}: a request {m[1]} to peers")
    if m[1] not in MESSAGES:
        raise UnsupportedError(f"{me}: a message of task {m[1]}")
    return m[1]


def election_state(me: str, payload: str) -> str | None:
    """The state of its election that node `me` gave in a message that it queued, or None when the
    start of the payload does not reach it (or a vote, which has none)."""
    m = ELECTION_STATE.search(payload.split(">", 1)[0])
    if m is None:
        return None
    if m[1] not in ELECTION_STATES:
        raise UnsupportedError(f"{me}: a message with the state {m[1]} of its election")
    return ELECTION_STATES[m[1]]


class Messages:
    """The messages the attribute managers queued for their process group, by the sender's node
    and process and its number for them, and when each manager began: to tell what kind of
    message a manager received, and from whom.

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
    the process that sent them."""

    def __init__(self, lines: dict[str, list[dict[str, Any]]]) -> None:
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
                        (ev["t"], message_kind(me, f["payload"]), f["target"]))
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


class Reducer:
    """Collects the observations of every node, then numbers the attributes."""

    def __init__(self, nodes: list[str], messages: Messages | None = None) -> None:
        self.nodes = nodes
        self.messages = messages if messages is not None else Messages({})
        self.index = {n: i for i, n in enumerate(nodes)}
        self.attrs: set[str] = set()
        self.protocol: str | None = None
        self.requests = 0
        # (node, start, end or None, attribute, host or None): the driver's queries, in ns
        self.queries: list[tuple[str, int, int | None, str, str | None]] = []
        # (node, start, end or None, attribute, value or None, seconds): its write delays
        self.delays: list[tuple[str, int, int | None, str, str | None, int]] = []
        # the line queueing a message, (node, pid, number, ns) -> its observation `sent`, as
        # (sequence, position); and every observation `delivered` with the line it came from
        self.sent_obs: dict[tuple[str, int, int, int], tuple[int, int]] = {}
        self.delivered_obs: list[tuple[tuple[int, int], tuple[str, int, int, int]]] = []

    def driver_commands(self, events: list[dict[str, Any]]) -> None:
        """Collect when the driver was querying which attribute on which node, and setting
        which write delay."""
        ends = {(ev.get("op_id"), ev.get("node")): ev["t"] for ev in events
                if ev["type"] == "op-end"}
        step_ends = {ev.get("step"): ev["t"] for ev in events if ev["type"] == "step-end"}
        for ev in events:
            if ev["type"] == "op-start":
                argv = ev.get("argv") or []
                end = ends.get((ev["op_id"], ev["node"]))
                if (q := query_args(argv)) is not None:
                    self.queries.append((ev["node"], ev["t"], end, *q))
                if (d := delay_args(argv)) is not None:
                    self.delays.append((ev["node"], ev["t"], end, *d))
            elif ev["type"] == "step-start" and ev.get("wait") == "attribute":
                self.queries.append((ev["node"], ev["t"], step_ends.get(ev["step"]),
                                     ev["name"], ev["host"]))

    def node(self, name: str) -> int:
        if name not in self.index:
            raise UnsupportedError(f"unknown node {name}")
        return self.index[name]

    def attr(self, name: str) -> str:
        self.attrs.add(name)
        return name

    def version(self, me: str, version: str) -> None:
        """Note the protocol version a manager of node `me` sent: the model has one for all."""
        if self.protocol not in (None, version):
            raise UnsupportedError(f"{me}: attrd protocol version {version}, and {self.protocol} "
                                   "before")
        self.protocol = version

    def node_sequence(self, me: str, lines: list[dict[str, Any]]) -> list[dict[str, Any]]:
        """The observations of one node's attribute manager (attribute names still as
        strings, numbered at the end)."""
        out: list[dict[str, Any]] = []
        pending: dict[str, Any] | None = None  # a client's broadcast waiting for its request line
        waits: dict[str, str] = {}  # client -> the sync point it waits for
        clients: dict[str, int] = {}  # client of this process -> the trace's request
        query: dict[str, Any] | None = None
        pid, began = None, 0  # `began`: when the pending request was logged, in ns
        since = 0  # when the process began, in ns
        received: int | None = None  # the sender of the message received last, if not processed
        joined: dict[str, int] = {}  # peer -> when this process last logged that it joined, in ns
        begins = beginnings(lines)
        for i, ev in enumerate(lines):
            if ev.get("pid") != pid:
                if pending is not None:
                    raise UnsupportedError(f"{me}: a broadcast without the line of its request")
                pid, pending, waits, clients, query = ev.get("pid"), None, {}, {}, None
                since, received, joined = ev["t"], None, {}
            if i in begins:
                since, received, joined = ev["t"], None, {}
            line, t = parsed(ev), ev["t"] // 1_000_000
            if line is not None and line.kind == "peer" and line.fields["change"] == "now":
                joined[line.fields["node"]] = ev["t"]
            if query is not None and (line is None or line.kind != "reply"):
                query = None
            obs = None if line is None else self.line(me, line, t)
            if obs is None:
                pass
            elif obs["kind"] == "delivered":
                assert line is not None
                sender, obs["msg"], queued = self.messages.received(me, ev["t"], since, joined,
                                                                    line.fields)
                obs["peer"] = received = self.node(sender)
                self.delivered_obs.append(((self.index[me], len(out)), queued))
                out.append(obs)
            elif obs["kind"] == "sent":
                assert line is not None
                key = (me, int(ev.get("pid", 0)), int(line.fields["id"]), ev["t"])
                self.sent_obs[key] = (self.index[me], len(out))
                out.append(obs)
            elif obs["kind"] == "processed":
                if received != obs["peer"]:
                    raise UnsupportedError(f"{me}: a request from peer {self.nodes[obs['peer']]} "
                                           "whose message no line shows received (a log without "
                                           "the trace of lib/cluster/cpg.c)")
                received = None
                out.append(obs)
            elif obs["kind"] == "client-line":
                began = ev["t"]
                pending = {"t": t, "kind": "client", "attr": obs["attr"], "host": obs["host"],
                           "value": obs["value"], "writer": obs["writer"]}
                out.append(pending)
            elif obs["kind"] == "waitlist":
                waits[obs["client"]] = obs["wait"]
            elif obs["kind"] == "client-request":
                task, client = obs["task"], obs["client"]
                if task in UNSUPPORTED_TASKS:
                    raise UnsupportedError(f"{me}: a request {task} from a client")
                if task not in CLIENT_TASKS:
                    continue
                if pending is None:
                    why = logcat.reason(obs["reason"] or "")
                    if task == "update-delay" and why is not None and why.kind == "no-attribute":
                        pending = {"t": t, "kind": "client", "attr": self.attr(why.fields["attr"]),
                                   "host": self.index[me], "value": None, "writer": None}
                        began = ev["t"]
                        out.append(pending)
                    else:
                        raise UnsupportedError(f"{me}: a request {task} from a client without a "
                                          "broadcast (several operations, a regular "
                                          "expression or an error)")
                self.requests += 1
                clients[client] = self.requests
                pending.update(request=self.requests, wait=waits.pop(client, "no"),
                               task=task, delay=self.delay_set(me, began, task, pending))
                pending = None
            elif obs["kind"] in ("alert", "timed-out"):
                client = obs.pop("client")
                if client not in clients:
                    raise UnsupportedError(f"{me}: an answer to client {client} of no request")
                obs["request"] = clients[client]
                out.append(obs)
            elif obs["kind"] == "query":
                attr, host = self.asked(me, ev["t"])
                query = {**obs, "attr": self.attr(attr), "host": host, "replied": False}
                out.append(query)
            elif obs["kind"] == "reply-attr":
                if query is not None:
                    query["replied"] = True
                    # no name: the node does not know the attribute, and the reply is empty
                    if obs["attr"] is not None and obs["attr"] != query["attr"]:
                        raise UnsupportedError(f"{me}: a reply about {obs['attr']} to a query "
                                               f"of {query['attr']}")
            elif obs["kind"] == "reply-node":
                if query is not None:
                    query["values"].append([obs["host"], obs["value"]])
            else:
                out.append(obs)
        if pending is not None:
            raise UnsupportedError(f"{me}: a broadcast without the line of its request")
        for o in out:
            if o["kind"] == "query" and not o.pop("replied"):
                raise UnsupportedError(f"{me}: a query without its reply")
        return out

    def delay_set(self, me: str, t: int, task: str, request: dict[str, Any]) -> int | None:
        """The write delay in seconds (None for a request that sets none) that the client's
        `request` of node `me`, logged at `t` (ns), sets: from the driver's commands running
        there then for its attribute, and its value if it sets one."""
        if task == "update":
            return None
        v = request["value"] if task == "update-both" else None
        found = {d for (n, start, end, a, x, d) in self.delays
                 if n == me and a == request["attr"] and x == v and running(start, end, t)}
        if len(found) != 1:
            raise UnsupportedError(f"{me}: a request {task} of {request['attr']} for which the "
                                   f"driver's commands give {len(found)} delays")
        return found.pop()

    def asked(self, me: str, t: int) -> tuple[str, int | None]:
        """The attribute and the host (None for all) of the query node `me` received at `t`
        (ns), from the driver's command or wait step running there then."""
        found = {(a, h) for (n, start, end, a, h) in self.queries
                 if n == me and running(start, end, t)}
        if len(found) != 1:
            raise UnsupportedError(f"{me}: a query that {len(found)} commands of the driver "
                                   "explain")
        attr, host = found.pop()
        return attr, None if host is None else self.node(host)

    def line(self, me: str, line: logcat.Line, t: int) -> dict[str, Any] | None:
        """The observation of one line, or a piece of one."""
        f, kind = line.fields, line.kind
        if kind == "set":
            return {"t": t, "kind": "set", "attr": self.attr(f["attr"]), "host": self.node(f["host"]),
                    "old": value(f["old"]), "new": value(f["new"]), "peer": self.node(f["peer"])}
        if kind == "same":
            return {"t": t, "kind": "same", "attr": self.attr(f["attr"]), "host": self.node(f["host"]),
                    "value": value(f["value"]), "peer": self.node(f["peer"])}
        if kind == "kept":
            return {"t": t, "kind": "kept", "attr": self.attr(f["attr"]), "host": self.node(f["host"]),
                    "mine": value(f["mine"]), "theirs": value(f["theirs"]), "peer": self.node(f["peer"])}
        if kind == "request":
            return self.request_line(me, f, t)
        if kind == "peer":
            if f["node"] == me:
                return None
            return {"t": t, "kind": "peer", "node": self.node(f["node"]), "joined": f["change"] == "now"}
        if kind == "protocol-to":
            self.version(me, f["version"])
            return {"t": t, "kind": "protocol-to", "peer": self.node(f["peer"])}
        if kind == "protocol-all":
            self.version(me, f["version"])
            return {"t": t, "kind": "protocol-to", "peer": None}
        if kind == "broadcast":
            if f["value"] in ("unset", "(unset)"):
                raise UnsupportedError(f"{me}: a client's value {f['value']}")
            return {"kind": "client-line", "attr": self.attr(f["attr"]), "host": self.node(f["host"]),
                    "value": value(f["value"]), "writer": f["writer"] != ""}
        if kind == "waitlist":
            return {"kind": "waitlist", "client": f["client"], "wait": f["wait"]}
        if kind == "alert":
            return {"t": t, "kind": "alert", "client": f["client"], "wait": f["wait"]}
        if kind == "timed-out":
            return {"t": t, "kind": "timed-out", "client": f["client"]}
        if kind == "client-left":
            return {"t": t, "kind": "gave-up", "left": int(f["count"])}
        if kind in ("won", "election-started"):
            return {"t": t, "kind": kind}
        if kind in ("new-writer", "other-writer", "lost-writer", "lost-voter", "presumed"):
            return {"t": t, "kind": kind, "peer": self.node(f["peer"])}
        if f.get("name") == ELECTION and (o := self.election_line(line, t)) is not None:
            return o
        if kind == "sync-to":
            peer = None if f["peer"] == "all peers" else self.node(f["peer"])
            return {"t": t, "kind": "sync-to", "peer": peer}
        if kind == "delay":
            if int(f["ms"]) % 1000:
                raise UnsupportedError(f"{me}: a write delay of {f['ms']} ms")
            return {"t": t, "kind": "delay", "attr": self.attr(f["attr"]), "delay": int(f["ms"]) // 1000}
        if kind == "no-delay":
            return {"t": t, "kind": "delay", "attr": self.attr(f["attr"]), "delay": 0}
        if kind == "query":
            return {"t": t, "kind": "query", "values": []}
        if kind == "reply" and f["element"] == "build_query_reply":
            return {"kind": "reply-attr", "attr": f.get("attr_name")}
        if kind == "reply" and f["element"] == "node":
            return {"kind": "reply-node", "host": self.node(f["attr_host"]), "value": f.get("attr_value")}
        if kind == "regex":
            raise UnsupportedError(f"{me}: an update by regular expression")
        if kind == "cpg-send":
            to = None if f["target"] == "all" else self.node(f["target"])
            return {"t": t, "kind": "sent", "to": to, "msg": message_kind(me, f["payload"]),
                    "election": election_state(me, f["payload"])}
        if kind == "cpg-deliver":
            return {"t": t, "kind": "delivered"}
        return None

    def request_line(self, me: str, f: dict[str, str], t: int) -> dict[str, Any] | None:
        """The observation of the line of a processed request (a piece of one from a client)."""
        task = f["op"]
        if f["origin_type"] == "client":
            return {"kind": "client-request", "task": task, "client": f["origin"],
                    "reason": f["reason"] if f["open"] else None}
        if f["origin_type"] != "peer":
            return None
        if task in UNSUPPORTED_TASKS:
            raise UnsupportedError(f"{me}: a request {task} from a peer")
        if task not in TASKS:
            return None
        return {"t": t, "kind": "processed", "task": TASKS[task], "peer": self.node(f["origin"])}

    def election_line(self, line: logcat.Line, t: int) -> dict[str, Any] | None:
        """The observation of a line of the attribute managers' election (lib/cluster/election.c)."""
        f, kind = line.fields, line.kind

        def counted(result: str) -> dict[str, Any]:
            return {"t": t, "kind": "counted", "peer": self.node(f["peer"]), "round": int(f["round"]),
                    "no_vote": f["op"] == "no-vote", "result": result}

        if kind == "vote-started":
            return {"t": t, "kind": "vote-started", "round": int(f["round"])}
        if kind == "vote-done" and f["op"] in ("vote", "no-vote") and f["reason"] in VOTE_RESULTS:
            return counted(VOTE_RESULTS[f["reason"]])
        if kind == "vote-ignored" and f["op"] in ("vote", "no-vote"):
            return counted("ignored")
        if kind in ("vote-pass", "vote-lost") and f["op"] == "vote":
            return counted(kind.removeprefix("vote-"))
        if kind == "votes-missing":
            return {"t": t, "kind": "waiting", "missing": int(f["missing"]), "members": int(f["members"])}
        if kind == "election-timed-out":
            return {"t": t, "kind": "election-timed-out"}
        return None

    def driver_sequence(self, events: list[dict[str, Any]], run: Run) -> list[dict[str, Any]]:
        """The faults among the driver's `events`."""
        rings = run.rings
        out: list[dict[str, Any]] = []
        hung: set[str] = set()
        names = set(self.nodes)

        def fault(t: int, until: int | None = None, **obs: Any) -> None:
            """Add a fault that took effect between `t` and the driver's event `ev`, or
            `until` (ms) if that is later."""
            out.append(spanned(t, max(ev["t"] // 1_000_000, until or 0), **obs))

        def crash(t: int, node: str) -> None:
            hung.discard(node)
            fault(t, loss(rings, t, None, {node}, names - {node}), kind="crash", node=self.node(node))

        step_start: dict[str, Any] | None = None
        for ev in events:
            t, typ = ev["t"] // 1_000_000, ev["type"]
            if typ == "step-start":
                step_start = ev
            if typ in ("fault", "heal"):
                if "begun" in ev:
                    t = ev["begun"] // 1_000_000
                elif step_start is not None and typ in step_start:
                    t = step_start["t"] // 1_000_000
            if typ == "power" and ev.get("state") == "off":
                crash(t, ev["node"])
            elif typ in ("fault", "heal"):
                heal = typ == "heal"
                fid = ev.get("id")
                if fid == "crash-reboot" and not heal:
                    crash(t, ev["node"])
                elif fid == "daemon-crash" and not heal and ev.get("daemon") == "pacemaker-attrd":
                    fault(t, run.end(ev["node"], t, ev["t"] // 1_000_000), kind="daemon-crash",
                          node=self.node(ev["node"]))
                elif fid == "hang" or (fid == "fence-failure" and ev.get("node")):
                    # a fence failure freezes the node it is to fence for its window
                    node = ev["node"]
                    if not heal:
                        left = loss(rings, t, run.healed(ev), {node}, names - {node})
                        if left is None:
                            continue  # not noticed (a delay), or the node was apart already
                        hung.add(node)
                        fault(t, left, kind="hang", node=self.node(node))
                    elif node in hung:  # not if it was powered off meanwhile
                        hung.discard(node)
                        fault(t, kind="resume", node=self.node(node))
                elif fid == "partition" and not heal:
                    if ev.get("asymmetric"):
                        raise UnsupportedError("an asymmetric partition")
                    groups = sorted(sorted(self.node(n) for n in g) for g in ev["groups"])
                    left = max((x for g in ev["groups"]
                                if (x := loss(rings, t, run.healed(ev), names - set(g), set(g)))
                                is not None), default=None)
                    if left is not None:  # else not noticed: a delay
                        fault(t, left, kind="partition", groups=groups)
        return out

    def stops(self, me: str, lines: list[dict[str, Any]], run: Run) -> list[dict[str, Any]]:
        """When the attribute manager of node `me` stopped by itself, for the driver's sequence: it
        leaves its process group as its process ends, after its last line."""
        out = []
        begins = beginnings(lines)
        for i, ev in enumerate(lines):
            if (line := parsed(ev)) is not None and line.kind == "shutdown":
                # Without the line of its exit, the manager's last line is the one before the next
                # manager's, which the PID alone does not tell: after a reboot it may be the same.
                until = min((b for b in begins if b > i), default=len(lines))
                own = list(itertools.takewhile(lambda x, pid=ev["pid"]: x["pid"] == pid,  # type: ignore[misc]
                                               lines[i:until]))
                end = next((x for x in own if exited(x)), own[-1])
                t, last = ev["t"] // 1_000_000, end["t"] // 1_000_000
                out.append(spanned(t, run.end(me, t, last), kind="daemon-crash", node=self.node(me),
                                   stopped=True))
        return out


def beginnings(lines: list[dict[str, Any]]) -> set[int]:
    """The positions in a node's `lines`, in the order of its log, at which an attribute manager
    begins: its line `dir-changed`, or its line `start` when that one is missing. The two of one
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


def exited(ev: dict[str, Any]) -> bool:
    """Whether `ev` is the line of an attribute manager's exit."""
    return (line := parsed(ev)) is not None and line.kind == "exit" and line.fields["name"] == "pacemaker-attrd"


def spanned(t: int, until: int, **obs: Any) -> dict[str, Any]:
    """An observation of the driver's sequence that took effect between `t` and `until` (ms)."""
    return {"t": t, **obs, **({"span": until - t} if until > t else {})}


class Run:
    """What tells when the faults of a run took effect. It is read from the whole run: a fault near
    the end of the trace may be noticed, or healed, only after it."""

    def __init__(self, events: list[dict[str, Any]]) -> None:
        self.rings = memberships(events)
        nodes = {ev["node"] for ev in events if ev.get("type") == "power"}
        # How long (ms) after the heal of a fault corosync may still notice a loss it was about to
        # agree on: its consensus timeout, 1.2 times the token timeout, which is the 3000 ms of
        # testbed/lab.py and 650 ms for each node beyond two; and some time to log it.
        self.consensus = (3000 + 650 * max(0, len(nodes) - 2)) * 6 // 5 + 100
        self.driver = [ev for ev in events if ev.get("src") == "driver"]
        # when (ms) a manager logged that a peer's had left, and the peer
        self.leaves = sorted((ev["t"] // 1_000_000, line.fields["node"]) for ev in events
                             if str(ev.get("src")).endswith("/pacemaker-attrd")
                             and (line := parsed(ev)) is not None and line.kind == "peer"
                             and line.fields["change"] != "now")

    def healed(self, fault: dict[str, Any]) -> int | None:
        """Until when (ms) corosync may notice a loss that the driver's event `fault` caused: some
        time after its heal, but not after the next fault that can cause one; None if it was never healed."""
        later = [ev for ev in self.driver if ev["t"] > fault["t"]]
        heal = next((ev["t"] for ev in later if ev["type"] == "heal-all" or (
            ev["type"] == "heal" and all(ev.get(k) == fault.get(k) for k in ("id", "node", "groups")))),
            None)
        if heal is None:
            return None
        after: list[int] = [ev.get("begun", ev["t"]) // 1_000_000 for ev in later if ev["t"] > heal and (
            (ev["type"] == "fault" and ev.get("id") in PARTING)
            or (ev["type"] == "power" and ev.get("state") == "off"))]
        return min([int(heal) // 1_000_000 + self.consensus, *after])

    def end(self, node: str, t: int, last: int) -> int:
        """When (ms) the attribute manager of `node`, which began to end at `t` and did not end before
        `last`, had left its process group: when the first peer said so, or `last` if none did."""
        return next((x for x, peer in self.leaves if peer == node and t <= x <= last + NOTICE), last)


class Ring(NamedTuple):
    """What one node's corosync logged about a new membership: when (ms), the node, the
    membership, and the nodes that joined and left it."""

    t: int
    node: str
    ring: str
    joined: set[str]
    left: set[str]


def memberships(events: list[dict[str, Any]]) -> list[Ring]:
    """The memberships corosync formed, as every node logged them, by time."""
    out = []
    for ev in events:
        node, _, prog = str(ev.get("src")).partition("/")
        if prog == "corosync" and (m := MEMBERSHIP.match(ev.get("msg", ""))):
            # the test bed's node<i> has the node ID i
            joined, left = ({f"node{i}" for i in (x or "").split()} for x in (m[2], m[3]))
            out.append(Ring(ev["t"] // 1_000_000, node, m[1], joined, left))
    return sorted(out, key=lambda x: x.t)


def loss(rings: list[Ring], t: int, until: int | None, gone: set[str], rest: set[str]) -> int | None:
    """When (ms) the last of the nodes `rest` that did so noticed that the nodes `gone` had left
    the membership, after a fault that parted them at `t`; None if they came back, the time `until`
    passed, or the log ended, before any did."""
    seen: dict[str, int] = {}
    for x in rings:
        if until is not None and x.t > until:
            break
        if x.t < t or x.node not in rest or x.node in seen:
            continue
        if x.left & gone:
            seen[x.node] = x.t
        elif x.joined & gone or not x.joined | x.left:
            break  # `gone` joined again, or a membership formed anew without a change
    return max(seen.values(), default=None)


def merges(rings: list[Ring]) -> list[dict[str, Any]]:
    """The memberships in which some node joined others, for the driver's sequence."""
    out = []
    for ring in sorted({x.ring for x in rings if x.joined - {x.node}}):
        times = [x.t for x in rings if x.ring == ring]
        out.append(spanned(min(times), max(times), kind="merge"))
    return out


def reduce(events: list[dict[str, Any]],
           links: dict[tuple[int, int], tuple[int, int]] | None = None) -> dict[str, Any]:
    """The trace of a run's events (events.jsonl). Given `links`, also fills it with the
    message every observation `delivered` received: its position (sequence, index in it) maps
    to that of the observation `sent` that queued the message. (Kept out of the trace, whose
    form PcmkVerif/Cli/AttrdTrace.lean reads.)"""
    driver = [ev for ev in events if ev.get("src") == "driver"]
    run = Run(events)
    cut = next((ev["t"] for ev in driver if ev.get("type") == "activity-end"),
               next((ev["t"] for ev in driver if ev.get("type") == "heal-all"), None))
    if cut is not None:
        events = [ev for ev in events if ev.get("t", 0) < cut]
        driver = [ev for ev in driver if ev["t"] < cut]
    nodes = sorted({ev["node"] for ev in driver if ev.get("type") == "power"}
                   | {ev["host"] for ev in events if ev.get("type") == "log" and "host" in ev})
    if not nodes:
        raise UnsupportedError("no nodes")
    logs: dict[str, list[dict[str, Any]]] = {}
    for n in nodes:
        lines = [ev for ev in events
                 if ev.get("type") == "log" and ev.get("src") == f"{n}/pacemaker-attrd"]
        if (bad := next((ev for ev in lines if not logcat.names_call(ev)), None)) is not None:
            text = bad.get("msg", bad.get("raw", ""))
            raise UnsupportedError(f"a line of pacemaker-attrd on {n} names no call: {text[:200]!r}")
        lines.sort(key=lambda ev: ev["seq"])
        logs[n] = lines
    r = Reducer(nodes, Messages(logs))
    r.driver_commands(driver)
    seqs: list[list[dict[str, Any]]] = []
    faults: list[dict[str, Any]] = []
    for n in nodes:
        seqs.append(r.node_sequence(n, logs[n]))
        faults += r.stops(n, logs[n], run)
    faults += r.driver_sequence(driver, run) + merges(memberships(events))
    if links is not None:
        for at, queued in r.delivered_obs:
            links[at] = r.sent_obs[queued]
    # a fault is timed when it began, and may be recorded after a later event
    seqs.append(sorted(faults, key=lambda o: (o["t"], o["kind"])))
    others = sorted(r.attrs - {PROTOCOL_ATTR})
    number = {PROTOCOL_ATTR: 0} | {a: i + 1 for i, a in enumerate(others)}
    for seq in seqs:
        for o in seq:
            if "attr" in o:
                o["attr"] = number[o["attr"]]
    return {"nodes": len(nodes), "attrs": len(others), "protocol": r.protocol or "",
            "attributes": [PROTOCOL_ATTR, *others], "node_names": nodes, "sequences": seqs}


def main(argv: list[str] | None = None) -> int:
    ap = argparse.ArgumentParser(prog="testbed/reduce_attrd.py",
                                 description=__doc__.split("\n\n")[0])
    ap.add_argument("run", type=Path, help="a run directory of testbed/run.py")
    args = ap.parse_args(argv)
    try:
        trace = reduce(read_jsonl(args.run / "events.jsonl"))
    except UnsupportedError as e:
        print(f"reduce_attrd: unsupported: {e}", file=sys.stderr)
        return 2
    print(json.dumps(trace))
    return 0


if __name__ == "__main__":
    sys.exit(main())
