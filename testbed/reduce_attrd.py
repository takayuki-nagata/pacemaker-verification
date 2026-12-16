# SPDX-License-Identifier: GPL-2.0-or-later
"""Reduce a run of the test bed to the trace of its attribute managers that
`pcmk-model validate --model attrd` reads (the form is in PcmkVerif/Cli/AttrdTrace.lean).

For every node, the lines of pacemaker-attrd in the order of the node's log become
observations; only lines from the format strings of Pacemaker 2.1.11 named below are read,
and every other line is left out. The driver's faults become one more sequence. Times are
cut to milliseconds. The trace ends where the driver's activity ends (`activity-end`, or
`heal-all` in a run without it): what follows (healing every fault, the end of the run, the
shutdown) is not modelled.

    Setting A[H]: OLD -> NEW | from P ...           set       (attrd_corosync.c:update_attr_on_host)
    A[H] from P is unchanged (V)                    same
    A[H]: local value 'X' takes priority over 'Y'   kept
    Processed T request from peer P: ...            processed (attrd_messages.c:attrd_handle_request)
    Node P[ID] is now / no longer a peer            peer      (attrd_corosync.c:attrd_peer_change_cb)
    Broadcasting A[H]=V[ (writer)]                  client    (attrd_ipc.c:attrd_client_update),
        with the client's ID from the next `Processed T request from client C` and the sync
        point from `Added client C to waitlist for S sync point` (attrd_sync.c) before it
    Alerting client C for reached S sync point      alert     (attrd_sync.c)
    Timed out waiting for confirmations for client C  timed-out
    N clients now on waitlist                       gave-up: a waiting client closed its
        connection (from attrd_remove_client_from_waitlist only)
    Recorded local node as attribute writer         won       (attrd_elections.c)
    Recorded new attribute writer: P                new-writer
    Detected another attribute writer (P)           other-writer
    Lost attribute writer P                         lost-writer
    Starting an election to determine the writer    election-started
    Started election-attrd round N                  vote-started (lib/cluster/election.c)
    Processed election-attrd round N OP ... from P (Recorded | Peer is not part of our cluster),
    Not counting election-attrd round N OP from P,
    election-attrd round N (...) pass: / lost: OP from P   counted
    election-attrd still waiting on K of M votes    waiting
    election-attrd timed out                        election-timed-out
    Election lost, presuming P is writer            presumed  (attrd_elections.c)
    Syncing values to P | all peers                 sync-to   (attrd_corosync.c:attrd_peer_sync)
    Sending / Broadcasting attrd protocol version   protocol-to (attrd_messages.c:attrd_send_protocol)
    Update attribute A delay to / to remove delay   delay     (attrd_attributes.c)
    Query arrived from C, then the reply's lines    query     (attrd_ipc.c, attrd_messages.c)
    Shutting down attribute manager                 daemon-crash, in the driver's sequence
        (pacemaker-attrd.c:main): the manager stops by itself when it loses the CIB manager or
        when pacemakerd stops it, and leaves its process group as its process ends

and from corosync's log, also in the driver's sequence:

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
import html
import itertools
import json
import re
import sys
from pathlib import Path
from typing import Any, NamedTuple

if __package__ in (None, ""):
    sys.path.insert(0, str(Path(__file__).resolve().parents[1]))

from testbed.trace import read_jsonl  # noqa: E402

PROTOCOL_ATTR = "#attrd-protocol"
NO_VALUE = {"(unset)", "unset", "(null)"}

SET = re.compile(r"^Setting (\S+)\[(\S+)\](?: in \S+)?: (.*) -> (.*) \| from \S+ with ")
SAME = re.compile(r"^(\S+)\[(\S+)\] from \S+ is unchanged \((.*)\)(?:, forcing write)?$")
KEPT = re.compile(r"^(\S+)\[(\S+)\]: local value '(.*)' takes priority over '(.*)' from \S+$")
PEER_REQUEST = re.compile(r"^Processed (\S+) request from peer (\S+): ")
CLIENT_REQUEST = re.compile(r"^Processed (\S+) request from client (\S+): (\S+)(?: \((.*)\))?$")
PEER = re.compile(r"^Node (\S+)\[\d+\] is (now|no longer) a peer$")
PROTOCOL_TO = re.compile(r"^Sending attrd protocol version \S+ for node \S+ to node ([^\s\[]+)\[")
PROTOCOL_ALL = re.compile(r"^Broadcasting attrd protocol version (\S+) for node ")
BROADCAST = re.compile(r"^Broadcasting (\S+)\[(\S+)\]=(.*?)( \(writer\))?$")
WAITLIST = re.compile(r"^Added client (\S+) to waitlist for (\S+) sync point$")
ALERT = re.compile(r"^Alerting client (\S+) for reached (\S+) sync point$")
TIMED_OUT = re.compile(r"^Timed out waiting for confirmations for client (\S+)$")
WAITING = re.compile(r"^(\d+) clients now on waitlist$")
WON = re.compile(r"^Recorded local node as attribute writer ")
NEW_WRITER = re.compile(r"^Recorded new attribute writer: (\S+) \(was ")
OTHER_WRITER = re.compile(r"^Detected another attribute writer \((\S+)\)")
LOST_WRITER = re.compile(r"^Lost attribute writer (\S+)$")
ELECTION = re.compile(r"^Starting an election to determine the writer$")
VOTE_STARTED = re.compile(r"^Started election-attrd round (\d+)$")
VOTE_DONE = re.compile(r"^Processed election-attrd round (\d+) (vote|no-vote) "
                       r"\(current round \d+\) from (\S+) "
                       r"\((Recorded|Peer is not part of our cluster)\)$")
VOTE_IGNORED = re.compile(r"^Not counting election-attrd round (\d+) (vote|no-vote) from (\S+) "
                          r"because no election in progress$")
VOTE_COMPARED = re.compile(r"^election-attrd round (\d+) \(owner node ID \S+\) (pass|lost): "
                           r"(vote) from (\S+) ")
VOTES_MISSING = re.compile(r"^election-attrd still waiting on (\d+) of (\d+) votes$")
ELECTION_TIMED_OUT = re.compile(r"^election-attrd timed out")
PRESUMED = re.compile(r"^Election lost, presuming (\S+) is writer for now$")
REGEX = re.compile(r"^Setting (\S+) to (.*)$")
SYNC_TO = re.compile(r"^Syncing values to (.+)$")
DELAY = re.compile(r"^Update attribute (\S+) (?:delay to (\d+)ms |to remove delay$)")
QUERY = re.compile(r"^Query arrived from ")
# The first lines of a manager.
START = re.compile(r"^(Changed active directory to |Starting Pacemaker node attribute manager\b)")
EXIT = re.compile(r"^Exiting pacemaker-attrd\b")
SHUTDOWN = re.compile(r"^Shutting down attribute manager$")
MEMBERSHIP = re.compile(r"^A new membership \((\S+)\) was formed\. Members"
                        r"(?: joined:((?: \d+)+))?(?: left:((?: \d+)+))?")
# The faults that can take a node out of the membership, besides a power-off.
PARTING = ("crash-reboot", "hang", "partition", "fence-failure")
# How long (ms) after the end of an attribute manager a peer's line about it still tells when.
NOTICE = 1000
REPLY_ATTR = re.compile(r"^Reply\s+<build_query_reply\b(.*?)/?>$")
REPLY_NODE = re.compile(r"^Reply\s+<node\b(.*?)/>$")
XML_ATTR = re.compile(r'(\w+)="([^"]*)"')
UNSUPPORTED_TASKS = {"peer-remove", "clear-failure", "refresh", "flush"}
TASKS = {"update": "update", "update-both": "update-both", "update-delay": "update-delay",
         "sync-response": "sync-response", "confirm": "confirm"}
CLIENT_TASKS = {"update", "update-both", "update-delay"}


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
            elif re.match(short + "[^-]", a):
                opts[short] = a[2:]
    only = bool({"-Y", "--update-delay"} & set(argv))
    if not only and "-B" not in opts and "-d" not in opts:
        return None
    delay = seconds(opts.get("-d"))
    if "-n" not in opts or delay is None or only == ("-B" in opts):
        raise UnsupportedError(f"a write delay the reducer cannot read: {' '.join(argv)}")
    return opts["-n"], opts.get("-B"), delay


def value(text: str) -> str | None:
    return None if text in NO_VALUE else text


def running(start: int, end: int | None, t: int) -> bool:
    """Whether a command of the driver from `start` to `end` (None: never recorded) ran at
    the log time `t` (all in ns), which is cut to milliseconds."""
    ms = t // 1_000_000
    return start // 1_000_000 <= ms and (end is None or ms <= end // 1_000_000)


class Reducer:
    """Collects the observations of every node, then numbers the attributes."""

    def __init__(self, nodes: list[str]) -> None:
        self.nodes = nodes
        self.index = {n: i for i, n in enumerate(nodes)}
        self.attrs: set[str] = set()
        self.protocol: str | None = None
        self.requests = 0
        # (node, start, end or None, attribute, host or None): the driver's queries, in ns
        self.queries: list[tuple[str, int, int | None, str, str | None]] = []
        # (node, start, end or None, attribute, value or None, seconds): its write delays
        self.delays: list[tuple[str, int, int | None, str, str | None, int]] = []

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

    def node_sequence(self, me: str, lines: list[dict[str, Any]]) -> list[dict[str, Any]]:
        """The observations of one node's attribute manager (attribute names still as
        strings, numbered at the end)."""
        out: list[dict[str, Any]] = []
        pending: dict[str, Any] | None = None  # a client's broadcast waiting for its request line
        waits: dict[str, str] = {}  # client -> the sync point it waits for
        clients: dict[str, int] = {}  # client of this process -> the trace's request
        query: dict[str, Any] | None = None
        pid, began = None, 0  # `began`: when the pending request was logged, in ns
        for ev in lines:
            if ev.get("pid") != pid:
                if pending is not None:
                    raise UnsupportedError(f"{me}: a broadcast without the line of its request")
                pid, pending, waits, clients, query = ev.get("pid"), None, {}, {}, None
            msg, t = ev["msg"], ev["t"] // 1_000_000
            if query is not None and not msg.startswith("Reply"):
                query = None
            obs = self.line(me, msg, t)
            if ev.get("func") == "attrd_remove_client_from_waitlist" and (m := WAITING.match(msg)):
                obs = {"t": t, "kind": "gave-up", "left": int(m[1])}
            if obs is None:
                pass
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
                    m = re.match(r"Attribute (\S+) does not exist", obs["reason"] or "")
                    if task == "update-delay" and m:
                        pending = {"t": t, "kind": "client", "attr": self.attr(m.group(1)),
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

    def line(self, me: str, msg: str, t: int) -> dict[str, Any] | None:
        """The observation of one line, or a piece of one."""
        if m := SET.match(msg):
            return {"t": t, "kind": "set", "attr": self.attr(m[1]), "host": self.node(m[2]),
                    "old": value(m[3]), "new": value(m[4])}
        if m := SAME.match(msg):
            return {"t": t, "kind": "same", "attr": self.attr(m[1]), "host": self.node(m[2]),
                    "value": value(m[3])}
        if m := KEPT.match(msg):
            return {"t": t, "kind": "kept", "attr": self.attr(m[1]), "host": self.node(m[2]),
                    "mine": value(m[3]), "theirs": value(m[4])}
        if m := PEER_REQUEST.match(msg):
            if m[1] in UNSUPPORTED_TASKS:
                raise UnsupportedError(f"{me}: a request {m[1]} from a peer")
            if m[1] not in TASKS:
                return None
            return {"t": t, "kind": "processed", "task": TASKS[m[1]], "peer": self.node(m[2])}
        if m := CLIENT_REQUEST.match(msg):
            return {"kind": "client-request", "task": m[1], "client": m[2], "reason": m[4]}
        if m := PEER.match(msg):
            if m[1] == me:
                return None
            return {"t": t, "kind": "peer", "node": self.node(m[1]), "joined": m[2] == "now"}
        if m := PROTOCOL_TO.match(msg):
            return {"t": t, "kind": "protocol-to", "peer": self.node(m[1])}
        if m := PROTOCOL_ALL.match(msg):
            self.protocol = m[1]
            return {"t": t, "kind": "protocol-to", "peer": None}
        if m := BROADCAST.match(msg):
            if m[3] in ("unset", "(unset)"):
                raise UnsupportedError(f"{me}: a client's value {m[3]}")
            return {"kind": "client-line", "attr": self.attr(m[1]), "host": self.node(m[2]),
                    "value": value(m[3]), "writer": m[4] is not None}
        if m := WAITLIST.match(msg):
            return {"kind": "waitlist", "client": m[1], "wait": m[2]}
        if m := ALERT.match(msg):
            return {"t": t, "kind": "alert", "client": m[1], "wait": m[2]}
        if m := TIMED_OUT.match(msg):
            return {"t": t, "kind": "timed-out", "client": m[1]}
        if WON.match(msg):
            return {"t": t, "kind": "won"}
        if m := NEW_WRITER.match(msg):
            return {"t": t, "kind": "new-writer", "peer": self.node(m[1])}
        if m := OTHER_WRITER.match(msg):
            return {"t": t, "kind": "other-writer", "peer": self.node(m[1])}
        if m := LOST_WRITER.match(msg):
            return {"t": t, "kind": "lost-writer", "peer": self.node(m[1])}
        if ELECTION.match(msg):
            return {"t": t, "kind": "election-started"}
        if (o := self.election_line(msg, t)) is not None:
            return o
        if m := SYNC_TO.match(msg):
            peer = None if m[1] == "all peers" else self.node(m[1])
            return {"t": t, "kind": "sync-to", "peer": peer}
        if m := DELAY.match(msg):
            if m[2] is not None and int(m[2]) % 1000:
                raise UnsupportedError(f"{me}: a write delay of {m[2]} ms")
            return {"t": t, "kind": "delay", "attr": self.attr(m[1]),
                    "delay": int(m[2] or 0) // 1000}
        if QUERY.match(msg):
            return {"t": t, "kind": "query", "values": []}
        if m := REPLY_ATTR.match(msg):
            fields = dict(XML_ATTR.findall(m[1]))
            name = fields.get("attr_name")
            return {"kind": "reply-attr", "attr": None if name is None else html.unescape(name)}
        if m := REPLY_NODE.match(msg):
            fields = dict(XML_ATTR.findall(m[1]))
            v = fields.get("attr_value")
            return {"kind": "reply-node", "host": self.node(html.unescape(fields["attr_host"])),
                    "value": None if v is None else html.unescape(v)}
        if REGEX.match(msg):  # what expand_regexes logs; a value's own line matched SET above
            raise UnsupportedError(f"{me}: an update by regular expression")
        return None

    def election_line(self, msg: str, t: int) -> dict[str, Any] | None:
        """The observation of a line of the election (lib/cluster/election.c)."""
        def counted(peer: str, n: str, op: str, result: str) -> dict[str, Any]:
            return {"t": t, "kind": "counted", "peer": self.node(peer), "round": int(n),
                    "no_vote": op == "no-vote", "result": result}

        if m := VOTE_STARTED.match(msg):
            return {"t": t, "kind": "vote-started", "round": int(m[1])}
        if m := VOTE_DONE.match(msg):
            return counted(m[3], m[1], m[2], "recorded" if m[4] == "Recorded" else "foreign")
        if m := VOTE_IGNORED.match(msg):
            return counted(m[3], m[1], m[2], "ignored")
        if m := VOTE_COMPARED.match(msg):
            return counted(m[4], m[1], m[3], m[2])
        if m := VOTES_MISSING.match(msg):
            return {"t": t, "kind": "waiting", "missing": int(m[1]), "members": int(m[2])}
        if ELECTION_TIMED_OUT.match(msg):
            return {"t": t, "kind": "election-timed-out"}
        if m := PRESUMED.match(msg):
            return {"t": t, "kind": "presumed", "peer": self.node(m[1])}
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
        for i, ev in enumerate(lines):
            if SHUTDOWN.match(ev["msg"]):
                # Without the line of its exit, the manager's last line is the one before the next
                # manager's, which the PID alone does not tell: after a reboot it may be the same.
                pid = ev["pid"]
                own = list(itertools.takewhile(
                    lambda x, pid=pid: x["pid"] == pid and not START.match(x["msg"]),  # type: ignore[misc]
                    lines[i:]))
                end = next((x for x in own if EXIT.match(x["msg"])), own[-1])
                t, last = ev["t"] // 1_000_000, end["t"] // 1_000_000
                out.append(spanned(t, run.end(me, t, last), kind="daemon-crash", node=self.node(me)))
        return out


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
        self.leaves = sorted((ev["t"] // 1_000_000, m[1]) for ev in events
                             if str(ev.get("src")).endswith("/pacemaker-attrd")
                             and (m := PEER.match(ev.get("msg", ""))) and m[2] != "now")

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


def reduce(events: list[dict[str, Any]]) -> dict[str, Any]:
    """The trace of a run's events (events.jsonl)."""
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
    r = Reducer(nodes)
    r.driver_commands(driver)
    seqs: list[list[dict[str, Any]]] = []
    faults: list[dict[str, Any]] = []
    for n in nodes:
        lines = [ev for ev in events
                 if ev.get("type") == "log" and ev.get("src") == f"{n}/pacemaker-attrd" and "msg" in ev]
        lines.sort(key=lambda ev: ev["seq"])
        seqs.append(r.node_sequence(n, lines))
        faults += r.stops(n, lines, run)
    faults += r.driver_sequence(driver, run) + merges(memberships(events))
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
