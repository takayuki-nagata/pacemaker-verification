# SPDX-License-Identifier: GPL-2.0-or-later
"""Tests of testbed/reduce_attrd.py on synthetic events and on a real run (the fixture of
tests/fixtures/trace/)."""

from __future__ import annotations

import contextlib
import copy
import io
import json
import shutil
import tempfile
import unittest
from pathlib import Path
from typing import Any

from testbed import reduce_attrd, reduce_group
from testbed.reduce_attrd import reduce
from testbed.reduce_common import UnsupportedError
from tests.scripts import logsite

ROOT = Path(__file__).resolve().parents[2]
FIXTURE = ROOT / "tests" / "fixtures" / "trace" / "attrd-rejoin-restart-5"
MS = 1_000_000


class Events:
    """Builds events.jsonl contents: log lines of pacemaker-attrd and driver events."""

    def __init__(self) -> None:
        self.events: list[dict[str, Any]] = []
        self.seq: dict[str, int] = {}

    def log(self, host: str, msg: str, t: int, pid: int = 10, sev: str = "debug",
            func: str | None = None) -> Events:
        seq = self.seq.get(host, 0)
        self.seq[host] = seq + 1
        self.events.append({"type": "log", "src": f"{host}/pacemaker-attrd", "host": host,
                            **logsite.stamp(msg, func), "msg": msg, "t": t * MS, "pid": pid,
                            "seq": seq, "sev": sev})
        return self

    def ring(self, t: int, ring: str, change: str, *hosts: str) -> Events:
        """corosync on each of `hosts` forms the membership `ring`, 1 ms after one another."""
        for i, h in enumerate(hosts):
            self.events.append({"type": "log", "src": f"{h}/corosync", "host": h, "t": (t + i) * MS,
                                "msg": f"A new membership ({ring}) was formed. Members{change}"})
        return self

    def driver(self, type: str, t: int, **fields: Any) -> Events:
        self.events.append({"src": "driver", "type": type, "t": t * MS, **fields})
        return self

    def send(self, host: str, n: int, target: str, payload: str, t: int, pid: int = 10) -> Events:
        """`host`'s attribute manager queues its message `n` for `target` (a node or all)."""
        return self.log(host, f"Queueing CPG message {n} to {target} (700 bytes, {len(payload)} "
                        f"bytes payload): {payload[:200]}", t, pid, sev="trace")

    def deliver(self, host: str, sender: str, n: int, t: int, pid: int = 10,
                sender_pid: int = 10, to: str = "<all>") -> Events:
        """`host`'s attribute manager receives message `n` of `sender`'s."""
        return self.log(host, f"Verified 700-byte CPG message {n} from attrd[{sender_pid}]@{sender} "
                        f"to attrd@{to}", t, pid, sev="trace")

    def nodes(self, *names: str) -> Events:
        for n in names:
            self.driver("power", 0, node=n, state="on", reason="start")
        return self


def obs(trace: dict[str, Any], j: int) -> list[dict[str, Any]]:
    return [{k: v for k, v in o.items() if k != "t"} for o in trace["sequences"][j]]


def at_the_time_of_day(ev: Events) -> tuple[str, str]:
    """The trace (as JSON) that `ev` should have, and has, when it happens at a time of day, with
    every event a little before the next millisecond."""
    base = 1_750_000_000_000  # ms
    want, events = reduce(ev.events), copy.deepcopy(ev.events)
    for seq in want["sequences"]:
        for o in seq:
            o["t"] += base
    for e in events:
        for k in ("t", "begun"):
            if k in e:
                e[k] += base * MS + 999_999
    return json.dumps(want), json.dumps(reduce(events))


class Lines(unittest.TestCase):
    def test_values_peers_and_election(self) -> None:
        ev = Events().nodes("node1", "node2")
        for i, msg in enumerate([
            "Setting r-a1[node2] in instance_attributes: (unset) -> v1 | from node2 with no "
            "write delay and node XML ID 2",
            "Setting r-a1[node2]: v1 -> (unset) | from node1 with 5s write delay and node XML ID 2",
            "r-a1[node1] from node2 is unchanged (unset)",
            "#attrd-protocol[node2] from node2 is unchanged (6), forcing write",
            "r-a1[node1]: local value '(unset)' takes priority over 'v1' from node2",
            "Processed election-attrd request from peer node2: complete",
            "Node node2[2] is now a peer",
            "Node node2[2] is no longer a peer",
            "Node node1[1] is now a peer",
            "Sending attrd protocol version 6 for node node1[1] to node node2[2]",
            "Broadcasting attrd protocol version 6 for node node1[1]",
            "Recorded local node as attribute writer (was unset)",
            "Recorded new attribute writer: node2 (was node1)",
            "Detected another attribute writer (node2), starting new election",
            "Lost attribute writer node2",
            "Checking election status upon loss of voter node2",
            "Starting an election to determine the writer",
            "Syncing values to all peers",
            "Syncing values to node2",
            "Syncing r-a1[node1]='v1' to node2",
            "Update attribute r-a1 delay to 5000ms (5s)",
            "Update attribute r-a1 to remove delay",
            "Something else entirely",
            "r-a1[node1]: local value 'v2' takes priority over 'v1' from node2",
        ]):
            unlisted = msg.startswith(("Syncing r-a1", "Something"))
            ev.log("node1", msg, 100 + i, func="other" if unlisted else None)
        trace = reduce(ev.events)
        self.assertEqual((trace["nodes"], trace["attrs"], trace["protocol"]), (2, 1, "6"))
        self.assertEqual(trace["attributes"], ["#attrd-protocol", "r-a1"])
        self.assertEqual(trace["node_names"], ["node1", "node2"])
        self.assertEqual(obs(trace, 0), [
            {"kind": "set", "attr": 1, "host": 1, "old": None, "new": "v1", "peer": 1},
            {"kind": "set", "attr": 1, "host": 1, "old": "v1", "new": None, "peer": 0},
            {"kind": "same", "attr": 1, "host": 0, "value": None, "peer": 1},
            {"kind": "same", "attr": 0, "host": 1, "value": "6", "peer": 1},
            {"kind": "kept", "attr": 1, "host": 0, "mine": None, "theirs": "v1", "peer": 1},
            {"kind": "peer", "node": 1, "joined": True},
            {"kind": "peer", "node": 1, "joined": False},
            {"kind": "protocol-to", "peer": 1},
            {"kind": "protocol-to", "peer": None},
            {"kind": "won"},
            {"kind": "new-writer", "peer": 1},
            {"kind": "other-writer", "peer": 1},
            {"kind": "lost-writer", "peer": 1}, {"kind": "lost-voter", "peer": 1},
            {"kind": "election-started"},
            {"kind": "sync-to", "peer": None},
            {"kind": "sync-to", "peer": 1},
            {"kind": "delay", "attr": 1, "delay": 5},
            {"kind": "delay", "attr": 1, "delay": 0},
            {"kind": "kept", "attr": 1, "host": 0, "mine": "v2", "theirs": "v1", "peer": 1},
        ])
        self.assertEqual([o["t"] for o in trace["sequences"][0]],
                         [100, 101, 102, 103, 104, *range(106, 108), *range(109, 119), 120, 121, 123])
        self.assertIn('"delay": 5}', json.dumps(trace))  # an integer
        want, got = at_the_time_of_day(ev)
        self.assertEqual(got, want)
        self.assertEqual(obs(trace, 1), [])
        self.assertEqual(obs(trace, 2), [])

    def test_the_state_of_the_election_in_a_message(self) -> None:
        ev = Events().nodes("node1", "node2")
        head = '<confirm t="attrd" task="confirm" call="1"'
        payloads = [f'{head} attr_writer="{n}"/>' for n in range(5)]
        # cut before it or within it, or on another element than the first
        payloads += [head, f'{head} attr_writer="3', f'{head}><op attr_writer="3"/>']
        for i, payload in enumerate(payloads):
            ev.send("node1", i + 1, "node2", payload, i)
        self.assertEqual([o["election"] for o in obs(reduce(ev.events), 0)],
                         ["none", "in-progress", "lost", "won", "none", None, None, None])
        ev.send("node1", 9, "node2", f'{head} attr_writer="5"/>', 9)
        with self.assertRaisesRegex(UnsupportedError, "node1: a message with the state 5 of its election"):
            reduce(ev.events)

    def test_messages(self) -> None:
        """Messages queued, received and processed: the kind of a message received is that of
        the sender's line of it."""
        ev = Events().nodes("node1", "node2")
        tasks = ["update", "update-both", "update-delay", "sync-response", "confirm"]
        for i, task in enumerate(tasks):
            ev.send("node2", i + 1, "all" if i % 2 else "node1",
                    f'<x t="attrd" task="{task}" attr_name="a"/>', 10 * i)
            ev.deliver("node1", "node2", i + 1, 10 * i + 1, to="node1" if i % 2 == 0 else "<all>")
            ev.log("node1", f"Processed {task} request from peer node2: complete", 10 * i + 2)
        ev.send("node1", 1, "all", '<create_request_adv crm_task="vote" t="crmd"/>', 60)
        ev.deliver("node1", "node1", 1, 61)
        ev.send("node1", 2, "node2", '<create_request_adv t="crmd" crm_task="no-vote" x="y"', 70)
        trace = reduce(ev.events)
        want: list[dict[str, Any]] = []
        for task in tasks:
            want += [{"kind": "delivered", "peer": 1, "msg": task},
                     {"kind": "processed", "task": task, "peer": 1}]
        want += [{"kind": "sent", "to": None, "msg": "vote", "election": None},
                 {"kind": "delivered", "peer": 0, "msg": "vote"},
                 {"kind": "sent", "to": 1, "msg": "no-vote", "election": None}]
        self.assertEqual(obs(trace, 0), want)
        self.assertEqual([o["t"] for o in trace["sequences"][0]], [1, 2, 11, 12, 21, 22, 31, 32, 41, 42, 60, 61, 70])
        self.assertEqual([o["to"] for o in obs(trace, 1)], [0, None, 0, None, 0])
        self.assertEqual({o["kind"] for o in obs(trace, 1)}, {"sent"})
        # every message received maps to the observation of the line that queued it
        links: dict[tuple[int, int], tuple[int, int]] = {}
        self.assertEqual(reduce(ev.events, links), trace)
        self.assertEqual(links, {**{(0, 2 * i): (1, i) for i in range(5)}, (0, 11): (0, 10)})

    def test_messages_unexplained(self) -> None:
        def run(*steps: Any) -> None:
            ev = Events().nodes("node1", "node2")
            for s in steps:
                s(ev)
            reduce(ev.events)

        def update(n: int = 1, t: int = 0, pid: int = 10) -> Any:
            return lambda ev: ev.send("node2", n, "all", '<x task="update"/>', t, pid)

        run(update(), lambda ev: ev.deliver("node1", "node2", 1, 1))
        for steps, reason in [
            # received before it was queued, or never queued (another process, another number)
            ((lambda ev: ev.deliver("node1", "node2", 1, 1), update(t=5)), "no line of its sender"),
            ((update(), lambda ev: ev.deliver("node1", "node2", 1, 1, sender_pid=11)),
             "no line of its sender"),
            ((update(), lambda ev: ev.deliver("node1", "node2", 2, 1)), "no line of its sender"),
            # queued for another node
            ((lambda ev: ev.send("node2", 1, "node2", '<x task="update"/>', 0),
              lambda ev: ev.deliver("node1", "node2", 1, 1, to="node2")), "no line of its sender"),
            # queued by a process that had ended when the receiver last saw the sender's manager
            # join: the message received is one of a later process, whose line is missing
            ((update(), lambda ev: ev.log("node2", "Starting Pacemaker node attribute manager", 2),
              lambda ev: ev.log("node1", "Node node2[2] is now a peer", 3),
              lambda ev: ev.deliver("node1", "node2", 1, 5)), "no line of its sender"),
            # a request from a peer without the message's line, or from another peer
            ((lambda ev: ev.log("node1", "Processed update request from peer node2: complete", 1),),
             "no line shows received"),
            ((update(), lambda ev: ev.deliver("node1", "node2", 1, 1),
              lambda ev: ev.log("node1", "Processed update request from peer node1: complete", 2)),
             "no line shows received"),
            ((update(), lambda ev: ev.deliver("node1", "node2", 1, 1),
              lambda ev: ev.log("node1", "Processed update request from peer node2: complete", 2),
              lambda ev: ev.log("node1", "Processed update request from peer node2: complete", 3)),
             "no line shows received"),
            # received by a process that ended; a new one, of the same ID, processes a request
            ((update(), lambda ev: ev.deliver("node1", "node2", 1, 1),
              lambda ev: ev.log("node1", "Starting Pacemaker node attribute manager", 2),
              lambda ev: ev.log("node1", "Processed update request from peer node2: complete", 3)),
             "no line shows received"),
            # payloads that show no task, or one the model does not have
            ((lambda ev: ev.send("node2", 1, "all", '<x t="attrd"/>', 0),), "shows no task"),
            ((lambda ev: ev.send("node2", 1, "all", '<x a="b"> task="update"', 0),), "shows no task"),
            ((lambda ev: ev.send("node2", 1, "all", '<x a="b"><y task="update"/>', 0),), "shows no task"),
            ((lambda ev: ev.send("node2", 1, "all", '<x attr_task="update"/>', 0),), "shows no task"),
            ((lambda ev: ev.send("node2", 1, "all", '<x task="peer-remove"/>', 0),),
             "node2: a request peer-remove to peers"),
            ((lambda ev: ev.send("node2", 1, "all", '<x task="flush"/>', 0),), "request flush"),
            ((lambda ev: ev.send("node2", 1, "all", '<x task="sync"/>', 0),), "task sync"),
            ((lambda ev: ev.send("node2", 1, "2", '<x task="update"/>', 0),), "unknown node 2"),
        ]:
            with self.subTest(reason=reason), self.assertRaisesRegex(UnsupportedError, reason):
                run(*steps)

    def test_messages_of_processes(self) -> None:
        """A node's manager may have the same process ID after a reboot: a message received is
        one of the process that had begun when the receiver last logged that it joined."""
        def run(join: int | None) -> list[dict[str, Any]]:
            ev = Events().nodes("node1", "node2")
            ev.log("node2", "Starting Pacemaker node attribute manager", 0)
            ev.send("node2", 1, "all", '<x task="update"/>', 1)
            ev.log("node2", "Starting Pacemaker node attribute manager", 8)
            ev.send("node2", 1, "all", '<x task="confirm"/>', 10)
            if join is not None and join <= 11:
                ev.log("node1", "Node node2[2] is now a peer", join)
            ev.deliver("node1", "node2", 1, 11)
            if join is not None and join > 11:
                ev.log("node1", "Node node2[2] is now a peer", join)
            return obs(reduce(ev.events), 0)

        for join, msg in [(9, "confirm"), (11, "confirm"), (8, "confirm"), (5, "update"),
                          (1, "update")]:
            with self.subTest(join=join):
                self.assertEqual(run(join)[-1], {"kind": "delivered", "peer": 1, "msg": msg})
        # a manager that joined before the first line of one, as when the log lacks its start
        ev = Events().nodes("node1", "node2")
        ev.send("node2", 1, "all", '<x task="update"/>', 1)
        ev.log("node1", "Node node2[2] is now a peer", 2)
        ev.log("node2", "Starting Pacemaker node attribute manager", 8)
        ev.send("node2", 1, "all", '<x task="confirm"/>', 9)
        ev.deliver("node1", "node2", 1, 10)
        self.assertEqual(obs(reduce(ev.events), 0)[-1]["msg"], "update")
        # a join logged after the receipt does not count; without one, either process may be it
        for late in (None, 12):
            with self.subTest(join=late), self.assertRaisesRegex(UnsupportedError,
                                                                  "processes of the same ID"):
                run(late)
        # The receiver's lines count in their order in its log, not by their times: a paused
        # receiver may log, in the same ms, a message of the earlier process, its leave, the
        # later process's join and a message of that one.
        ev = Events().nodes("node1", "node2")
        ev.log("node2", "Changed active directory to /var/lib/pacemaker/cores", 0)
        ev.log("node2", "Starting Pacemaker node attribute manager", 0)
        ev.log("node1", "Node node2[2] is now a peer", 0)
        ev.send("node2", 1, "all", '<x task="update"/>', 0)
        ev.log("node2", "Changed active directory to /var/lib/pacemaker/cores", 8)
        ev.log("node2", "Starting Pacemaker node attribute manager", 9)
        ev.send("node2", 1, "all", '<x task="confirm"/>', 9)
        ev.deliver("node1", "node2", 1, 20)
        ev.log("node1", "Node node2[2] is no longer a peer", 20)
        ev.log("node1", "Node node2[2] is now a peer", 20)
        ev.deliver("node1", "node2", 1, 20)
        links: dict[tuple[int, int], tuple[int, int]] = {}
        trace = reduce(ev.events, links)
        self.assertEqual([o["msg"] for o in obs(trace, 0) if o["kind"] == "delivered"],
                         ["update", "confirm"])
        # each receipt links to the send of its own process, though the numbers are the same
        self.assertEqual(links, {(0, 1): (1, 0), (0, 4): (1, 1)})
        # A message the earlier process queued while apart from the receiver (it had logged
        # the leave), then a later process of the same ID that joins and queues one.
        ev = Events().nodes("node1", "node2")
        ev.log("node2", "Starting Pacemaker node attribute manager", 0)
        ev.log("node1", "Node node2[2] is now a peer", 1)
        ev.log("node1", "Node node2[2] is no longer a peer", 2)
        ev.send("node2", 1, "all", '<x task="update"/>', 3)
        ev.log("node2", "Starting Pacemaker node attribute manager", 8)
        ev.log("node1", "Node node2[2] is now a peer", 9)
        ev.send("node2", 1, "all", '<x task="confirm"/>', 10)
        ev.deliver("node1", "node2", 1, 10)
        self.assertEqual(obs(reduce(ev.events), 0)[-1], {"kind": "delivered", "peer": 1, "msg": "confirm"})
        # A manager receives its own messages only in the process that queued them.
        ev = Events().nodes("node1")
        ev.send("node1", 1, "all", '<x task="update"/>', 0)
        ev.log("node1", "Starting Pacemaker node attribute manager", 8)
        ev.send("node1", 1, "all", '<x task="confirm"/>', 10)
        ev.deliver("node1", "node1", 1, 11)
        links = {}
        self.assertEqual(obs(reduce(ev.events, links), 0)[-1],
                         {"kind": "delivered", "peer": 0, "msg": "confirm"})
        self.assertEqual(links, {(0, 2): (0, 1)})  # the later process's message, not the first
        ev = Events().nodes("node1")
        ev.send("node1", 1, "all", '<x task="update"/>', 0)
        ev.log("node1", "Starting Pacemaker node attribute manager", 8)
        ev.deliver("node1", "node1", 1, 11)
        with self.assertRaisesRegex(UnsupportedError, "no line of its sender"):
            reduce(ev.events)

    def test_a_process_begins_once(self) -> None:
        """The two first lines of a manager are one beginning, wherever the time of a peer's line
        that it joined falls; a process that starts again with the same ID is another."""
        for join in (8, 9, 10):
            with self.subTest(join=join):
                ev = Events().nodes("node1", "node2")
                ev.log("node2", "Changed active directory to /var/lib/pacemaker/cores", 8)
                ev.log("node2", "Starting Pacemaker node attribute manager", 9)
                ev.log("node1", "Node node2[2] is now a peer", join)
                ev.send("node2", 1, "all", '<x task="update"/>', 10)
                ev.deliver("node1", "node2", 1, 11)
                self.assertEqual(obs(reduce(ev.events), 0)[-1],
                                 {"kind": "delivered", "peer": 1, "msg": "update"})

        def begins(*lines: tuple[str, int]) -> set[int]:
            ev = Events()
            text = {"dir": "Changed active directory to /x", "peer": "Node node2[2] is now a peer",
                    "start": "Starting Pacemaker node attribute manager"}
            for i, (kind, pid) in enumerate(lines):
                ev.log("node1", text[kind], i, pid)
            return reduce_group.beginnings(ev.events)

        d, s, p = ("dir", 10), ("start", 10), ("peer", 10)
        self.assertEqual(begins(d, s, p, d, s), {0, 3})
        self.assertEqual(begins(d, p, s, s), {0, 3})  # the second without its first line
        self.assertEqual(begins(d, d, s), {0, 1})  # the first ended before its line `start`
        self.assertEqual(begins(s, p, s), {0, 2})
        self.assertEqual(begins(d, ("start", 11)), {0, 1})
        self.assertEqual(begins(p), set())

    def test_protocol_version(self) -> None:
        """The version comes from any line that sends it, and is one for the run."""
        to = "Sending attrd protocol version 5 for node node1[1] to node node2[2]"
        for lines, protocol in ([], ""), ([to], "5"):
            ev = Events().nodes("node1", "node2")
            for msg in lines:
                ev.log("node1", msg, 1)
            self.assertEqual(reduce(ev.events)["protocol"], protocol)
        ev = Events().nodes("node1", "node2")
        ev.log("node1", to, 1)
        ev.log("node2", "Broadcasting attrd protocol version 6 for node node2[2]", 2)
        with self.assertRaisesRegex(UnsupportedError, "node2: attrd protocol version 6, and 5"):
            reduce(ev.events)

    def test_election_messages(self) -> None:
        """The lines of lib/cluster/election.c and what comes of them (attrd_elections.c)."""
        ev = Events().nodes("node1", "node2")
        for i, msg in enumerate([
            "Started election-attrd round 3",
            "Processed election-attrd round 3 vote (current round 3) from node1 (Recorded)",
            "election-attrd still waiting on 1 of 2 votes",
            "Processed election-attrd round 3 no-vote (current round 3) from node2 (Recorded)",
            "Processed election-attrd round 2 no-vote (current round 3) from node2 (Superseded)",
            "Processed election-attrd round 7 vote (current round 3) from node2 "
            "(Peer is not part of our cluster)",
            "Not counting election-attrd round 3 no-vote from node2 because no election in progress",
            "election-attrd round 8 (owner node ID 2) pass: vote from node2 (Uptime)",
            "Ignoring election-attrd round 9 (owner node ID 2) pass vs node2 because we lost "
            "less than 2s ago at 12:00:00",
            "election-attrd round 9 (owner node ID 2) lost: vote from node2 (Host name)",
            "Election lost, presuming node2 is writer for now",
            "election-attrd timed out, declaring local node as winner",
            "election-attrd won by local node",
            "Unsetting writer (was node2) and starting new election",
            "Started election-other round 1",
            "Not counting election-attrd round 4 vote from node2 because no election in progress",
        ]):
            unlisted = msg.startswith(("Ignoring", "election-attrd won", "Unsetting"))
            ev.log("node1", msg, i, func="other" if unlisted else None)

        def counted(peer: int, n: int, no_vote: bool, result: str) -> dict[str, Any]:
            return {"kind": "counted", "peer": peer, "round": n, "no_vote": no_vote,
                    "result": result}
        self.assertEqual([o["t"] for o in reduce(ev.events)["sequences"][0]],
                         [0, 1, 2, 3, 5, 6, 7, 9, 10, 11, 15])
        self.assertEqual(obs(reduce(ev.events), 0), [
            {"kind": "vote-started", "round": 3},
            counted(0, 3, False, "recorded"),
            {"kind": "waiting", "missing": 1, "members": 2},
            counted(1, 3, True, "recorded"),
            counted(1, 7, False, "foreign"),
            counted(1, 3, True, "ignored"),
            counted(1, 8, False, "pass"),
            counted(1, 9, False, "lost"),
            {"kind": "presumed", "peer": 1},
            {"kind": "election-timed-out"},
            counted(1, 4, False, "ignored"),
        ])

    def test_clients(self) -> None:
        ev = Events().nodes("node1", "node2")
        for i, (name, d) in enumerate([("r-a1", "3"), ("r-a2", "0")]):
            ev.driver("op-start", 4, op_id=i, node="node1",
                      argv=["attrd_updater", "-n", name, "-Y", "-d", d])
        ev.log("node1", "Added client c1 to waitlist for local sync point", 1, sev="trace")
        ev.log("node1", "Broadcasting r-a1[node2]=v1 (writer)", 2)
        ev.log("node1", "Processed update request from client c1: complete", 3)
        ev.log("node1", "Broadcasting r-a1[node1]=(null)", 4)
        ev.log("node1", "Processed update-delay request from client c2: complete", 5)
        ev.log("node1", "Processed update-delay request from client c3: Error (Attribute r-a2 "
               "does not exist)", 6, sev="warning")
        ev.log("node1", "Alerting client c1 for reached local sync point", 7, sev="notice")
        ev.log("node1", "Timed out waiting for confirmations for client c2", 8, sev="trace")
        ev.log("node1", "Processed query request from client c4: complete", 9)
        trace = reduce(ev.events)
        self.assertEqual(trace["attributes"], ["#attrd-protocol", "r-a1", "r-a2"])
        self.assertEqual(obs(trace, 0), [
            {"kind": "client", "attr": 1, "host": 1, "value": "v1", "writer": True, "request": 1,
             "wait": "local", "task": "update", "delay": None},
            {"kind": "client", "attr": 1, "host": 0, "value": None, "writer": False, "request": 2,
             "wait": "no", "task": "update-delay", "delay": 3},
            {"kind": "client", "attr": 2, "host": 0, "value": None, "writer": None, "request": 3,
             "wait": "no", "task": "update-delay", "delay": 0},
            {"kind": "alert", "wait": "local", "request": 1},
            {"kind": "timed-out", "request": 2},
        ])

    def test_gave_up(self) -> None:
        """A client that leaves the waitlist by closing its connection; the same message of other
        functions tells nothing."""
        ev = Events().nodes("node1")
        ev.log("node1", "1 clients now on waitlist", 1, func="attrd_add_client_to_waitlist")
        ev.log("node1", "0 clients now on waitlist", 2, func="attrd_remove_client_from_waitlist")
        ev.log("node1", "0 clients now on waitlist", 3, func="attrd_ack_waitlist_clients")
        self.assertEqual(reduce(ev.events)["sequences"][0], [{"t": 2, "kind": "gave-up", "left": 0}])

    def test_delays(self) -> None:
        """The write delay of a request is that of the driver's command that explains it."""
        def delay(*commands: tuple[str, str, int, int | None], task: str = "update-both") -> Any:
            ev = Events().nodes("node1", "node2")
            for i, (node, args, start, end) in enumerate(commands):
                ev.driver("op-start", start, op_id=i, node=node,
                          argv=["attrd_updater", *args.split()])
                if end is not None:
                    ev.driver("op-end", end, op_id=i, node=node, rc=0)
            ev.log("node1", "Broadcasting r-a1[node2]=v1", 5)
            # the line of the request may come after the command's end
            ev.log("node1", f"Processed {task} request from client c1: complete", 9)
            o = obs(reduce(ev.events), 0)[0]
            self.assertEqual(o["task"], task)
            return o["delay"]

        both = "-n r-a1 -B v1 -d 3"
        self.assertEqual(delay(("node1", both, 4, 6)), 3)
        self.assertEqual(delay(("node1", both, 4, None)), 3)
        self.assertEqual(delay(("node1", "--name=r-a1 --update-both=v1 --delay=2s", 5, 5)), 2)
        self.assertEqual(delay(("node1", "-nr-a1 -Bv1 -d3", 4, 6)), 3)
        # a value that begins with "-", in every form (the log shows it as given)
        for args in ("-B-1", "-B -1", "--update-both=-1"):
            self.assertEqual(reduce_attrd.delay_args(["attrd_updater", "-n", "a", *args.split(),
                                                      "-d", "3"]), ("a", "-1", 3))
        # commands that set the same delay need not be told apart
        self.assertEqual(delay(("node1", both, 4, 6), ("node1", both, 5, 7)), 3)
        # another node, time, attribute, value or operation does not explain it
        others = [("node2", both, 4, 6), ("node1", both, 1, 4), ("node1", both, 6, 7),
                  ("node1", "-n r-a2 -B v1 -d 1", 4, 6), ("node1", "-n r-a1 -B v2 -d 1", 4, 6),
                  ("node1", "-n r-a1 -Y -d 1", 4, 6)]
        self.assertEqual(delay(*others, ("node1", both, 4, 6)), 3)
        self.assertIsNone(delay(("node1", both, 4, 6), task="update"))
        # one that sets no value, whatever the value it is broadcast with
        self.assertEqual(delay(("node1", "-n r-a1 -Y -d 1", 4, 6), task="update-delay"), 1)
        for commands, reason in [
            (others, "give 0 delays"),
            ([("node1", both, 4, 6), ("node1", "-n r-a1 -B v1 -d 4", 4, 6)], "give 2 delays"),
            ([("node1", "-n r-a1 -B v1", 4, 6)], "cannot read"),
            ([("node1", "-n r-a1 -B v1 -d 500ms", 4, 6)], "cannot read"),
            ([("node1", "-n r-a1 -U v1 -d 3", 4, 6)], "cannot read"),
            ([("node1", "-n r-a1 -U v1 -d3", 4, 6)], "cannot read"),
            ([("node1", "-B v1 -d 3", 4, 6)], "cannot read"),
        ]:
            with self.subTest(commands=commands):
                with self.assertRaises(UnsupportedError) as cm:
                    delay(*commands)
                self.assertIn(reason, str(cm.exception))
        # other commands set no delay
        self.assertIsNone(reduce_attrd.delay_args([]))
        self.assertIsNone(reduce_attrd.delay_args(["crm_attribute", "-d", "3"]))
        self.assertIsNone(reduce_attrd.delay_args(["attrd_updater", "-n", "a", "-U", "v"]))

    def test_arguments(self) -> None:
        """The forms of the commands' options."""
        def query(args: str) -> Any:
            return reduce_attrd.query_args(["attrd_updater", *args.split()])

        def delay(args: str) -> Any:
            return reduce_attrd.delay_args(["attrd_updater", *args.split()])

        self.assertEqual(query("--query --all -n a"), ("a", None))
        self.assertEqual(query("-Q --name=a=b=c --node=n=1=2"), ("a=b=c", "n=1=2"))
        self.assertEqual(query("-Q -na=b -Nn1"), ("a=b", "n1"))
        self.assertEqual(query("-Q --name a --node n1 --output-as=xml"), ("a", "n1"))
        self.assertEqual(delay("--name=a=b=c --update-both=v=1=2 -d 3"), ("a=b=c", "v=1=2", 3))
        self.assertEqual(delay("-n a --update-delay -d 3"), ("a", None, 3))
        for read, args in ((query, "-Q -A -n"), (delay, "-n a -B v -d"), (delay, "-n a -d 3 -B"),
                           (delay, "-n a -Y -B v -d 3")):
            with self.subTest(args=args), \
                    self.assertRaisesRegex(UnsupportedError, f"cannot read: attrd_updater {args}"):
                read(args)

    def test_running(self) -> None:
        """A command ran at the milliseconds it began and ended in, and between."""
        start, end = 5 * MS + 900_000, 7 * MS + 100_000
        for t, want in ((5 * MS - 1, False), (5 * MS, True), (7 * MS + 999_999, True), (8 * MS, False)):
            with self.subTest(t=t):
                self.assertEqual(reduce_attrd.running(start, end, t), want)
        self.assertTrue(reduce_attrd.running(start, None, 10**18))

    def test_queries(self) -> None:
        ev = Events().nodes("node1", "node2")
        # a command of the workload (op-start to op-end) and a wait step (step-start to
        # step-end) tell which attribute and host a query is for
        ev.events.append({"src": "driver", "type": "op-start", "t": 1 * MS + 999_999, "op_id": 7,
                          "node": "node1", "op": "attrd-query",
                          "argv": ["attrd_updater", "-n", "r-a1", "-Q", "-A", "--output-as=xml"]})
        ev.driver("op-start", 0, op_id=99, node="node2", op="attrd-query",
                  argv=["attrd_updater", "-n", "r-a1", "-Q", "-A", "--output-as=xml"])
        ev.log("node1", "Query arrived from c1", 1)
        ev.log("node1", 'Reply   <build_query_reply t="attrd" subt="query" attr_version="2.1" '
               'attr_name="r-a1">', 1, sev="trace")
        ev.log("node1", 'Reply     <node attr_host="node1" attr_value="v&amp;1"/>', 1, sev="trace")
        ev.log("node1", 'Reply     <node attr_host="node2"/>', 1, sev="trace")
        ev.log("node1", "Reply   </build_query_reply>", 1, sev="trace")
        ev.driver("op-end", 2, op_id=7, node="node1", rc=0)
        ev.driver("step-start", 3, step=4, wait="attribute", node="node1", name="r-a1",
                  host="node2", value="v2")
        ev.log("node1", "Query arrived from c2", 3)
        ev.log("node1", 'Reply   <build_query_reply t="attrd" subt="query" attr_version="2.1" '
               'attr_name="r-a1">', 3, sev="trace")
        ev.log("node1", 'Reply     <node attr_host="node2" attr_value="v2"/>', 3, sev="trace")
        # an attribute the node does not know: the reply names none and is empty
        ev.log("node1", "Query arrived from c3", 4)
        ev.log("node1", 'Reply   <build_query_reply t="attrd" subt="query" attr_version="2.1"/>',
               4, sev="trace")
        # a reply of another kind is not read
        ev.log("node1", 'Reply   <other subt="x"/>', 4, sev="trace")
        ev.driver("step-end", 5, step=4)
        trace = reduce(ev.events)
        self.assertEqual(obs(trace, 0), [
            {"kind": "query", "values": [[0, "v&1"], [1, None]], "attr": 1, "host": None},
            {"kind": "query", "values": [[1, "v2"]], "attr": 1, "host": 1},
            {"kind": "query", "values": [], "attr": 1, "host": 1},
        ])

    def test_queries_unexplained(self) -> None:
        def run(*driver: dict[str, Any], reply: str = "r-a1") -> None:
            ev = Events().nodes("node1", "node2")
            for d in driver:
                ev.driver(**d)
            ev.log("node1", "Query arrived from c1", 5)
            ev.log("node1", 'Reply   <build_query_reply t="attrd" subt="query" attr_version="2.1"'
                   f' attr_name="{reply}">', 5, sev="trace")
            reduce(ev.events)

        q = ["attrd_updater", "-n", "r-a1", "-Q", "-A"]
        cases = [
            ((), "0 commands"),  # nothing the driver ran
            (({"typ": "op-start", "t": 1, "op_id": 1, "node": "node2", "argv": q},), "0 commands"),
            (({"typ": "op-start", "t": 1, "op_id": 1, "node": "node1", "argv": q},
              {"typ": "op-end", "t": 2, "op_id": 1, "node": "node1"}), "0 commands"),
            (({"typ": "op-start", "t": 1, "op_id": 1, "node": "node1", "argv": q},
              {"typ": "op-start", "t": 2, "op_id": 2, "node": "node1",
               "argv": ["attrd_updater", "--name=r-a2", "--query", "--node=node2"]}), "2 commands"),
            (({"typ": "op-start", "t": 1, "op_id": 1, "node": "node1",
               "argv": ["attrd_updater", "-n", "r-a1", "-Q"]},), "cannot read"),
        ]
        for driver, reason in cases:
            with self.subTest(reason=reason, n=len(driver)):
                with self.assertRaises(UnsupportedError) as cm:
                    run(*({"type": d["typ"], **{k: v for k, v in d.items() if k != "typ"}}
                          for d in driver))
                self.assertIn(reason, str(cm.exception))
        with self.assertRaises(UnsupportedError) as cm:
            run({"type": "op-start", "t": 1, "op_id": 1, "node": "node1", "argv": q}, reply="r-a2")
        self.assertIn("a reply about r-a2 to a query of r-a1", str(cm.exception))
        # other commands are not queries
        self.assertIsNone(reduce_attrd.query_args(["crm_attribute", "-Q"]))
        self.assertIsNone(reduce_attrd.query_args([]))
        self.assertEqual(reduce_attrd.query_args(["/usr/sbin/attrd_updater", "-Q", "--name", "a",
                                                  "-N", "node1"]), ("a", "node1"))

    def test_queries_told_by_a_step(self) -> None:
        """A wait step explains a query until it ends."""
        for end, explained in ((6, True), (4, False)):
            ev = Events().nodes("node1")
            ev.driver("step-start", 1, step=4, wait="attribute", node="node1", name="r-a1", host="node1")
            ev.driver("step-end", 2, step=3).driver("step-end", end, step=4).driver("other", 3, step=4)
            ev.log("node1", "Query arrived from c1", 5)
            ev.log("node1", 'Reply   <build_query_reply t="attrd"/>', 5, sev="trace")
            with self.subTest(end=end):
                if explained:
                    self.assertEqual([o["kind"] for o in obs(reduce(ev.events), 0)], ["query"])
                else:
                    with self.assertRaisesRegex(UnsupportedError, "0 commands"):
                        reduce(ev.events)

    def test_a_line_between_a_query_and_its_reply(self) -> None:
        for between in (("Something", "other"), ("Syncing values to all peers", None)):
            ev = Events().nodes("node1")
            ev.driver("op-start", 0, op_id=1, node="node1", argv=["attrd_updater", "-n", "a", "-Q", "-A"])
            ev.log("node1", "Query arrived from c1", 1).log("node1", between[0], 1, func=between[1])
            ev.log("node1", 'Reply   <build_query_reply t="attrd"/>', 1, sev="trace")
            with self.subTest(between=between), self.assertRaisesRegex(UnsupportedError, "without its reply"):
                reduce(ev.events)

    def test_query_without_reply(self) -> None:
        ev = Events().nodes("node1")
        ev.driver("op-start", 0, op_id=1, node="node1", argv=["attrd_updater", "-n", "a", "-Q", "-A"])
        ev.log("node1", "Query arrived from c1", 1)
        with self.assertRaises(UnsupportedError) as cm:
            reduce(ev.events)
        self.assertIn("a query without its reply", str(cm.exception))

    def test_processes(self) -> None:
        """What a client of an old process waits for is forgotten when a new one starts."""
        ev = Events().nodes("node1")
        ev.log("node1", "Added client c1 to waitlist for local sync point", 1, pid=10)
        ev.log("node1", "Broadcasting r-a1[node1]=v1", 2, pid=11)
        ev.log("node1", "Processed update request from client c1: complete", 3, pid=11)
        self.assertEqual(obs(reduce(ev.events), 0)[0]["wait"], "no")
        # a process that ends between a broadcast and the line of its request
        ev = Events().nodes("node1")
        ev.log("node1", "Broadcasting r-a1[node1]=v1", 1, pid=10)
        ev.log("node1", "Processed update request from client c1: complete", 2, pid=11)
        with self.assertRaises(UnsupportedError) as cm:
            reduce(ev.events)
        self.assertIn("without the line of its request", str(cm.exception))

    def test_unsupported(self) -> None:
        cases = [
            (["Processed peer-remove request from peer node1: complete"], "node1: a request peer-remove from a peer"),
            (["Processed update-delay request from client c1: Error (Other)"], "without a broadcast"),
            (["Broadcasting r-a1[node1]=unset"], "a client's value unset"),
            (["Processed clear-failure request from client c1: complete"], "clear-failure from a client"),
            (["Processed update request from client c1: complete"], "without a broadcast"),
            (["Broadcasting r-a1[node1]=v1"], "without the line of its request"),
            (["Alerting client c9 for reached local sync point"], "of no request"),
            (["Setting r-a1[node9]: (unset) -> v1 | from node1 with no write delay and node XML ID 9"],
             "unknown node node9"),
            (["Update attribute a delay to 1500ms (1.5s)"], "a write delay of 1500 ms"),
            (["Setting ^fail-count-.* to (null)"], "an update by regular expression"),
            (["Broadcasting r-a1[node1]=(unset)"], "a client's value (unset)"),
        ]
        for lines, reason in cases:
            with self.subTest(reason=reason):
                ev = Events().nodes("node1")
                for i, msg in enumerate(lines):
                    ev.log("node1", msg, i)
                with self.assertRaises(UnsupportedError) as cm:
                    reduce(ev.events)
                self.assertIn(reason, str(cm.exception))
        with self.assertRaises(UnsupportedError):
            reduce([])

    def test_a_line_that_does_not_fit_its_call(self) -> None:
        ev = Events().nodes("node1")
        ev.log("node1", "Setting r-a1[node1]", 1, func="update_attr_on_host")
        ev.events[-1]["loc"] = "attrd_corosync.c:282"
        with self.assertRaises(UnsupportedError) as cm:
            reduce(ev.events)
        self.assertIn("does not fit", str(cm.exception))

    def test_a_line_that_names_no_call(self) -> None:
        """A line of pacemaker-attrd without its call, or one that did not parse, may be one of
        the listed calls: the run is not reduced."""
        for change in ({"loc": None}, {"func": ""}, {"msg": None, "raw": "Setting a1[node1]"}):
            with self.subTest(change=change):
                ev = Events().nodes("node1")
                ev.log("node1", "Setting a1[node1]", 1, func="update_attr_on_host")
                line = ev.events[-1]
                for k, v in change.items():
                    if v is None:
                        del line[k]
                    else:
                        line[k] = v
                with self.assertRaises(UnsupportedError) as cm:
                    reduce(ev.events)
                self.assertEqual(str(cm.exception),
                                 "a line of pacemaker-attrd on node1 names no call: 'Setting a1[node1]'")
        # another daemon's line, and corosync's, are not looked at
        ev = Events().nodes("node1").ring(1, "1.2", ": 1", "node1")
        ev.events.append({"type": "log", "src": "node1/pacemaker-controld", "host": "node1", "t": MS,
                          "seq": 0, "raw": "x"})
        self.assertEqual(reduce(ev.events)["sequences"][0], [])

    def test_lines_of_other_calls(self) -> None:
        """Only the listed calls are read, whatever a line of another call says."""
        ev = Events().nodes("node1")
        ev.log("node1", "Setting ^fail-count-.* to (null)", 1, func="pcmk__set_env_option")
        ev.events[-1]["loc"] = "options.c:1178"
        self.assertEqual(reduce(ev.events)["sequences"][0], [])


    def test_nodes(self) -> None:
        """The nodes are those powered on and those that logged anything."""
        ev = Events().nodes("node1").log("node2", "Something", 1, func="other")
        ev.events.append({"type": "log", "src": "harness", "t": 2 * MS, "msg": "x"})
        ev.driver("step-start", 3, step=1, wait="settled", host="node9")
        self.assertEqual(reduce(ev.events)["node_names"], ["node1", "node2"])


class Driver(unittest.TestCase):
    def faults(self, ev: Events) -> list[dict[str, Any]]:
        """The driver's sequence, the last, which does not depend on when the run was."""
        want, got = at_the_time_of_day(ev)
        self.assertEqual(got, want)
        seq: list[dict[str, Any]] = reduce(ev.events)["sequences"][-1]
        return seq

    def test_faults(self) -> None:
        ev = Events().nodes("node1", "node2", "node3")
        ev.driver("fault", 1, id="crash-reboot", node="node1")
        ev.driver("heal", 2, id="crash-reboot", node="node1")
        ev.driver("fault", 3, id="daemon-crash", node="node2", daemon="pacemaker-attrd")
        ev.driver("fault", 4, id="daemon-crash", node="node2", daemon="pacemaker-based")
        ev.driver("fault", 10, id="hang", node="node3")
        ev.ring(18, "1.a", " left: 3", "node1", "node2")
        ev.driver("heal", 20, id="hang", node="node3")
        ev.ring(21, "1.b", " joined: 3", "node1", "node2")
        ev.ring(23, "1.b", " joined: 1 2", "node3")
        ev.driver("fault", 30, id="fence-failure", node="node2", mode="late")
        ev.ring(38, "1.c", " left: 2", "node1", "node3")
        ev.driver("power", 40, node="node2", state="off", reason="fencing")
        ev.driver("power", 41, node="node2", state="on", reason="fencing reboot")
        ev.ring(45, "1.d", " joined: 2", "node1")
        ev.driver("heal", 46, id="fence-failure", node="node2", mode="late")
        ev.driver("fault", 47, id="fence-failure", mode="fail")
        ev.driver("fault", 50, id="partition", groups=[["node3"], ["node2", "node1"]])
        ev.ring(57, "1.e", " left: 3", "node1", "node2")
        ev.ring(59, "3.e", " left: 1 2", "node3")
        ev.driver("heal", 60, id="partition", groups=[["node3"], ["node2", "node1"]])
        ev.ring(65, "1.f", " joined: 3", "node1")
        ev.driver("fault", 70, id="delay", node="node1", ms=50)
        ev.driver("heal-all", 75)
        ev.driver("fault", 80, id="crash-reboot", node="node1")
        ev.ring(81, "1.10", " joined: 3", "node1")
        ev.log("node1", "Lost attribute writer node2", 82)
        self.assertEqual(reduce(ev.events)["sequences"][0], [])
        self.assertEqual(self.faults(ev), [
            {"t": 1, "kind": "crash", "node": 0},
            {"t": 3, "kind": "daemon-crash", "node": 1},
            {"t": 10, "kind": "hang", "node": 2, "span": 9},
            {"t": 20, "kind": "resume", "node": 2},
            {"t": 21, "kind": "merge", "span": 2},
            {"t": 30, "kind": "hang", "node": 1, "span": 9},
            {"t": 40, "kind": "crash", "node": 1},
            {"t": 45, "kind": "merge"},
            {"t": 50, "kind": "partition", "groups": [[0, 1], [2]], "span": 9},
            {"t": 65, "kind": "merge"},
        ])

    def test_unnoticed(self) -> None:
        """A hang or a partition that ends before corosync notices it only delays messages."""
        ev = Events().nodes("node1", "node2")
        ev.driver("fault", 10, id="hang", node="node2")
        ev.driver("heal", 15, id="hang", node="node2")
        ev.ring(16, "1.a", "", "node1", "node2")  # formed anew, without a change
        ev.driver("fault", 20, id="partition", groups=[["node1"], ["node2"]])
        ev.driver("heal", 25, id="partition", groups=[["node1"], ["node2"]])
        self.assertEqual(self.faults(ev), [])
        # a later loss of the node does not belong to them, though nothing is logged in between
        ev.driver("fault", 30, id="crash-reboot", node="node2")
        ev.ring(38, "1.c", " left: 2", "node1")
        self.assertEqual(self.faults(ev), [{"t": 30, "kind": "crash", "node": 1, "span": 8}])
        ev = Events().nodes("node1", "node2")
        ev.driver("fault", 10, id="hang", node="node2")
        ev.driver("heal", 15, id="hang", node="node2")
        ev.ring(15 + 3700 + 1,  # 1.2 times the token timeout, and 100 ms
                 "1.a", " left: 2", "node1")
        self.assertEqual(self.faults(ev), [])

    def test_noticed_after_the_heal(self) -> None:
        ev = Events().nodes("node1", "node2")
        ev.driver("fault", 10, id="hang", node="node2")
        ev.driver("heal", 15, id="hang", node="node2")
        ev.ring(17, "1.a", " left: 2", "node1")
        self.assertEqual(self.faults(ev), [{"t": 10, "kind": "hang", "node": 1, "span": 7},
                                          {"t": 15, "kind": "resume", "node": 1}])

    def test_noticed_until(self) -> None:
        """Until when corosync may notice a loss that a hang of node2 at 10 ms caused."""
        def healed(*later: tuple[str, int, dict[str, Any]], nodes: int = 2,
                   fault: dict[str, Any] | None = None) -> int | None:
            ev = Events().nodes(*(f"node{i + 1}" for i in range(nodes)))
            ev.driver("heal", 5, id="hang", node="node2")
            ev.driver("fault", 10, **(fault or {"id": "hang", "node": "node2"}))
            hang = ev.events[-1]
            for typ, t, fields in later:
                ev.driver(typ, t, **{"node": "node1", **fields} if typ == "power" else fields)
            return reduce_attrd.Run(ev.events).healed(hang)

        heal = ("heal", 20, {"id": "hang", "node": "node2"})
        self.assertIsNone(healed())
        # the token timeout grows with the nodes beyond two
        for nodes, consensus in ((1, 3700), (2, 3700), (3, 4480), (4, 5260)):
            with self.subTest(nodes=nodes):
                self.assertEqual(healed(heal, nodes=nodes), 20 + consensus)
        self.assertEqual(healed(("heal-all", 30, {}), ("heal-all", 40, {})), 3730)
        # the heal of another fault is not its heal
        for other in ({"id": "delay", "node": "node2"}, {"id": "hang", "node": "node1"}):
            with self.subTest(other=other):
                self.assertIsNone(healed(("heal", 15, other)))
        groups = {"id": "partition", "groups": [["node1"], ["node2"]]}
        self.assertEqual(healed(("heal", 15, {"id": "partition", "groups": [["node2"], ["node1"]]}),
                                ("heal", 20, groups), fault=groups), 3720)
        # not after the next fault that can cause a loss, from when it began
        for typ, fields, until in (
                ("fault", {"id": "partition", "begun": 1000 * MS}, 1000), ("fault", {"id": "hang"}, 1500),
                ("fault", {"id": "delay"}, 3720), ("fault", {"id": "daemon-crash"}, 3720),
                ("heal", {"id": "hang"}, 3720), ("power", {"state": "off"}, 1500),
                ("power", {"state": "on"}, 3720), ("other", {"state": "off"}, 3720)):
            with self.subTest(typ=typ, fields=fields):
                self.assertEqual(healed(("power", 15, {"state": "off"}), heal, (typ, 1500, fields)), until)

    def test_loss(self) -> None:
        """When the last of the others noticed that nodes had gone."""
        def ring(t: int, node: int, joined: str = "", left: str = "") -> reduce_attrd.Ring:
            return reduce_attrd.Ring(t, f"n{node}", "1", {f"n{i}" for i in joined}, {f"n{i}" for i in left})

        def loss(*rings: reduce_attrd.Ring, until: int | None = None, gone: str = "3") -> int | None:
            out = {f"n{i}" for i in gone}
            return reduce_attrd.loss(list(rings), 10, until, out, {"n1", "n2", "n3", "n4"} - out)

        self.assertIsNone(loss())
        self.assertEqual(loss(ring(10, 1, left="3"), ring(15, 2, left="3")), 15)
        self.assertEqual(loss(ring(10, 1, left="3")), 10)
        self.assertIsNone(loss(ring(9, 1, left="3")))
        self.assertEqual(loss(ring(12, 1, left="3"), ring(15, 1, left="3")), 12)
        self.assertEqual(loss(ring(15, 1, left="3"), ring(20, 2, left="3"), until=20), 20)
        self.assertEqual(loss(ring(15, 1, left="3"), ring(20, 2, left="3"), until=19), 15)
        # another node that leaves or joins changes nothing, nor what one of the gone logs
        self.assertEqual(loss(ring(11, 1, left="4"), ring(12, 1, joined="4"), ring(15, 1, left="3")), 15)
        self.assertEqual(loss(ring(15, 1, left="23"), ring(20, 2, left="3"), gone="23"), 15)
        # up to when they joined again, or a membership formed without a change
        for end in (ring(16, 2, joined="3"), ring(16, 2)):
            with self.subTest(end=end):
                self.assertEqual(loss(ring(15, 1, left="3"), end, ring(20, 4, left="3")), 15)

    def test_left(self) -> None:
        """When a manager that ended had left, by the first peer that said so in time."""
        def end(*lines: tuple[int, str]) -> int:
            ev = Events().nodes("node1", "node2")
            for t, what in lines:
                ev.log("node1", f"Node node2[2] is {what} a peer", t)
            return reduce_attrd.Run(ev.events).end("node2", 10, 20)

        gone = "no longer"
        for t, want in ((9, 20), (10, 10), (1020, 1020), (1021, 20)):
            with self.subTest(t=t):
                self.assertEqual(end((t, gone), (2000, gone)), want)
        self.assertEqual(end((12, "now"), (15, gone), (16, gone)), 15)

    def test_a_fault_that_was_not_noticed_after_one_that_was(self) -> None:
        ev = Events().nodes("node1", "node2")
        ev.driver("fault", 10, id="hang", node="node2").ring(15, "1.a", " left: 2", "node1")
        ev.driver("heal", 20, id="hang", node="node2").ring(25, "1.b", " joined: 2", "node1")
        ev.driver("fault", 9000, id="hang", node="node2").driver("heal", 9010, id="hang", node="node2")
        self.assertEqual([o["kind"] for o in self.faults(ev)], ["hang", "resume", "merge"])

    def test_lines_of_corosync_without_a_message(self) -> None:
        ev = Events().nodes("node1", "node2").ring(1, "1.a", " joined: 2", "node1")
        ev.events.append({"type": "log", "src": "node1/corosync", "host": "node1", "t": 2 * MS, "raw": "x"})
        self.assertEqual([o["kind"] for o in self.faults(ev)], ["merge"])

    def test_next_fault(self) -> None:
        """After the heal, a loss belongs to the next fault, if that can cause one."""
        for fid, kinds in (("delay", ["hang", "resume"]), ("crash-reboot", ["crash"])):
            ev = Events().nodes("node1", "node2")
            ev.driver("fault", 10, id="hang", node="node2")
            ev.driver("heal", 5000, id="hang", node="node2")
            ev.driver("fault", 5100, id=fid, node="node2")
            ev.ring(6000, "1.a", " left: 2", "node1")
            self.assertEqual([o["kind"] for o in self.faults(ev)], kinds)

    def test_off_already(self) -> None:
        """A fenced node that had crashed before: its return is not a loss."""
        ev = Events().nodes("node1", "node2")
        ev.driver("fault", 10, id="crash-reboot", node="node2")
        ev.ring(18, "1.a", " left: 2", "node1")
        ev.driver("power", 19, node="node2", state="off", reason="fencing")
        ev.ring(25, "1.b", " joined: 2", "node1")
        ev.ring(40, "1.c", " left: 2", "node1")
        self.assertEqual(self.faults(ev), [
            {"t": 10, "kind": "crash", "node": 1, "span": 8},
            {"t": 19, "kind": "crash", "node": 1},
            {"t": 25, "kind": "merge"}])

    def test_fault_times(self) -> None:
        """A fault is timed from when the driver began it (`begun`, else its step's start) to
        when it recorded it."""
        ev = Events().nodes("node1", "node2")
        ev.driver("fault", 10, id="daemon-crash", node="node1", daemon="pacemaker-attrd", begun=8 * MS)
        ev.driver("step-start", 20, step=1, fault={"id": "hang", "node": "node2"})
        ev.ring(24, "1.a", " left: 2", "node1")
        ev.driver("fault", 25, id="hang", node="node2")
        ev.driver("step-end", 26, step=1)
        ev.driver("step-start", 30, step=2, wait="settled")
        ev.driver("step-start", 40, step=3, heal="hang")
        ev.driver("heal", 45, id="hang", node="node2")
        ev.driver("fault", 50, id="crash-reboot", node="node1")
        # recorded after a power-off that came while it was being injected
        ev.driver("power", 60, node="node2", state="off", reason="fencing")
        ev.driver("fault", 61, id="partition", groups=[["node1"], ["node2"]], begun=59 * MS)
        ev.ring(67, "1.b", " left: 2", "node1")
        self.assertEqual([(o["kind"], o["t"], o.get("span", 0)) for o in self.faults(ev)],
                         [("daemon-crash", 8, 2), ("hang", 20, 5), ("resume", 40, 5), ("crash", 50, 0),
                          ("partition", 59, 8), ("crash", 60, 7)])

    def test_stops(self) -> None:
        """A manager that stops by itself leaves as its process ends, after its last line: when a
        peer first says so. The next manager may have the same PID."""
        ev = Events().nodes("node1", "node2", "node3")
        ev.log("node2", "Lost connection to the CIB manager, shutting down", 4, func="attrd_cib_destroy_cb")
        ev.log("node2", "Shutting down attribute manager", 5)
        ev.log("node2", "Exiting pacemaker-attrd | with status 0 (CRM_EX_OK: OK)", 9)
        ev.log("node2", "Disconnected", 12, func="qb_ipcs_disconnect")  # after its exit line
        ev.log("node2", "Changed active directory to /", 4999)
        ev.log("node2", "Starting Pacemaker node attribute manager", 5000)
        ev.log("node2", "Connecting", 5001, func="other")
        self.assertEqual(self.faults(ev), [{"t": 5, "kind": "daemon-crash", "node": 1, "span": 4, "stopped": True}])
        ev.log("node1", "Node node3[3] is no longer a peer", 10)
        ev.log("node1", "Node node2[2] is no longer a peer", 15)
        ev.log("node3", "Node node2[2] is no longer a peer", 16)
        self.assertEqual(self.faults(ev), [{"t": 5, "kind": "daemon-crash", "node": 1, "span": 10, "stopped": True}])

    def test_stops_without_exit(self) -> None:
        """Without the line of its exit, a manager's last line is the one before the next
        manager's: before a new PID, or before the start."""
        for pid in (10, 11):
            ev = Events().nodes("node1")
            ev.log("node1", "Shutting down attribute manager", 5)
            ev.log("node1", "Closing", 6, func="other").log("node1", "Bye", 7, func="other")
            ev.log("node1", "Changed active directory to /", 4999, pid=pid)
            ev.log("node1", "Starting Pacemaker node attribute manager", 5000, pid=pid)
            ev.log("node1", "Connecting", 5001, pid=pid, func="other")
            self.assertEqual(self.faults(ev), [{"t": 5, "kind": "daemon-crash", "node": 0, "span": 2, "stopped": True}])

    def test_stops_at_the_end(self) -> None:
        """A manager that stops, with none after it."""
        ev = Events().nodes("node1").log("node1", "Shutting down attribute manager", 5)
        ev.log("node1", "Bye", 7, func="other")
        self.assertEqual(self.faults(ev), [{"t": 5, "kind": "daemon-crash", "node": 0, "span": 2, "stopped": True}])

    def test_kill_noticed(self) -> None:
        """A killed manager has left when a peer says so; a line long after tells nothing."""
        ev = Events().nodes("node1", "node2")
        ev.driver("fault", 10, id="daemon-crash", node="node2", daemon="pacemaker-attrd")
        ev.log("node1", "Node node2[2] is no longer a peer", 13)
        ev.driver("fault", 3000, id="daemon-crash", node="node2", daemon="pacemaker-attrd")
        ev.log("node1", "Node node2[2] is no longer a peer", 9000)
        self.assertEqual(self.faults(ev), [
            {"t": 10, "kind": "daemon-crash", "node": 1, "span": 3},
            {"t": 3000, "kind": "daemon-crash", "node": 1}])

    def test_loss_after_the_cut(self) -> None:
        """The trace ends before corosync notices the last fault, and before nodes merge again."""
        ev = Events().nodes("node1", "node2")
        ev.driver("fault", 10, id="hang", node="node2")
        ev.driver("activity-end", 15)
        ev.ring(18, "1.a", " left: 2", "node1")
        ev.ring(30, "1.b", " joined: 2", "node1")
        self.assertEqual(self.faults(ev), [{"t": 10, "kind": "hang", "node": 1, "span": 8}])

    def test_cut(self) -> None:
        """The trace ends at the end of the activity, before every fault is healed."""
        ev = Events().nodes("node1")
        ev.log("node1", "Lost attribute writer node1", 1)
        ev.driver("fault", 2, id="crash-reboot", node="node1")
        ev.driver("activity-end", 2)
        for t in (2, 3):
            ev.log("node1", "Starting an election to determine the writer", t)
        ev.driver("heal-all", 4)
        self.assertEqual(obs(reduce(ev.events), 0), [{"kind": "lost-writer", "peer": 0}])
        self.assertEqual(self.faults(ev), [])

    def test_asymmetric(self) -> None:
        ev = Events().nodes("node1", "node2")
        ev.driver("fault", 1, id="partition", groups=[["node1"], ["node2"]], asymmetric=True)
        with self.assertRaisesRegex(UnsupportedError, "^an asymmetric partition$"):
            reduce(ev.events)


class RealRun(unittest.TestCase):
    def test_fixture(self) -> None:
        from testbed.trace import read_jsonl
        trace = reduce(read_jsonl(FIXTURE / "events.jsonl"))
        self.assertEqual((trace["nodes"], trace["attrs"], trace["protocol"]), (3, 2, "6"))
        self.assertEqual(trace["attributes"], ["#attrd-protocol", "#feature-set", "r-a1"])
        self.assertEqual([o["kind"] for o in trace["sequences"][-1]],
                         ["merge", "merge", "crash", "merge"])
        self.assertEqual(sum(len(s) for s in trace["sequences"]), 246)
        kinds = {o["kind"] for s in trace["sequences"] for o in s}
        self.assertTrue({"set", "same", "processed", "peer", "client", "won", "query",
                         "crash", "sync-to", "protocol-to", "vote-started", "counted", "waiting",
                         "presumed", "sent", "delivered"} <= kinds)
        msgs = {(o["kind"], o["msg"]) for s in trace["sequences"] for o in s if "msg" in o}
        self.assertTrue({("sent", "vote"), ("delivered", "vote"), ("sent", "sync-response"),
                         ("delivered", "update")} <= msgs)
        links: dict[tuple[int, int], tuple[int, int]] = {}
        self.assertEqual(reduce(read_jsonl(FIXTURE / "events.jsonl"), links), trace)
        seqs = trace["sequences"]
        self.assertEqual(len(links), sum(o["kind"] == "delivered" for s in seqs for o in s))
        for (j, i), (k, m) in links.items():
            got, sent = seqs[j][i], seqs[k][m]
            self.assertEqual((got["kind"], sent["kind"], got["msg"], got["peer"]),
                             ("delivered", "sent", sent["msg"], k))
            self.assertIn(sent["to"], (None, j))
            self.assertLessEqual(sent["t"], got["t"])


class Main(unittest.TestCase):
    def main(self, *argv: str) -> tuple[int, str, str]:
        out, err = io.StringIO(), io.StringIO()
        with contextlib.redirect_stdout(out), contextlib.redirect_stderr(err):
            rc = reduce_attrd.main(list(argv))
        return rc, out.getvalue(), err.getvalue()

    def test_main(self) -> None:
        rc, out, _ = self.main(str(FIXTURE))
        self.assertEqual(rc, 0)
        self.assertEqual(json.loads(out)["nodes"], 3)
        with self.assertRaises(SystemExit) as cm:
            self.main()
        self.assertEqual(cm.exception.code, 2)
        d = Path(tempfile.mkdtemp())
        self.addCleanup(shutil.rmtree, d)
        rc, _, err = self.main(str(d))  # no events at all
        self.assertEqual(rc, 2)
        self.assertIn("unsupported: no nodes", err)


if __name__ == "__main__":
    unittest.main()
