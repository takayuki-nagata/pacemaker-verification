# SPDX-License-Identifier: GPL-2.0-or-later
"""Tests of testbed/reduce_controld.py on synthetic events."""

from __future__ import annotations

import contextlib
import copy
import io
import json
import tempfile
import unittest
from pathlib import Path
from typing import Any

from testbed import logcat, reduce_controld
from testbed.reduce_common import UnsupportedError
from testbed.reduce_controld import reduce
from tests.scripts import logsite

MS = 1_000_000
BASED, CONTROLD = "pacemaker-based", "pacemaker-controld"
START = "Changed active directory to /var/lib/pacemaker/cores"


class Events:
    """Builds events.jsonl contents: log lines of the controllers and CIB managers, and driver events."""

    def __init__(self, *nodes: str) -> None:
        self.events: list[dict[str, Any]] = []
        self.seq: dict[str, int] = {}
        self.cpg: dict[tuple[str, str], int] = {}
        for n in nodes:
            self.driver("power", 0, node=n, state="on", reason="start")

    def log(self, host: str, msg: str, t: int, daemon: str = CONTROLD, pid: int = 9,
            func: str | None = None) -> Events:
        seq = self.seq.get(host, 0)
        self.seq[host] = seq + 1
        self.events.append({"type": "log", "src": f"{host}/{daemon}", "host": host, "msg": msg, "pid": pid,
                            **logsite.stamp(msg, func), "t": t * MS, "seq": seq, "sev": "debug"})
        return self

    def driver(self, type: str, t: int, **fields: Any) -> Events:
        self.events.append({"src": "driver", "type": type, "t": t * MS, **fields})
        return self

    def start(self, host: str, t: int, pid: int = 9) -> Events:
        return self.log(host, START, t, pid=pid)

    def send(self, host: str, n: int, target: str, op: str, t: int, pid: int = 9) -> Events:
        payload = f'<create_request_adv origin="x" t="crmd" crm_task="{op}" crm_xml="y">'
        return self.log(host, f"Queueing CPG message {n} to {target} (700 bytes, {len(payload)} bytes "
                        f"payload): {payload}", t, pid=pid)

    def deliver(self, host: str, sender: str, n: int, t: int, pid: int = 9, to: str = "<all>") -> Events:
        return self.log(host, f"Verified 700-byte CPG message {n} from crmd[{pid}]@{sender} to crmd@{to}", t)

    def group(self, host: str, t: int, members: list[str], joined: dict[str, str] | None = None,
              left: dict[str, str] | None = None, name: str = "crmd", pid: int = 9) -> Events:
        """A daemon of `host` logs a change of its process group (`cib`: the CIB manager)."""
        daemon = CONTROLD if name == "crmd" else BASED
        e = self.cpg.get((host, name), 0)
        self.cpg[host, name] = e + 1
        for n, why in (left or {}).items():
            self.log(host, f"Group {name} event {e}: {n} (node {n[4:]} pid 9) left via {why}", t, daemon, pid)
        for n, why in (joined or {}).items():
            self.log(host, f"Group {name} event {e}: node {n[4:]} pid 9 joined via {why}", t, daemon, pid)
        for n in members:
            self.log(host, f"Group {name} event {e}: {n} (node {n[4:]} pid 9) is member", t, daemon, pid)
        return self


def two() -> Events:
    """Two nodes whose CIB managers and controllers have started."""
    ev = Events("node1", "node2")
    ev.group("node1", 10, ["node1"], {"node1": "cpg_join"}, name="cib")
    ev.group("node2", 20, ["node1", "node2"], {"node2": "cpg_join"}, name="cib")
    ev.group("node1", 20, ["node1", "node2"], {"node2": "cpg_join"}, name="cib")
    ev.start("node1", 30).start("node2", 30)
    return ev.send("node1", 99, "all", "hello", 31)


def obs(ev: Events, j: int, times: bool = False) -> list[tuple[Any, ...]]:
    """The observations of sequence `j` after the first (a node's `start`)."""
    seq = reduce(ev.events)["sequences"][j]
    return [((o["t"],) if times else ()) + (o["kind"], *o["args"]) for o in seq]


class Lines(unittest.TestCase):
    def one(self, msg: str, func: str | None = None) -> list[tuple[Any, ...]]:
        first, *rest = obs(two().log("node1", msg, 100, func=func), 0)
        self.assertEqual(first, ("start",))
        return rest

    def test_lines_of_the_model(self) -> None:
        for msg, want in {
            "Processing I_ELECTION: [ state=S_IDLE cause=C_FSA_INTERNAL origin=do_cib_updated ]":
                ("fsa-input", "election", "idle"),
            "State transition S_ELECTION -> S_FINALIZE_JOIN | input=I_X cause=C_X origin=x":
                ("fsa-transition", "election", "finalizeJoin"),
            "Processed election-DC round 3 vote (current round 2) from node2 (Recorded)":
                ("vote-done", 3, 1, "vote", "counted"),
            "Processed election-DC round 3 no-vote (current round 2) from node2 (Peer is not part of our cluster)":
                ("vote-done", 3, 1, "no-vote", "outside"),
            "election-DC round 1 (owner node ID 2) lost: vote from node2 (Uptime)":
                ("vote-lost", 1, 1, "vote", 1),
            "Lose: 0.058267 vs 0.060511 (usec)": ("cpu-less", 58267, 60511),
            "Lose: 0 vs 5 (seconds)": ("cpu-less", 0, 5),
            "Win: 1.060511 vs 1.000005 (usec)": ("cpu-more", 1060511, 1000005),
            "Win: 5 vs 0 (seconds)": ("cpu-more", 5, 0),
            "Starting new join round join-2": ("join-round", 2),
            "Sending join-1 offer to node2": ("offer-made", 1, 1),
            "Accepting join-1 request from node2 (with first CIB generation) | ref=x":
                ("join-accepted", 1, 1, "first"),
            "Accepting join-1 request from node2 (with better CIB generation than current best from node1) | ref=x":
                ("join-accepted", 1, 1, "better"),
            "Accepting join-1 request from node2 | ref=x": ("join-accepted", 1, 1, "plain"),
            "Finalizing join-1 for 2 nodes (sync'ing from local CIB)": ("join-finalized", 1, 2, 0),
            "Finalizing join-3 for 2 nodes (sync'ing CIB from node2)": ("join-finalized", 3, 2, 1),
            "Could not sync CIB from node2 in join-2: Timer expired": ("sync-failed", 2, 1, "failed"),
            f"Could not sync CIB from node2 in join-2: {reduce_controld.OLDER}": ("sync-failed", 2, 1, "old"),
            "Updating node history for node2 from join-1 confirmation": ("confirm-taken", 1, 1),
            "Updating local node history for join-1 from query result": ("confirm-taken", 1, 0),
            "Acknowledging join-1 request from node2": ("verdict-sent", 1, 1, "ack"),
            "Nacking join-1 request from node2": ("verdict-sent", 1, 1, "nack"),
            "Cancelling the transition: inactive": ("te-cancels", "inactive"),
            "Cancelling the transition: active": ("te-cancels", "active"),
            "Election Trigger just popped | input=I_DC_TIMEOUT time=20000ms": ("timer-popped", "dc"),
            "Set DC to node2 (3.19.6)": ("dc-set", 1),
            "Unset DC (was node2)": ("dc-unset", 1),
        }.items():
            with self.subTest(msg=msg):
                self.assertEqual(self.one(msg), [want])

    def test_lines_that_are_passed_over(self) -> None:
        """Inputs, timers and messages that the model leaves out, and lines that no model has."""
        for msg in ("Processing I_PE_CALC: [ state=S_IDLE cause=C_FSA_INTERNAL origin=x ]",
                    "Cluster Recheck Timer just popped | input=I_PE_CALC time=900000ms",
                    "Received CIB diff notification: DC=true",
                    "Remote node node2 is now member (was in unknown state)"):
            with self.subTest(msg=msg):
                self.assertEqual(self.one(msg), [])
        self.assertEqual(self.one("Something else", func="other"), [])

    def test_the_table_has_fields_of_the_catalog(self) -> None:
        for kind, fields in reduce_controld.FIELDS.items():
            sites = [s for s in logcat.SITES if s.kind == kind]
            self.assertTrue(sites, kind)
            for s in sites:
                if s.xml:  # its fields are the attributes of the element
                    self.assertEqual([f for f, _ in fields], ["admin_epoch", "epoch", "num_updates"])
                else:
                    self.assertLessEqual({f for f, _ in fields}, set(s.fields), kind)

    def test_a_line_about_no_node(self) -> None:
        with self.assertRaisesRegex(UnsupportedError, "node1: a line about 'node7', not a node"):
            self.one("Set DC to node7 (3.19.6)")

    def test_messages(self) -> None:
        """The operation of a message comes from the line that queued it; one that the model leaves out
        is passed over by its sender and its receiver."""
        ev = two().log("node2", "Node node1 is now a peer | DC=<none> old=0 new=0x4000000", 35)
        ev.send("node1", 1, "all", "vote", 40).send("node1", 2, "all", "throttle", 41)
        ev.send("node1", 3, "node2", "join_offer", 42)
        for n in (1, 2, 3):
            ev.deliver("node2", "node1", n, 50 + n, to="<all>" if n < 3 else "node2")
        self.assertEqual(obs(ev, 0), [("start",), ("sent", "all", "vote"), ("sent", 1, "join_offer")])
        self.assertEqual(obs(ev, 1), [("start",), ("controller-peer", 0, "now"), ("got", 0, "vote"),
                                      ("got", 0, "join_offer")])

    def test_a_log_without_messages(self) -> None:
        ev = two().log("node1", "Started election-DC round 1", 40)
        self.assertEqual(obs(ev, 0), [("start",), ("vote-started", 1)])
        ev.events = [e for e in ev.events if "Queueing" not in e.get("msg", "")]
        with self.assertRaisesRegex(UnsupportedError, "did not log the messages"):
            reduce(ev.events)
        ev = Events("node1").start("node1", 30).log("node1", "Sending join-1 offer to node1", 40)
        with self.assertRaisesRegex(UnsupportedError, "did not log the messages"):
            reduce(ev.events)

    def test_messages_of_two_processes(self) -> None:
        """Both have the same ID and count their messages from 1: the join that the receiver logged last
        tells which one sent it."""
        peer = "Node node2 is now a peer | DC=<none> old=0 new=0x4000000"
        ev = two().log("node1", peer, 35).send("node2", 1, "all", "vote", 40)
        ev.start("node2", 60).send("node2", 1, "all", "no-vote", 70)
        ev.deliver("node1", "node2", 1, 72)
        ev.log("node1", "Node node2 is no longer a peer | DC=<none> old=0x4000000 new=0", 74)
        ev.log("node1", peer, 75).deliver("node1", "node2", 1, 80)
        self.assertEqual([o for o in obs(ev, 0) if o[0] == "got"], [("got", 1, "vote"), ("got", 1, "no-vote")])

    def test_a_payload_without_an_operation(self) -> None:
        with self.assertRaisesRegex(UnsupportedError, "node1: a message without an operation"):
            reduce_controld.operation("node1", '<x t="crmd">crm_task="vote"')

    def test_a_vote_that_is_not_counted_for_another_reason(self) -> None:
        with self.assertRaisesRegex(UnsupportedError, "a vote that is not counted: Superseded"):
            self.one("Processed election-DC round 3 vote (current round 2) from node2 (Superseded)")

    def test_its_own_join(self) -> None:
        """A controller's line that it is in the group itself is left out; that it is no longer, not."""
        ev = two().log("node1", "Node node1 is now a peer | DC=<none> old=0 new=0x4000000", 40)
        ev.log("node1", "Node node1 is no longer a peer | DC=<none> old=0x4000000 new=0", 50)
        self.assertEqual(obs(ev, 0), [("start",), ("controller-peer", 0, "no longer")])

    def test_group(self) -> None:
        """The lines of a change are one observation; another process may count from the same number."""
        ev = two().group("node1", 40, ["node2", "node1"], {"node2": "cpg_join"})
        ev.group("node1", 41, ["node1"], left={"node2": "cpg_leave"})
        ev.group("node1", 42, ["node1"], {"node1": "cpg_join"}, name="other")
        ev.start("node1", 60).group("node1", 61, ["node1"], {"node1": "cpg_join"})
        ev.events[-1]["msg"] = ev.events[-1]["msg"].replace("event 2", "event 1")
        ev.events[-2]["msg"] = ev.events[-2]["msg"].replace("event 2", "event 1")
        self.assertEqual(obs(ev, 0), [("start",), ("group", [], [0, 1]), ("group", [1], [0]), ("start",),
                                      ("group", [], [0])])

    def test_group_begins_with_the_first_line(self) -> None:
        ev = two().log("node1", "Group crmd event 0: node 2 pid 9 joined via cpg_join", 40)
        for n in (1, 2):
            ev.log("node1", f"Group crmd event 0: node{n} (node {n} pid 9) is member", 44 + n)
        self.assertEqual(obs(ev, 0, times=True), [(30, "start"), (40, "group", [], [0, 1])])


class Given(unittest.TestCase):
    """What the environment gives a controller."""

    def test_processor_time(self) -> None:
        """The time goes before the message whose count reads it, or stands alone before any."""
        first = two().log("node1", "Current CPU usage is: 1s, 5us", 40)
        self.assertEqual(obs(first, 0, times=True), [(30, "start"), (40, "cpu", 1000005)])
        ev = two().log("node1", "Node node2 is now a peer | DC=<none> old=0 new=0x4000000", 35)
        ev.send("node2", 1, "all", "vote", 40).deliver("node1", "node2", 1, 41)
        ev.log("node1", "Current CPU usage is: 2s, 60511us", 42)
        ev.log("node1", "Lose: 2 vs 5 (seconds)", 43)
        self.assertEqual(obs(ev, 0, times=True)[2:], [
            (41, "cpu", 2060511), (41, "got", 1, "vote"), (43, "cpu-less", 2, 5)])
        # the message still leads to its receipt, though the processor time was put before that
        links: dict[tuple[int, int], tuple[int, int]] = {}
        trace = reduce(ev.events, links)
        self.assertEqual(links, {(0, 3): (1, 1)})
        self.assertEqual([trace["sequences"][j][i]["kind"] for j, i in ((0, 3), (1, 1))], ["got", "sent"])
        self.assertEqual(trace["node_names"], ["node1", "node2"])
        with self.assertRaisesRegex(UnsupportedError, "two readings of the processor time from one event on"):
            reduce(ev.log("node1", "Current CPU usage is: 2s, 60600us", 44).events)

    def test_version(self) -> None:
        """An answer to an offer has a version that the node's CIB manager had since the offer: each, the
        latest first, and no older one."""
        answer = "Respond to join offer join-1 from node1"
        done = "Completed cib_modify operation for section status: OK (rc=0, origin=node1/x/3, version=0.7.{})"
        offer = "Processing I_JOIN_OFFER: [ state=S_PENDING cause=C_HA_MESSAGE origin=route_message ]"
        ev = two().log("node2", done.format(1), 38, BASED).log("node2", done.format(2), 39, BASED)
        ev.log("node2", offer, 40).log("node2", done.format(2), 41, BASED)
        ev.log("node2", "Replaced 0.7.2 with 1.0.3 from node1", 42, BASED).log("node2", answer, 43)
        self.assertEqual(obs(ev, 1), [("start",), ("fsa-input", "joinOffer", "pending"),
                                      ("version", 1, 0, 3, 0, 7, 2), ("join-answered", 1, 0)])
        # the next offer is answered with what the CIB manager had last
        ev.log("node2", offer, 44).log("node2", answer, 45)
        self.assertEqual(obs(ev, 1)[-2:], [("version", 1, 0, 3), ("join-answered", 1, 0)])
        with self.assertRaisesRegex(UnsupportedError, "node2: an offer or an answer before any version"):
            reduce(two().log("node2", answer, 43).events)
        one = two().log("node2", done.format(1), 40, BASED).log("node2", answer, 43)
        self.assertEqual(obs(one, 1), [("start",), ("version", 0, 7, 1), ("join-answered", 1, 0)])
        # the version that it had at the offer is not known, though it logged one before the answer
        late = two().log("node2", offer, 39).log("node2", done.format(1), 40, BASED).log("node2", answer, 43)
        with self.assertRaisesRegex(UnsupportedError, "node2: an offer or an answer before any version"):
            reduce(late.events)
        # a CIB manager that starts has no version until it logs one
        with self.assertRaisesRegex(UnsupportedError, "node2: an offer or an answer before any version"):
            reduce(ev.log("node2", START, 50, BASED).log("node2", answer, 51).events)

    def test_order_of_an_offer_to_all(self) -> None:
        """Each offer is followed by its message, which does not end the pass; an offer to one node that
        asked, and then to the DC itself, tells no order."""
        ev = two().log("node1", "Starting new join round join-1", 40)
        for t, n in enumerate((2, 1)):
            ev.log("node1", f"Sending join-1 offer to node{n}", 41 + t)
            ev.send("node1", t + 1, f"node{n}", "join_offer", 41 + t)
        self.assertEqual(obs(ev, 0)[1], ("table", [1, 0]))
        ev.log("node1", "Waiting on join-1 requests from 2 outstanding nodes", 43, func="do_dc_join_offer_all")
        for t, n in enumerate((1, 2)):
            ev.log("node1", f"Sending join-1 offer to node{n}", 50 + t)
            ev.send("node1", t + 3, f"node{n}", "join_offer", 50 + t)
        self.assertEqual([o for o in obs(ev, 0) if o[0] == "table"], [("table", [1, 0])])

    def test_order_with_an_inactive_node(self) -> None:
        """The membership that the offers are based on is told before the first, within the pass."""
        ev = two().log("node1", "Starting new join round join-1", 40)
        ev.log("node1", "Not making join-1 offer to inactive node node2", 41)
        ev.log("node1", "Making join-1 offers based on membership event 5", 42)
        ev.log("node1", "Sending join-1 offer to node1", 43)
        self.assertEqual(obs(ev, 0)[1], ("table", [1, 0]))

    def test_orders_that_do_not_contain_each_other(self) -> None:
        ev = two().driver("power", 0, node="node3", state="on")
        ev.group("node3", 21, ["node1", "node2", "node3"], {"node3": "cpg_join"}, name="cib")
        for t, n in enumerate((1, 2, 2, 3)):
            ev.log("node1", f"Sending join-1 offer to node{n}", 40 + t)
        with self.assertRaisesRegex(UnsupportedError, r"the order of the nodes changed from \[0, 1\] to \[1, 2\]"):
            reduce(ev.events)

    def test_order_of_the_nodes(self) -> None:
        """The longest pass through the nodes that a process showed goes to its start."""
        ev = two()
        for t, n in enumerate((2, 1)):
            ev.log("node1", f"Sending join-1 offer to node{n}", 40 + t)
        ev.log("node1", "Waiting on join-1 requests from 2 outstanding nodes", 43)
        ev.log("node1", "Sending join-1 offer to node1", 50)
        self.assertEqual(obs(ev, 0)[:3], [("start",), ("table", [1, 0]), ("offer-made", 1, 1)])
        # the next process has an order of its own
        ev.start("node1", 60)
        for t, n in enumerate((1, 2)):
            ev.log("node1", f"Sending join-1 offer to node{n}", 61 + t)
        self.assertEqual([o for o in obs(ev, 0) if o[0] == "table"], [("table", [1, 0]), ("table", [0, 1])])
        # each at the time of its start
        self.assertEqual([o[0] for o in obs(ev, 0, times=True) if o[1] == "table"], [30, 60])
        # a shorter one that fits changes nothing; one that comes again begins another pass
        ev.log("node1", "Sending join-1 offer to node1", 65).log("node1", "Sending join-1 offer to node2", 66)
        self.assertEqual(len([o for o in obs(ev, 0) if o[0] == "table"]), 2)
        for t, n in enumerate((2, 1)):
            ev.log("node1", f"Sending join-2 offer to node{n}", 70 + t)
        with self.assertRaisesRegex(UnsupportedError, "the order of the nodes changed"):
            reduce(ev.events)

    def test_nodes_to_be_down(self) -> None:
        """What the DC expected of a node that it lost goes before the line that tells the loss."""
        lost = "Node node2 is no longer a peer | DC=true old=0x4000000 new=0"
        ev = two().group("node1", 50, ["node1"], left={"node2": "cluster exit"}).log("node1", lost, 51)
        ev.log("node1", "Shutdown action 8 (x) found for node 2", 52)
        # a change of the CIB later, and a request of a node that is not active, whose name it has
        ev.log("node1", "No reason to expect node 2 to be down", 53)
        ev.log("node1", "No reason to expect node node2 to be down", 54)
        first = [("start",), ("downs", [1]), ("group", [1], [0]), ("controller-peer", 1, "no longer")]
        self.assertEqual(obs(ev, 0), first)
        ev.group("node1", 60, ["node1"], left={"node2": "cluster exit"}).log("node1", lost, 61)
        ev.log("node1", "No reason to expect node 2 to be down", 62)
        self.assertEqual(obs(ev, 0), [*first, ("downs", []), ("group", [1], [0]),
                                      ("controller-peer", 1, "no longer")])
        # the DC may have the attributes of the node deleted in between
        ev = two().group("node1", 50, ["node1"], left={"node2": "cluster exit"}).log("node1", lost, 51)
        ev.log("node1", "Deleting transient attributes for node node2 (via CIB call 9) | xpath=//x", 52)
        self.assertEqual(obs(ev.log("node1", "Shutdown action 8 (x) found for node 2", 53), 0), first)

    def test_two_nodes_lost_at_once(self) -> None:
        """What the DC expected of the second goes before the step, too, though it logs more between."""
        lost = "Cluster node node{} is now lost (was member)"
        ev = two().driver("power", 0, node="node3", state="on")
        ev.group("node3", 21, ["node1", "node2", "node3"], {"node3": "cpg_join"}, name="cib")
        ev.log("node1", lost.format(2), 50).log("node1", "Unset DC (was node2)", 51)
        ev.log("node1", lost.format(3), 52).log("node1", "Shutdown action 8 (x) found for node 3", 53)
        ev.log("node1", "Updated cache after membership event 7.", 54)
        ev.log("node1", lost.format(2), 60).log("node1", "Shutdown action 9 (x) found for node 2", 61)
        self.assertEqual([o[0] for o in obs(ev, 0)], [
            "start", "downs", "controller-node", "dc-unset", "controller-node", "membership-changed", "downs",
            "controller-node"])

    def test_what_is_given_goes_in_its_order_to_the_last_step(self) -> None:
        """Neither an earlier step nor the news of a fencing begins the one that loses a node."""
        ev = two().log("node1", "Node node2 is now a peer | DC=<none> old=0 new=0x4000000", 35)
        ev.send("node2", 1, "all", "vote", 40).deliver("node1", "node2", 1, 41)
        ev.log("node1", "Peer node2 was terminated (reboot) by node1 on behalf of x@node1: OK | event=1", 45)
        ev.log("node1", "Cluster node node2 is now lost (was member)", 50)
        ev.log("node1", "Shutdown action 8 (x) found for node 2", 51)
        ev.log("node1", "Current CPU usage is: 1s, 5us", 52)
        self.assertEqual(obs(ev, 0, times=True)[2:], [
            (41, "got", 1, "vote"), (45, "fenced", 1), (50, "downs", [1]), (50, "cpu", 1000005),
            (50, "controller-node", 1, "lost")])

    def test_fenced(self) -> None:
        line = "Peer {} was{} terminated (reboot) by node1 on behalf of x@node1: OK | event=1"
        ev = two().log("node1", line.format("node2", ""), 40).log("node1", line.format("node1", " not"), 41)
        ev.log("node1", line.format("other", ""), 42)
        self.assertEqual(obs(ev, 0), [("start",), ("fenced", 1)])

    def test_fenced_before_it_was_seen(self) -> None:
        """The controller then logs the node as lost, outside of a change of the membership."""
        ev = two().log("node1", "Peer node2 was terminated (reboot) by node1 on behalf of x@node1: OK | event=1", 40)
        ev.log("node1", "Cluster node node2 is now lost (was in unknown state)", 40)
        with self.assertRaisesRegex(UnsupportedError, "node2 was fenced before node1 ever saw it"):
            reduce(ev.events)


class FaultsTest(unittest.TestCase):
    def driver(self, ev: Events) -> list[tuple[Any, ...]]:
        """The driver's sequence after the two boots."""
        seq = reduce(ev.events)["sequences"][-1]
        self.assertEqual([(o["kind"], o["args"]) for o in seq[:2]], [("boot", [0]), ("boot", [1])])
        return [(o["t"], o.get("span", 0), o["kind"], *o["args"]) for o in seq[2:]]

    def test_split_and_merge(self) -> None:
        """The CIB managers' group tells them; the merge begins as soon as a controller saw it."""
        ev = two().driver("fault", 1000, id="partition")
        ev.group("node1", 2000, ["node1"], left={"node2": "cluster exit"}, name="cib")
        ev.group("node2", 2010, ["node2"], left={"node1": "cluster exit"}, name="cib")
        ev.group("node1", 5000, ["node1", "node2"], {"node2": "cluster join"})
        ev.group("node1", 5100, ["node1", "node2"], {"node2": "cluster join"}, name="cib")
        ev.group("node2", 5200, ["node1", "node2"], {"node1": "cluster join"}, name="cib")
        ev.log("node2", "Cluster node node1 is now member (was lost)", 5300)
        unseen = copy.deepcopy(ev)
        self.assertEqual(self.driver(ev), [(1000, 1010, "partition", [0], [1]), (5000, 300, "merge", [0, 1])])
        # without what the controllers saw, it lasts as long as the CIB managers took to see it
        unseen.events = [e for e in unseen.events if e["t"] <= 2010 * MS or BASED in e["src"]]
        self.assertEqual(self.driver(unseen)[1], (5100, 100, "merge", [0, 1]))

    def test_kill(self) -> None:
        """A kill takes effect by the first line that shows it, or as the driver says at the latest."""
        def kill(daemon: str = CONTROLD) -> Events:
            return two().driver("fault", 1100, id="daemon-crash", daemon=daemon, node="node2", begun=1000 * MS)
        self.assertEqual(self.driver(kill()), [(1000, 100, "kill", 1)])
        left = {"node2": "cpg_procdown"}
        self.assertEqual(self.driver(kill().group("node1", 1040, ["node1"], left=left)), [(1000, 40, "kill", 1)])
        self.assertEqual(self.driver(kill().start("node2", 1030, pid=11)), [(1000, 30, "kill", 1)])
        # neither a change without it nor one from before the kill shows it
        self.assertEqual(self.driver(kill().group("node1", 1020, ["node1", "node2"])), [(1000, 100, "kill", 1)])
        before = two().group("node1", 500, ["node1"], left=left)
        before.driver("fault", 1100, id="daemon-crash", daemon=CONTROLD, node="node2", begun=1000 * MS)
        self.assertEqual(self.driver(before), [(1000, 100, "kill", 1)])
        self.assertEqual(self.driver(kill("pacemaker-attrd")), [])
        for daemon in ("pacemaker-execd", "pacemaker-schedulerd"):
            with self.assertRaisesRegex(UnsupportedError, f"a kill of {daemon}"):
                reduce(kill(daemon).events)
        # not after the end of the activity
        self.assertEqual(self.driver(kill().driver("activity-end", 900)), [])

    def test_fatal_error(self) -> None:
        """A controller that gives up takes its node out of the membership."""
        gone = "Exiting pacemaker-controld | with status 100 (CRM_EX_FATAL: Fatal error occurred, will not respawn)"
        ev = two().log("node1", gone, 3000)
        self.assertEqual(self.driver(ev), [(3000, 0, "crash", 0)])
        ev.group("node2", 3400, ["node2"], left={"node1": "cpg_leave"}, name="cib")
        self.assertEqual(self.driver(ev), [(3000, 400, "crash", 0)])
        # fenced afterwards, it does not crash again, and it boots
        ev.driver("power", 9000, node="node1", state="off").driver("power", 12000, node="node1", state="on")
        self.assertEqual(self.driver(ev), [(3000, 400, "crash", 0), (12000, 0, "boot", 0)])
        ok = "Exiting pacemaker-controld | with status 0 (CRM_EX_OK: OK)"
        self.assertEqual(self.driver(two().log("node1", ok, 3000)), [])
        self.assertEqual(self.driver(two().log("node1", gone, 3000).driver("activity-end", 2000)), [])

    def test_membership_of_the_same_nodes(self) -> None:
        def formed(seq: int) -> str:
            return f"Updated cache after membership event {seq}."
        came = "Cluster node node2 is now member (was in unknown state)"
        ev = two().log("node1", "Something else", 39, func="other")
        ev.log("node1", came, 40).log("node1", formed(5), 40).log("node2", formed(5), 41)
        self.assertEqual(self.driver(ev), [])  # new to both
        ev.log("node1", formed(6), 2000).log("node2", formed(6), 2005)
        self.assertEqual(self.driver(ev), [(2000, 5, "reform", [0, 1])])
        # it is of both also if the activity ends before the second logs it
        self.assertEqual(self.driver(copy.deepcopy(ev).driver("activity-end", 2003)), [(2000, 0, "reform", [0, 1])])
        # a controller that starts later has its first membership then, which changes nothing
        later = copy.deepcopy(ev)
        later.start("node2", 60000, pid=12).log("node2", formed(6), 60100, pid=12)
        self.assertEqual(self.driver(later), [(2000, 5, "reform", [0, 1])])
        # a node that logs a change with it, and a crash since the last one
        ev.log("node1", came, 3000).log("node1", formed(7), 3001).log("node2", formed(7), 3002)
        self.assertEqual(len(self.driver(ev)), 1)
        ev.driver("power", 3500, node="node2", state="off")
        ev.log("node1", formed(8), 4000)
        self.assertEqual([o[2] for o in self.driver(ev)], ["reform", "crash"])
        # not after the end of the activity
        self.assertEqual(self.driver(ev.driver("activity-end", 1000)), [])

    def test_the_end_of_the_trace(self) -> None:
        ev = two().log("node1", "Unset DC (was node2)", 100).log("node1", "Unset DC (was node1)", 300)
        self.assertEqual(obs(ev.driver("activity-end", 200), 0), [("start",), ("dc-unset", 1)])


class CommandLine(unittest.TestCase):
    def test_main(self) -> None:
        with tempfile.TemporaryDirectory() as d:
            run = Path(d)
            (run / "events.jsonl").write_text("".join(json.dumps(e) + "\n" for e in two().events),
                                              encoding="utf-8")
            out = io.StringIO()
            with contextlib.redirect_stdout(out):
                self.assertEqual(reduce_controld.main([str(run)]), 0)
            self.assertEqual(json.loads(out.getvalue())["nodes"], 2)
            (run / "events.jsonl").write_text("", encoding="utf-8")
            err = io.StringIO()
            with contextlib.redirect_stderr(err):
                self.assertEqual(reduce_controld.main([str(run)]), 2)
            self.assertIn("reduce_controld: unsupported: no nodes", err.getvalue())
