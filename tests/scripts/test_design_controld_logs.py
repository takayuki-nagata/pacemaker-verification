# SPDX-License-Identifier: GPL-2.0-or-later
"""Tests of testbed/design_controld.py on synthetic logs: a log that has every property, and changes
of it that break one each. Its table is compared in tests/scripts/test_design_controld.py."""

from __future__ import annotations

import contextlib
import io
import json
import tempfile
import unittest
from pathlib import Path
from typing import Any

from testbed import design_controld
from testbed.design_cib import Report
from testbed.design_controld import PROPERTIES
from tests.scripts import logsite

COUNT, WIN = "do_election_count_vote", "election_win_cb"
EDIT = "Populating nodes and starting an election after cib_diff_notify event triggered by x"
STALL = ("Stalling the FSA pending further input: source=do_started cause=C data=(nil) queue=1",
         "Exiting the FSA: queue=1, fsa_actions=0x2, stalled=true")


class Log:
    """The log of the controllers, a line each 10 ms."""

    def __init__(self, node: str = "node1") -> None:
        self.node, self.t = node, 1_000_100
        self.round, self.members = 0, ["node1", "node2"]
        self.events: list[dict[str, Any]] = []

    def add(self, *msgs: str) -> Log:
        for msg in msgs:
            self.by(None, msg)
        return self

    def by(self, func: str | None, msg: str) -> Log:
        """A line of the function `func`, where others log the same."""
        self.t += 10
        self.events.append({"type": "log", "src": f"{self.node}/pacemaker-controld", "msg": msg,
                            "seq": len(self.events), "t": self.t * 1_000_000, **logsite.stamp(msg, func)})
        return self

    def wait(self, ms: int) -> Log:
        self.t += ms
        return self

    def on(self, node: str) -> Log:
        self.node = node
        return self

    def takes(self, input: str, state: str, by: str = "f", to: str = "") -> Log:
        """The controller processes an input, and goes to the state `to`."""
        self.add(f"Processing {input}: [ state={state} cause=C origin={by} ]")
        return self.add(f"State transition {state} -> {to} | input={input} cause=C origin={by}") if to else self

    def starts(self) -> Log:
        self.add("Changed active directory to /var").takes("I_STARTUP", "S_STARTING")
        for n in ("node1", "node2"):
            self.add(f"Cluster node {n} is now member (was in unknown state)",
                     f"Node {n} is now a peer | DC=<none> old=0000000 new=0x4000000")
        self.add("Updated cache after membership event 5.",
                 "Pacemaker controller successfully started and accepting connections")
        self.takes("I_PENDING", "S_STARTING", "do_started", "S_PENDING").add("Querying for a DC")
        return self.timer("Election Trigger", "I_DC_TIMEOUT")

    def timer(self, name: str, input: str, ms: int = 20000) -> Log:
        return self.add(f"Started {name} (inject {input} if pops after {ms}ms, source=24)")

    def pops(self, name: str, input: str) -> Log:
        return self.add(f"{name} just popped | input={input} time=20000ms")

    def votes(self, number: int = 1) -> Log:
        return self.add(f"Started election-DC round {number}")

    def reads(self, usec: int) -> Log:
        return self.add(f"Current CPU usage is: 0s, {usec}us")

    def calls(self) -> Log:
        """A node without a DC calls for an election."""
        self.pops("Election Trigger", "I_DC_TIMEOUT")
        return self.takes("I_DC_TIMEOUT", "S_PENDING", "crm_timer_popped", "S_ELECTION").reads(500).votes()

    def voice(self, peer: str, op: str = "no-vote", number: int = 1, why: str = "Recorded") -> Log:
        return self.add(f"Processed election-DC round {number} {op} (current round 1) from {peer} ({why})")

    def missing(self, n: int, of: int = 2) -> Log:
        return self.add(f"election-DC still waiting on {n} of {of} votes")

    def against(self, word: str, mine: int, theirs: int) -> Log:
        return self.add(f"{word}: 0.{mine:06} vs 0.{theirs:06} (usec)")

    def passes(self, why: str = "Uptime", peer: str = "node2") -> Log:
        return self.add(f"election-DC round 1 (owner node ID 2) pass: vote from {peer} ({why})")

    def loses(self, why: str = "Uptime", peer: str = "node2") -> Log:
        return self.add(f"election-DC round 1 (owner node ID 2) lost: vote from {peer} ({why})")

    def denies(self, to: str = "node2") -> Log:
        return self.add(f"Queueing CPG message 7 to {to} (827 bytes, 235 bytes payload): "
                        "<create_request_adv origin=\"send_no_vote\" t=\"crmd\"")

    def wins(self) -> Log:
        self.voice("node1", "vote").missing(1).voice("node2").add("election-DC won by local node")
        return self.leads()

    def leads(self) -> Log:
        self.takes("I_ELECTION_DC", "S_ELECTION", WIN, "S_INTEGRATION")
        self.timer("Integration Timer", "I_INTEGRATED").add(
            "Transitioner is now active", "Taking over DC status for this partition")
        return self.offers("Making join-1 offers based on membership event 5").add(
            "Received CIB diff notification: DC=true")

    def offers(self, *before: str) -> Log:
        """The DC begins a round of the join."""
        self.round += 1
        self.add(f"Starting new join round join-{self.round}", *before)
        self.add(*[f"Sending join-{self.round} offer to {n}" for n in self.members])
        return self.by("do_dc_join_offer_all", self.waiting(len(self.members)))

    def waiting(self, number: int) -> str:
        return f"Waiting on join-{self.round} requests from {number} outstanding nodes"

    def looks(self, what: str, by: str, state: str = "S_FINALIZE_JOIN") -> Log:
        """The DC checks how far the join is."""
        return self.add(f"join-{self.round}: {what} | state={state} for={by}")

    def request(self, node: str, number: int, why: str = "") -> Log:
        """The DC accepts a request, the `number`th."""
        self.takes("I_JOIN_REQUEST", "S_INTEGRATION", "route_message")
        return self.add(f"Accepting join-{self.round} request from {node} {why}| ref=r",
                        f"{number} nodes currently integrated in join-{self.round}")

    def requests(self) -> Log:
        """All nodes ask to join."""
        for i, n in enumerate(self.members):
            self.request(n, i + 1, "(with first CIB generation) " if i == 0 else "")
        return self.looks(f"Integration of {len(self.members)} peers complete", "do_dc_join_filter_offer",
                          "S_INTEGRATION")

    def finalizes(self, sync: str = "sync'ing from local CIB") -> Log:
        self.takes("I_INTEGRATED", "S_INTEGRATION", "check_join_state", "S_FINALIZE_JOIN")
        self.add(f"All cluster nodes ({len(self.members)}) responded to join offer")
        self.timer("Finalization Timer", "I_ELECTION")
        return self.add(f"Finalizing join-{self.round} for {len(self.members)} nodes ({sync})")

    def verdicts(self) -> Log:
        """The synchronization succeeds."""
        number = len(self.members)
        self.looks(f"Still waiting on {number} integrated nodes", "finalize_sync_callback")
        self.add(f"Notifying {number} nodes of join-{self.round} results")
        return self.add(*[f"Acknowledging join-{self.round} request from {n}" for n in self.members])

    def confirmation(self, node: str) -> Log:
        self.takes("I_JOIN_RESULT", "S_FINALIZE_JOIN", "route_message")
        self.add(f"Updating local node history for join-{self.round} from query result" if node == self.node
                 else f"Updating node history for {node} from join-{self.round} confirmation")
        return self.add(f"join-{self.round} node history update (via CIB call 3) for node {node} complete")

    def confirmations(self) -> Log:
        by = "join_node_state_commit_callback"
        for i, n in enumerate(self.members, 1):
            self.confirmation(n)
            left = len(self.members) - i
            self.looks(f"Still waiting on {left} finalized nodes" if left else "Complete", by)
        return self

    def finishes(self) -> Log:
        self.takes("I_FINALIZED", "S_FINALIZE_JOIN", "check_join_state", "S_POLICY_ENGINE")
        return self.add(f"All {len(self.members)} active cluster nodes are fully joined",
                        "Cancelling the transition: inactive",
                        "Ensuring DC, quorum and node attributes are up-to-date", "Updating quorum status to true")

    def joins(self) -> Log:
        """The DC's join ends."""
        return self.requests().finalizes().verdicts().confirmations().finishes()

    def confirms(self, dc: str = "node2") -> Log:
        """A node confirms the verdict that accepts it."""
        return self.add(f"Confirming join-1: sending local operation history to {dc}")

    def releases(self, state: str) -> Log:
        self.takes("I_RELEASE_DC", state, COUNT, "S_RELEASE_DC").add("Releasing the role of DC", "DC role released")
        return self.takes("I_RELEASE_SUCCESS", "S_RELEASE_DC", "do_dc_release", "S_PENDING")

    def gone(self, what: str = "peer", node: str = "node2") -> Log:
        self.members = [n for n in self.members if n != node]
        if what == "peer":
            return self.add(f"Node {node} is no longer a peer | DC={node} old=0x4000000 new=0000000")
        return self.add(f"Cluster node {node} is now lost (was member)")

    def without(self, text: str) -> Log:
        """Without the last line with this text."""
        i = max(i for i, e in enumerate(self.events) if text in e["msg"])
        del self.events[i]
        return self

    def check(self) -> Report:
        return design_controld.check(self.events)


def dc() -> Log:
    return Log().starts().calls().wins()


def member() -> Log:
    """A node that takes node2 for the DC."""
    log = Log().starts().add("Raising I_JOIN_OFFER: join-1").takes("I_JOIN_OFFER", "S_PENDING", "route_message")
    log.add("Set DC to node2 (3.19.6)", "Respond to join offer join-1 from node2", "Raising I_JOIN_RESULT: join-1")
    return log.takes("I_JOIN_RESULT", "S_PENDING", "route_message").confirms().takes(
        "I_NOT_DC", "S_PENDING", "do_cl_join_finalize_respond", "S_NOT_DC")


def end(log: Log, state: str) -> Log:
    """Something more, so that the step before is judged."""
    return log.wait(1000).takes("I_NULL", state)


class LogCase(unittest.TestCase):
    def fine(self, log: Log, *judged: str) -> Report:
        report = log.check()
        self.assertEqual({p: v for p, v in report.violations.items() if v}, {})
        for p in judged:
            self.assertGreater(report.judged[p], 0, p)
        return report

    def broken(self, log: Log, prop: str, what: str) -> None:
        violations = log.check().violations
        self.assertIn(prop, violations)
        self.assertTrue([v for v in violations[prop] if what in v], violations)


class ControldTest(LogCase):
    def test_a_dc(self) -> None:
        self.fine(end(dc().joins(), "S_POLICY_ENGINE"), "table", "entered", "role", "raised", "cpu-kept",
                  "counted", "voting", "won")

    def test_table(self) -> None:
        self.broken(end(member(), "S_IDLE"), "table", "in S_IDLE, but was in S_NOT_DC")
        self.broken(end(dc().takes("I_INTEGRATED", "S_INTEGRATION", "g", "S_IDLE"), "S_IDLE"), "table",
                    "S_INTEGRATION on I_INTEGRATED: S_IDLE")
        log = member().add("State transition S_NOT_DC -> S_ELECTION | input=I_ELECTION cause=C origin=f")
        self.broken(log, "table", "but processed I_NOT_DC in S_PENDING")
        for text in ("Taking over", "Starting new join"):
            self.broken(end(dc().without(text), "S_INTEGRATION"), "table", "I_ELECTION_DC in S_ELECTION: no")
        unrecorded = dc().joins().without("Ensuring").without("Updating quorum")
        self.broken(end(unrecorded, "S_POLICY_ENGINE"), "table", "no dc-recorded")
        self.broken(dc().add("Starting new join round join-2"), "table", "join-round on I_ELECTION_DC")
        self.broken(member().add("Releasing the role of DC"), "table", "dc-release on I_NOT_DC")
        self.broken(Log().add("Releasing the role of DC"), "table", "dc-release on no input")
        self.broken(member().timer("Election Trigger", "I_DC_TIMEOUT"), "table", "Election Trigger starts")
        # what the first line of a log follows is not known
        self.fine(Log().add("State transition S_NOT_DC -> S_ELECTION | input=I_ELECTION cause=C origin=f"))

    def test_actions_put_off(self) -> None:
        log = dc().joins().without("Ensuring").without("Updating quorum").add("Resetting the current action list")
        report = self.fine(end(log, "S_POLICY_ENGINE").add("Ensuring DC, quorum and node attributes are up-to-date",
                                                           "Updating quorum status to true"))
        self.assertEqual(report.open["table"], 1)
        # once only
        log.takes("I_JOIN_OFFER", "S_POLICY_ENGINE").add("Ensuring DC, quorum and node attributes are up-to-date")
        self.broken(log, "table", "dc-recorded on")
        log = Log().starts().calls().wins().without("Started Integration").add("Resetting the current action list")
        report = self.fine(end(log, "S_INTEGRATION").timer("Integration Timer", "I_INTEGRATED"))
        self.assertEqual(report.open["entered"], 1)
        # an input of which the properties do not say what it does
        self.fine(end(member().takes("I_STOP", "S_NOT_DC", "g", "S_STOPPING").add(
            "Releasing the role of DC", "DC role released"), "S_STOPPING"))

    def test_a_second_dc_is_asked_again(self) -> None:
        log = member().add("New DC node3 is not node2", "Querying for a DC")
        self.fine(log.timer("Election Trigger", "I_DC_TIMEOUT"))

    def test_entered(self) -> None:
        call = member().gone().add("Our peer on the DC (node2) is dead").takes(
            "I_ELECTION", "S_NOT_DC", "peer_update_callback", "S_ELECTION")
        self.broken(end(call.reads(5).votes(), "S_ELECTION"), "entered", "does not forget node2")
        self.broken(call.add("Set DC to node3 (3.19.6)"), "entered", "does not forget node2")
        self.broken(end(dc().without("Started Integration"), "S_INTEGRATION"), "entered", "without its timer")
        self.broken(dc().timer("Finalization Timer", "I_ELECTION"), "entered", "Finalization Timer starts in")
        self.broken(member().pops("Election Trigger", "I_DC_TIMEOUT"), "entered", "runs out in S_NOT_DC")
        self.broken(dc().joins().add("Integration Timer just popped in state S_POLICY_ENGINE! | "
                                     "input=I_INTEGRATED time=5ms"), "entered", "runs out in S_POLICY")
        # one that is set to 0 does not run, one that runs is not started again
        log = Log().starts().calls().wins().without("Started Integration")
        zero = "Integration Timer already running (inject I_INTEGRATED if pops after 0ms, source=0)"
        self.fine(end(log.add(zero), "S_INTEGRATION"), "entered")
        self.broken(log.pops("Integration Timer", "I_INTEGRATED"), "entered", "runs out")

    def test_recovery(self) -> None:
        gives_up = "Fast-tracking shutdown in response to errors"
        log = member().takes("I_ERROR", "S_NOT_DC", "f", "S_RECOVERY")
        self.broken(end(log, "S_RECOVERY"), "entered", "no recovers")
        self.fine(end(log.without("I_NULL").add(gives_up), "S_RECOVERY"), "entered")
        self.broken(member().add(gives_up), "entered", "recovers on I_NOT_DC")
        # also where the table does not have it
        self.broken(end(member().takes("I_FAIL", "S_NOT_DC", "f", "S_RECOVERY"), "S_RECOVERY"), "entered",
                    "no recovers")

    def test_role(self) -> None:
        self.broken(dc().add("Received CIB diff notification: DC=false"), "role", "DC=false")
        self.broken(member().add("Received CIB diff notification: DC=true"), "role", "DC=true")

    def test_raised(self) -> None:
        for given, by in design_controld.RAISED - {("I_JOIN_RESULT", "route_message")}:
            self.broken(member().takes(given, "S_NOT_DC", by), "raised", f"{given} by {by} without a cause")
        for given, by in [*design_controld.FOR_DC, ("I_JOIN_RESULT", "route_message")]:
            self.broken(member().takes(given, "S_NOT_DC", by), "raised", "in a node that is not the DC")
        self.fine(dc().takes("I_JOIN_REQUEST", "S_INTEGRATION", "route_message"))

    def test_causes(self) -> None:
        """Each cause has its input, which has to come."""
        for state, cause, given, by in (
                ("S_FINALIZE_JOIN", "Could not sync CIB from node1 in join-1: x", "I_ELECTION_DC",
                 "finalize_sync_callback"),
                ("S_INTEGRATION", "Another DC detected: node2 (op=join_offer)", "I_ELECTION", "crmd_ha_msg_filter"),
                ("S_INTEGRATION", EDIT, "I_ELECTION", "do_cib_updated"),
                ("S_INTEGRATION", "Welcomed: 1, Integrated: 0", "I_INTEGRATED", "crm_timer_popped"),
                ("S_INTEGRATION", "Welcomed: 0, Integrated: 1", "I_ELECTION", "crm_timer_popped")):
            with self.subTest(cause=cause):
                def caused(state: str = state, cause: str = cause) -> Log:
                    return (dc() if state == "S_INTEGRATION" else dc().requests().finalizes()).add(cause)

                self.fine(caused().takes(given, state, by), "raised")
                late = caused()
                for _ in range(8):
                    late.wait(3000).takes("I_NULL", state)
                self.broken(late, "raised", f"{given} by {by} does not come")
                # nothing is said of a process that ends, or whose state machine is stalled
                self.assertEqual(self.fine(caused()).open["raised"], 1)
        late = dc().add(EDIT)
        for _ in range(8):
            late.wait(3000).add(*STALL).takes("I_NULL", "S_INTEGRATION")
        self.assertEqual(self.fine(late).open["raised"], 1)
        # it comes when the state machine goes on, once
        self.assertEqual(self.fine(late.takes("I_ELECTION", "S_INTEGRATION", "do_cib_updated")).open["raised"], 1)
        self.broken(late.takes("I_ELECTION", "S_INTEGRATION", "do_cib_updated"), "raised", "without a cause")
        for cause in (EDIT, "Another DC detected: node2 (op=join_offer)"):
            self.broken(member().add(cause), "raised", "none" if "Another" in cause else "not the DC")

    def test_the_time_an_input_may_take(self) -> None:
        def after(ms: int) -> Log:
            log = dc().add(EDIT)
            for _ in range(ms // 1000):
                log.wait(990).add("Received CIB diff notification: DC=true")
            return log.wait(ms % 1000 - 10).takes("I_NULL", "S_INTEGRATION")

        self.fine(after(5000))
        self.broken(after(5001), "raised", "does not come")

    def test_messages_to_a_dc_that_was(self) -> None:
        """One that came before the release waits behind it."""
        def released() -> Log:
            return dc().against("Lose", 500, 600).loses().denies().releases("S_INTEGRATION")

        for given in ("I_JOIN_REQUEST", "I_NODE_JOIN", "I_JOIN_RESULT"):
            report = self.fine(released().takes(given, "S_PENDING", "route_message"))
            self.assertEqual(report.open["raised"], 1)
        long = released()
        for _ in range(6):
            long.wait(1000).add("Received CIB diff notification: DC=false")
        self.broken(long.takes("I_JOIN_REQUEST", "S_PENDING", "route_message"), "raised", "not the DC")
        long.without("Processing I_JOIN_REQUEST").add(*STALL)
        self.assertEqual(self.fine(long.takes("I_JOIN_REQUEST", "S_PENDING", "route_message")).open["raised"], 1)

    def test_a_dc_that_leaves_a_node_that_minds_none(self) -> None:
        stops = member().takes("I_STOP", "S_NOT_DC", "g", "S_STOPPING").add(*STALL)
        self.fine(end(stops.gone(), "S_STOPPING"))
        self.fine(end(member().add("Lost connection to the CIB manager, shutting down").gone(), "S_NOT_DC"))
        self.fine(end(dc().add("Set DC to node1 (3.19.6)").gone(node="node1"), "S_INTEGRATION"))
        # one that comes, and one that never was in the group
        self.fine(end(member().add("Node node2 is now a peer | DC=node2 old=0000000 new=0x4000000"), "S_NOT_DC"))
        self.assertEqual(self.fine(member().gone()).open["raised"], 1)  # the process ends

    def test_what_a_process_that_ends_leaves(self) -> None:
        def leaves(log: Log, **left: int) -> None:
            found = {p: n for p, n in self.fine(log).open.items() if n and p != "cpu-kept"}
            self.assertEqual(found, left)

        leaves(member(), verdict=1)  # whether the DC, whose log is not there, sent it
        leaves(dc())
        lost = member().reads(300).against("Lose", 300, 500).loses()
        leaves(lost, counted=1, reaction=1, verdict=1)
        leaves(lost.denies(), reaction=2, verdict=1)  # the input, and to forget the DC
        electing = Log().starts().calls()
        leaves(electing)
        leaves(electing.voice("node1", "vote"), won=1)
        leaves(electing.missing(1))
        leaves(member().gone(), raised=1, verdict=1)
        leaves(dc().joins().without("Ensuring").without("Updating quorum"), table=1)
        leaves(dc().without("Started Integration"), entered=1)

    def test_a_stall_puts_actions_off(self) -> None:
        log = dc().joins().without("Ensuring").without("Updating quorum").add(*STALL)
        self.assertEqual(self.fine(end(log, "S_POLICY_ENGINE")).open["table"], 1)

    def test_a_timer_that_was_stopped(self) -> None:
        log = Log().starts().pops("Election Trigger", "I_DC_TIMEOUT")
        self.broken(log.pops("Election Trigger", "I_DC_TIMEOUT"), "entered", "runs out")
        # an offer stops that of a node without a DC
        log = Log().starts().add("Raising I_JOIN_OFFER: join-1").takes("I_JOIN_OFFER", "S_PENDING", "route_message")
        self.broken(log.pops("Election Trigger", "I_DC_TIMEOUT"), "entered", "runs out")

    def test_the_timer_of_the_election(self) -> None:
        timeout = "election-DC timed out, declaring local node as winner"
        self.broken(Log().starts().calls().voice("node1", "vote").missing(1).voice("node2").add(
            "election-DC won by local node", timeout), "won", "was stopped")
        passed = Log().starts().calls().against("Win", 500, 400).passes()
        self.broken(passed.add(timeout), "won", "was stopped")
        lost = Log().starts().calls().against("Lose", 500, 600).loses().denies()
        self.broken(lost.add(timeout), "won", "was stopped")
        # leaving the election stops it, but the way out of the role of the DC does not
        gone = Log().starts().calls().takes("I_ERROR", "S_ELECTION", "f", "S_RECOVERY")
        self.broken(gone.add(timeout), "won", "was stopped")
        self.fine(Log().starts().calls().takes("I_NULL", "S_ELECTION").add(timeout).leads(), "won")
        log = dc().requests().finalizes().add("Could not sync CIB from node1 in join-1: x")
        log.against("Lose", 500, 600).loses().denies()
        log.takes("I_RELEASE_DC", "S_FINALIZE_JOIN", COUNT, "S_RELEASE_DC").add("Releasing the role of DC",
                                                                             "DC role released")
        log.takes("I_ELECTION_DC", "S_RELEASE_DC", "finalize_sync_callback").votes(2)
        self.fine(log.takes("I_RELEASE_SUCCESS", "S_RELEASE_DC", "do_dc_release", "S_PENDING").add(timeout), "won")

    def test_a_superseded_message_after_a_loss(self) -> None:
        """The DC is told of its loss again before it gives up the role."""
        log = dc().against("Lose", 500, 600).loses().denies()
        log.takes("I_RELEASE_DC", "S_INTEGRATION", COUNT, "S_RELEASE_DC").add("Releasing the role of DC",
                                                                             "DC role released")
        log.takes("I_RELEASE_DC", "S_RELEASE_DC", COUNT).add("Releasing the role of DC", "DC role released")
        self.assertEqual(self.fine(log).open["reaction"], 1)

    def test_a_node_that_is_no_member(self) -> None:
        """It does not vote."""
        def out() -> Log:
            log = member().gone("node", "node1").gone("node").add("Our DC node (node2) left the cluster")
            return log.takes("I_ELECTION", "S_NOT_DC", "reap_dead_nodes", "S_ELECTION").add("Unset DC (was node2)")

        self.fine(end(out(), "S_ELECTION"), "table")
        self.broken(out().reads(5).votes(), "voting", "a member: False")

    def test_the_reasons_not_to_compare(self) -> None:
        out = "We are not part of the cluster"
        starting = Log().add("Changed active directory to /var").takes("I_STARTUP", "S_STARTING").reads(700)
        for log, due in ((member().loses("Not eligible"), "one that counts"), (member().loses(out), "one that counts"),
                         (member().voice("node2", why="Peer is not part of our cluster"), "one that counts"),
                         (starting.against("Win", 700, 500).passes(), "Not eligible"),
                         (member().gone(node="node1").reads(3).against("Lose", 3, 5).loses(), out),
                         (member().gone().reads(3).against("Lose", 3, 5).loses(), "Peer is not part")):
            self.broken(log, "counted", due)

    def test_finalization_timer(self) -> None:
        log = dc().requests().finalizes().pops("Finalization Timer", "I_ELECTION")
        log.takes("I_ELECTION", "S_FINALIZE_JOIN", "crm_timer_popped", "S_ELECTION").votes(2)
        self.fine(end(log, "S_ELECTION"), "raised")

    def test_a_dc_that_waits_for_a_dc(self) -> None:
        log = dc().add("Not updating DC to node2 (3.19.6): we are also a DC", "Querying for a DC")
        log.timer("Election Trigger", "I_DC_TIMEOUT")
        self.fine(log.takes("I_ELECTION", "S_INTEGRATION", "do_timer_control"), "raised")

    def test_the_dc_leaves(self) -> None:
        self.fine(member().gone().add("Our peer on the DC (node2) is dead").takes(
            "I_ELECTION", "S_NOT_DC", "peer_update_callback", "S_ELECTION").add("Unset DC (was node2)"), "raised")
        for died in ("Our peer on the DC (node2) is dead", "Our DC node (node2) left the cluster"):
            self.broken(member().add(died.replace("2", "3")), "raised", "node3")
            self.broken(dc().add(died), "raised", "node2")
        self.fine(member().gone("node").add("Our DC node (node2) left the cluster").takes(
            "I_ELECTION", "S_NOT_DC", "reap_dead_nodes", "S_ELECTION").add("Unset DC (was node2)"), "raised")
        self.broken(end(member().gone(), "S_NOT_DC"), "raised", "no election is called")
        self.fine(member().gone(node="node3"))

    def test_a_vote_that_wins(self) -> None:
        log = Log().starts().reads(700).against("Win", 700, 500).passes()
        log.takes("I_ELECTION", "S_PENDING", COUNT, "S_ELECTION").votes()
        self.fine(end(log, "S_ELECTION"), "preferred", "counted", "reaction", "cpu-kept", "voting")
        log = Log().starts().reads(700).against("Win", 700, 500).passes()
        self.broken(log.takes("I_PENDING", "S_PENDING", COUNT), "reaction", "last election: start")
        # a member that did not take part in an election since its start calls for one by any message
        log = Log().starts().gone().voice("node2", why="Peer is not part of our cluster")
        self.fine(log.takes("I_ELECTION", "S_PENDING", COUNT, "S_ELECTION"), "reaction")

    def test_a_vote_that_loses(self) -> None:
        log = member().reads(300).against("Lose", 300, 500).loses().denies().add("Unset DC (was node2)")
        log.takes("I_PENDING", "S_NOT_DC", COUNT, "S_PENDING").timer("Election Trigger", "I_DC_TIMEOUT")
        self.fine(end(log, "S_PENDING"), "preferred", "counted", "reaction")
        lost = member().reads(300).against("Lose", 300, 500).loses()
        self.broken(end(lost, "S_NOT_DC"), "counted", "no no-vote to node2")
        self.broken(end(lost.without("I_NULL").denies(), "S_NOT_DC"), "reaction", "does not forget node2")
        self.broken(lost.denies(), "counted", "due to None")
        self.broken(member().reads(300).against("Lose", 300, 500).loses().denies("node3"), "counted", "to node3")
        log = dc().against("Lose", 500, 600).loses().denies().releases("S_INTEGRATION")
        self.fine(log.timer("Election Trigger", "I_DC_TIMEOUT").without("Started"), "reaction", "table")
        log = dc().against("Lose", 500, 600).loses().denies()
        self.broken(log.takes("I_PENDING", "S_INTEGRATION", COUNT), "reaction", "I_PENDING")
        # one that starts only loses
        log = Log().add("Changed active directory to /var").takes("I_STARTUP", "S_STARTING")
        self.assertEqual(self.fine(log.loses("Not eligible").denies(), "counted").open["reaction"], 0)

    def test_messages_that_do_not_count(self) -> None:
        log = member().gone(node="node1").loses("We are not part of the cluster").denies().add("Unset DC (was node2)")
        log.takes("I_PENDING", "S_NOT_DC", COUNT, "S_PENDING").timer("Election Trigger", "I_DC_TIMEOUT")
        ignored = "Not counting election-DC round 1 no-vote from node2 because no election in progress"
        self.fine(log.add(ignored).takes("I_PENDING", "S_PENDING", COUNT).timer("Election Trigger", "I_DC_TIMEOUT"),
                  "counted", "reaction")
        # a superseded message is not logged
        self.assertEqual(self.fine(log.takes("I_PENDING", "S_PENDING", COUNT)).open["reaction"], 1)
        self.broken(Log().starts().calls().add(ignored), "counted", "ignores a voice")
        log = member().reads(3).against("Lose", 3, 5).loses().denies()
        log.add("Unset DC (was node2)", "Set DC to node3 (3)", ignored)
        self.broken(end(log, "S_NOT_DC"), "reaction", "forget node3")

    def test_preferred(self) -> None:
        self.broken(member().reads(700).against("Lose", 700, 500), "preferred", "against")
        self.broken(member().reads(700).against("Win", 700, 500).loses(), "preferred", "loses by Uptime")
        self.broken(member().reads(300).against("Lose", 300, 500).passes(), "preferred", "passes by Uptime")
        self.broken(member().reads(300).passes(), "preferred", "did not compare")
        self.fine(member().reads(300).passes("Host name"), "preferred")
        self.broken(member().reads(300).loses("Host name"), "preferred", "loses by Host name")
        self.broken(member().reads(300).passes("Host name", "NODE0"), "preferred", "passes by Host name")
        self.assertEqual(self.fine(member().reads(700).against("Win", 700, 500).passes("Version")).open["preferred"], 1)
        self.fine(member().add("Current CPU usage is: 3s, 4us", "Win: 3 vs 2 (seconds)").passes(), "preferred")

    def test_dampening(self) -> None:
        damped = ("Ignoring election-DC round 1 (owner node ID 2) pass vs node2 because we lost less than 2s ago "
                  "at 01:02:03")

        def lost(ms: int) -> Log:
            log = member().reads(500).against("Lose", 500, 600).loses().denies().add("Unset DC (was node2)")
            log.wait(ms)
            return (log.reads(500) if ms > 2900 else log).against("Win", 500, 400)

        self.fine(lost(100).add(damped).loses().denies(), "counted", "preferred")
        self.broken(lost(100).loses(), "preferred", "loses by Uptime")
        self.broken(lost(100).passes(), "counted", "soon after a loss")
        self.fine(lost(3500).passes(), "counted")
        self.broken(lost(3500).add(damped), "counted", "long ago")
        # the DC that it knew left meanwhile
        log = member().reads(500).against("Lose", 500, 600).loses().denies().add("Unset DC (was node2)")
        log.add("Set DC to node3 (3.19.6)").gone("node", "node3").against("Win", 500, 400)
        self.fine(log.passes(), "counted")

    def test_cpu_kept(self) -> None:
        self.broken(member().votes(), "cpu-kept", "never read")
        def again(ms: int) -> Log:
            return Log().starts().calls().wait(ms).takes("I_ELECTION", "S_ELECTION")

        self.broken(again(5000).votes(2), "cpu-kept", "kept")
        self.broken(again(0).reads(900).votes(2), "cpu-kept", "read")
        self.fine(again(0).votes(2), "cpu-kept")
        self.fine(again(5000).reads(900).votes(2), "cpu-kept")
        # a vote of another version uses the time too, without a line when the times are equal
        log = Log().starts().calls().wait(1500).passes("Version").wait(1500)
        self.fine(log.takes("I_ELECTION", "S_ELECTION").votes(2), "cpu-kept")
        self.broken(member().reads(300).against("Lose", 301, 500), "cpu-kept", "compares (0, 301)")

    def test_the_time_in_a_vote(self) -> None:
        def two(theirs: int) -> Log:
            log = Log().on("node2").starts().calls().on("node1").starts()
            return log.reads(300).against("Lose", 300, theirs).loses().denies()

        self.fine(two(500), "cpu-kept")
        self.broken(two(501), "cpu-kept", "in vote 1 of node2, which had read (0, 500)")
        self.assertEqual(self.fine(member().reads(3).against("Lose", 3, 5).loses().denies()).open["cpu-kept"], 1)

    def test_recorded(self) -> None:
        self.broken(Log().starts().calls().voice("node2", number=2), "counted", "records no-vote 2")
        self.broken(Log().starts().calls().voice("node2", "vote"), "counted", "records vote 1 of node2")
        self.broken(member().voice("node2"), "counted", "start in")

    def test_voting(self) -> None:
        self.broken(end(Log().starts().calls().without("Started election-DC"), "S_ELECTION"), "voting",
                    "no vote-started")
        self.broken(dc().votes(2), "voting", "vote-started on I_ELECTION_DC")
        log = Log().add("Changed active directory to /var").takes("I_STARTUP", "S_STARTING").reads(5).votes()
        self.broken(log, "voting", "votes in S_STARTING")
        self.broken(member().takes("I_PENDING", "S_NOT_DC", "do_election_vote"), "voting", "not due")

    def test_not_voting(self) -> None:
        def error(state: str = "S_RECOVERY") -> Log:
            log = dc().takes("I_ERROR", "S_INTEGRATION", "f", "S_RECOVERY")
            log.add("Fast-tracking shutdown in response to errors", "Releasing the role of DC")
            return log.add(f"Not voting in election, we're in state {state}", "DC role released")

        self.fine(error().takes("I_PENDING", "S_RECOVERY", "do_election_vote"), "voting", "entered")
        self.broken(error("S_IDLE"), "voting", "does not vote in S_IDLE")
        self.broken(error().takes("I_RELEASE_DC", "S_RECOVERY", "do_election_vote"), "voting", "not due")

    def test_won(self) -> None:
        def electing() -> Log:
            return Log().starts().calls().voice("node1", "vote")

        self.broken(electing().add("election-DC won by local node"), "won", "won in S_ELECTION")
        self.broken(electing().missing(1, 3), "won", "1 of 3")
        self.broken(end(electing(), "S_ELECTION"), "won", "does not count")
        self.broken(electing().voice("node2").missing(0), "won", "0 of 2")
        idle = "Ignoring election check because we are not in an election"
        self.broken(electing().add(idle), "won", "in its election")
        self.fine(member().add(idle), "won")
        timeout = "election-DC timed out, declaring local node as winner"
        self.fine(electing().missing(1).add(timeout).leads(), "won")
        self.broken(member().add(timeout), "won", "was stopped")
        # one that left is not missed
        self.fine(electing().missing(1).gone("node").add("election-DC won by local node").leads(), "won")
        self.fine(electing().missing(1).voice("node2").add("election-DC won by local node").leads(), "won")

    def test_stopped(self) -> None:
        stall = "Stalling the FSA pending further input: source=do_started cause=C data=(nil) queue=0"
        self.fine(member().add(stall, "Exiting the FSA: queue=0, fsa_actions=0x2, stalled=true"), "stopped")
        self.broken(end(member().add(stall), "S_NOT_DC"), "stopped", "goes on after a stall")
        nothing = "Exiting the FSA: queue=0, fsa_actions=0x0, stalled=true"
        self.broken(member().add(stall, nothing), "stopped", "queue 0")
        self.broken(member().add("Exiting the FSA: queue=1, fsa_actions=0x2, stalled=true"), "stopped", "queue 1")

    def test_a_new_process_begins_anew(self) -> None:
        self.fine(dc().starts().add("Received CIB diff notification: DC=false"), "role")

    def test_command_line(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            for name, log in (("good", dc()), ("bad", member().add("Received CIB diff notification: DC=true"))):
                (Path(tmp) / name).mkdir()
                log.events.append({"type": "log", "src": "node1/pacemaker-based", "seq": 9999, "t": 0, "msg": "x"})
                text = "".join(json.dumps(e) + "\n" for e in log.events)
                (Path(tmp) / name / "events.jsonl").write_text(text, encoding="utf-8")
            for runs, rc in ((["good"], 0), (["good", "bad"], 1)):
                out = io.StringIO()
                with contextlib.redirect_stdout(out):
                    self.assertEqual(design_controld.main([f"{tmp}/{r}" for r in runs]), rc)
                self.assertEqual(tuple(json.loads(out.getvalue())), PROPERTIES)


if __name__ == "__main__":
    unittest.main()
