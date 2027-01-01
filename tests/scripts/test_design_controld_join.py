# SPDX-License-Identifier: GPL-2.0-or-later
"""Tests of the part of testbed/design_controld.py that checks the join (design_controld_join.py), on
the synthetic logs of tests/scripts/test_design_controld_logs.py."""

from __future__ import annotations

import unittest

from testbed.design_controld_join import PROPERTIES
from tests.scripts.test_design_controld_logs import WIN, Log, LogCase, dc, end, member

SYNC, FILTER, COMMIT = "finalize_sync_callback", "do_dc_join_filter_offer", "join_node_state_commit_callback"
NODE3 = ("Cluster node node3 is now member (was in unknown state)",
         "Node node3 is now a peer | DC=node1 old=0000000 new=0x4000000")
HALT = ("Stalling the FSA pending further input: source=do_te_invoke cause=C data=(nil) queue=0",
        "Exiting the FSA: queue=0, fsa_actions=0x2, stalled=true")


def finalizing() -> Log:
    return dc().requests().finalizes()


def idle(log: Log | None = None) -> Log:
    """The DC after a join, with a transition that is done."""
    log = (dc().joins() if log is None else log).takes("I_PE_SUCCESS", "S_POLICY_ENGINE", "g", "S_TRANSITION_ENGINE")
    log.add("Processing graph 1 (ref=r) derived from f", "Transition 1 is now complete")
    return log.takes("I_TE_SUCCESS", "S_TRANSITION_ENGINE", "g", "S_IDLE")


def appears(log: Log, state: str = "S_IDLE") -> Log:
    """The DC minds a node that appeared."""
    log.add(*NODE3, "Updated cache after membership event 6.")
    return log.takes("I_NODE_JOIN", state, "peer_update_callback", "S_INTEGRATION").timer(
        "Integration Timer", "I_INTEGRATED")


def offered(log: Log) -> Log:
    """The offers to a node that appeared, the others having joined."""
    return log.add("Making join-1 offers to any unconfirmed nodes because an unknown node joined",
                   "Not making join-1 offer to already known node node1 (confirmed)",
                   "Making join-1 offers based on membership event 6", "Sending join-1 offer to node3",
                   "Not making join-1 offer to already known node node2 (confirmed)")


class JoinTest(LogCase):
    def test_a_join(self) -> None:
        report = self.fine(end(dc().joins(), "S_POLICY_ENGINE"), "phase", "offered", "judged", "join-check",
                           "join-count", "finalizing", "waiting", "synced", "dc-written")
        self.assertEqual({p: report.open[p] for p in PROPERTIES if report.open[p]}, {})
        self.fine(member(), "from-dc", "offer-answered", "verdict")

    def test_phases(self) -> None:
        for phase, ok in (("welcomed", False), ("integrated", True), ("none", False)):
            log = dc().request("node1", 1, "(with first CIB generation) ").add(f"join-1: node1={phase}")
            if ok:
                self.fine(log)
            else:
                self.broken(log, "phase", f"node1 is {phase}")
        # one that left is forgotten, now or later
        for phase in ("welcomed", "none"):
            self.fine(dc().gone().add(f"join-1: node2={phase}"))
        self.broken(dc().gone().add("join-1: node2=none", "join-1: node2=welcomed"), "phase", "node2 is welcomed")
        self.broken(dc().request("node1", 2, "(with first CIB generation) "), "phase", "2 integrated")
        self.broken(finalizing().verdicts().confirmation("node2").confirmation("node2"), "phase", "takes the conf")

    def test_a_node_that_is_forgotten(self) -> None:
        for what in ("peer", "node"):
            self.fine(dc().gone(what).add("join-1: node2=none"))
        fenced = "Peer node2 was{} terminated (reboot) by node1 on behalf of x@node1: OK | event=e"
        recorded = ("Updating node state for node2 after fencing (call 9)",
                    "Deleting all state for node node2 (via CIB call 10) | xpath=//x",
                    "External fencing operation from x fenced node2")
        self.fine(dc().add(fenced.format(""), *recorded, "join-1: node2=none"))
        self.broken(dc().add(fenced.format(" not"), "join-1: node2=none"), "phase", "node2 is none")
        # so too as the membership changes, if it is not active any more
        self.broken(dc().add("Updated cache after membership event 6.", "join-1: node2=none"), "phase", "node2 is none")
        # an inactive node that asked has no phase, but one that is only passed over keeps its own
        asks = idle(dc().joins()).gone().add("join-1: node2=confirmed")
        asks.takes("I_JOIN_REQUEST", "S_IDLE", "route_message", "S_INTEGRATION").timer(
            "Integration Timer", "I_INTEGRATED").add("Not making join-1 offer to inactive node node2")
        self.broken(asks.add("join-1: node2=confirmed"), "phase", "node2 is confirmed")
        over = idle(dc().joins()).gone().add("join-1: node2=confirmed")
        over.takes("I_NODE_JOIN", "S_IDLE", "peer_update_callback", "S_INTEGRATION").timer(
            "Integration Timer", "I_INTEGRATED")
        over.add("Making join-1 offers to any unconfirmed nodes because an unknown node joined",
                 "Not making join-1 offer to inactive node node2", "join-1: node2=confirmed")
        self.assertNotIn("phase", {p for p, v in over.check().violations.items() if v})

    def test_the_count_of_the_answers(self) -> None:
        self.broken(end(finalizing().without("All cluster nodes"), "S_FINALIZE_JOIN"), "phase", "does not count")
        log = dc().pops("Integration Timer", "I_INTEGRATED").add("Welcomed: 2, Integrated: 0")
        log.takes("I_INTEGRATED", "S_INTEGRATION", "crm_timer_popped", "S_FINALIZE_JOIN").add(
            "2 cluster nodes failed to respond to join offer").timer("Finalization Timer", "I_ELECTION")
        self.fine(end(log.by("do_dc_join_finalize", log.waiting(2) + " before finalizing join"), "S_FINALIZE_JOIN"),
                  "finalizing")
        self.broken(finalizing().without("Finalizing").add(log.waiting(2) + " before finalizing join"),
                    "finalizing", "2 welcomed")
        self.broken(finalizing().without("Finalizing").add(log.waiting(0) + " before finalizing join"),
                    "finalizing", "waits for nobody")

    def test_who_gets_an_offer(self) -> None:
        self.broken(dc().without("Sending join-1 offer to node2"), "offered", "offers (all)")
        self.broken(dc().without("Waiting on join-1"), "offered", "does not count the offers")
        self.broken(Log().starts().calls().wins().add("Starting new join round join-3"), "offered", "round 3 after 1")
        self.broken(dc().add("Sending join-1 offer to node3"), "offered", "an offer to node3")
        self.broken(dc().add("Not making join-1 offer to inactive node node2"), "offered", "node2, which is active")
        self.broken(dc().add("Not making join-1 offer to already known node node2 (welcomed)"), "offered", "welcomed")
        self.broken(dc().add("join-2: node1=welcomed"), "offered", "join-phase for 2 in 1")

    def test_a_node_that_appeared(self) -> None:
        self.fine(end(offered(appears(idle())), "S_INTEGRATION"), "offered", "join-check")
        self.broken(end(appears(idle()), "S_INTEGRATION"), "offered", "no offerOne")
        self.broken(end(offered(appears(idle())).without("node node2 (confirmed)"), "S_INTEGRATION"), "offered",
                    "offers (appeared)")
        log = offered(appears(idle())).without("node node2 (confirmed)").add("Sending join-1 offer to node2")
        self.broken(log, "offered", "an offer to node2 (appeared)")
        self.broken(offered(appears(idle())).without("based on membership event 6"), "join-check", "does not mind")
        self.broken(offered(appears(idle()).add("Updated cache after membership event 7.")), "join-check",
                    "offers for 6, but the membership is 7")

    def test_a_node_that_asks(self) -> None:
        def asked(*to: str) -> Log:
            log = idle().takes("I_NODE_JOIN", "S_IDLE", "route_message", "S_INTEGRATION").timer(
                "Integration Timer", "I_INTEGRATED")
            log.add(*[f"Sending join-1 offer to {n}" for n in to])
            return end(log.by("do_dc_join_offer_one", log.waiting(len(to))), "S_INTEGRATION")

        self.fine(asked("node2", "node1"), "offered")
        self.fine(asked("node1"), "offered")
        self.broken(asked("node2"), "offered", "offers (asked)")
        gone = idle(dc().joins().gone())
        gone.takes("I_JOIN_REQUEST", "S_IDLE", "route_message", "S_INTEGRATION").timer(
            "Integration Timer", "I_INTEGRATED").add("Not making join-1 offer to inactive node node2",
                                                     "Sending join-1 offer to node1")
        self.fine(end(gone.by("do_dc_join_offer_one", gone.waiting(1)).add("join-1: node2=none"), "S_INTEGRATION"))

    def test_which_requests_are_accepted(self) -> None:
        def request(*msgs: str) -> Log:
            return dc().takes("I_JOIN_REQUEST", "S_INTEGRATION", "route_message").add(*msgs)

        none = "0 nodes currently integrated in join-1"
        other = request("Ignoring join-3 request from node2 because we are on join-1")
        self.fine(end(other, "S_INTEGRATION"), "judged")
        self.broken(request("Ignoring join-1 request from node2 because we are on join-1"), "judged", "ignores")
        self.broken(end(request(), "S_INTEGRATION"), "judged", "no takeRequest")
        self.broken(dc().request("node3", 1), "judged", "accepts node3")
        self.broken(request("Accepting join-2 request from node2 | ref=r"), "judged", "for 2 in 1")
        self.broken(request("Rejecting join-1 request from inactive node node2 | ref=r", none), "judged", "as inactive")
        self.broken(end(dc().request("node2", 1).without("currently"), "S_INTEGRATION"), "join-check", "does not count")
        for why in ("Rejecting invalid join-1 request from node node2 missing CIB generation | ref=r",
                    "Rejecting join-1 request from node node2 because feature set 1 is incompatible with ours (3) "
                    "| ref=r",
                    "Rejecting join-1 request from node2 (with first CIB generation) due to unknown schema version x "
                    "| ref=r"):
            self.fine(end(request(why, none).add("join-1: node2=nack"), "S_INTEGRATION"), "judged")
        gone = dc().gone().takes("I_JOIN_REQUEST", "S_INTEGRATION", "route_message")
        self.fine(end(gone.add("Rejecting join-1 request from inactive node node2 | ref=r", none), "S_INTEGRATION"))
        self.broken(dc().gone().request("node2", 1), "judged", "accepts node2")

    def test_a_node_whose_cib_could_not_be_had(self) -> None:
        def again(error: str) -> Log:
            log = dc().request("node2", 1, "(with first CIB generation) ").request("node1", 2)
            log.looks("Integration of 2 peers complete", FILTER, "S_INTEGRATION")
            log.finalizes("sync'ing CIB from node2").add(f"Could not sync CIB from node2 in join-1: {error}")
            log.takes("I_ELECTION_DC", "S_FINALIZE_JOIN", SYNC, "S_INTEGRATION").timer(
                "Integration Timer", "I_INTEGRATED").votes(2)
            return log.offers().takes("I_JOIN_REQUEST", "S_INTEGRATION", "route_message")

        accepts = ("Accepting join-2 request from node2 | ref=r", "1 nodes currently integrated in join-2")
        rejects = ("Rejecting join-2 request from node node2 because we failed to sync its CIB in join-1 | ref=r",
                   "0 nodes currently integrated in join-2")
        old = "Update was older than existing configuration"
        self.fine(end(again(old).add(*accepts), "S_INTEGRATION"), "judged", "synced")
        self.broken(again(old).add(*rejects), "judged", "as failed")
        self.fine(end(again("x").add(*rejects), "S_INTEGRATION"), "judged", "synced")
        self.broken(again("x").add(*accepts), "judged", "accepts node2")
        # it is forgotten as the node leaves, but not later
        for what, now in (("peer", NODE3[1]), ("node", NODE3[0])):
            back = again("x").gone(what).add(now.replace("node3", "node2"))
            self.broken(back.add(*rejects), "judged", "as failed")
        out = dc().request("node2", 1, "(with first CIB generation) ").request("node1", 2)
        out.looks("Integration of 2 peers complete", FILTER, "S_INTEGRATION")
        out.finalizes("sync'ing CIB from node2").gone()
        out.add("Could not sync CIB from node2 in join-1: x", "Updated cache after membership event 6.")
        out.takes("I_ELECTION_DC", "S_FINALIZE_JOIN", SYNC, "S_INTEGRATION").timer(
            "Integration Timer", "I_INTEGRATED").votes(2).offers("Making join-2 offers based on membership event 6")
        out.add(NODE3[1].replace("node3", "node2")).takes("I_JOIN_REQUEST", "S_INTEGRATION", "route_message")
        self.fine(end(out.add(*rejects), "S_INTEGRATION"), "judged")

    def test_the_check_of_the_join(self) -> None:
        self.broken(end(dc().requests().without("Integration of"), "S_INTEGRATION"), "join-check", "no check by")
        self.broken(dc().request("node1", 1).looks("Integration of 1 peers complete", FILTER, "S_INTEGRATION"),
                    "join-check", "none ('welcomed',)")
        self.broken(dc().request("node1", 1).looks("Complete", FILTER, "S_INTEGRATION"), "join-check",
                    "S_INTEGRATION in S_INTEGRATION")
        self.broken(finalizing().looks("Delaying finalization until we have CIB", "g"), "join-check", "that it has")
        self.broken(finalizing().verdicts().looks("Complete", COMMIT), "join-check", "none ('welcomed', 'int")
        self.broken(finalizing().verdicts().looks("Still waiting on 2 integrated nodes", COMMIT), "join-check",
                    "2 integrated")
        self.broken(finalizing().verdicts().confirmation("node2").looks("Still waiting on 1 finalized node", "g"),
                    "join-check", "a check by g")
        # nothing is told in the first phase, and nothing is checked in other states
        self.fine(end(dc().request("node1", 1), "S_INTEGRATION"), "join-check")
        self.fine(end(idle().add("join-1 node history update (via CIB call 3) for node node2 complete"), "S_IDLE"))
        # the best CIB is not its own
        log = dc().request("node2", 1, "(with first CIB generation) ").request("node1", 2)
        log.looks("Integration of 2 peers complete", FILTER, "S_INTEGRATION").finalizes("sync'ing CIB from node2")
        self.fine(log.looks("Delaying finalization until we have CIB", "g"), "join-check")
        self.fine(log.without("Delaying").verdicts())
        self.broken(finalizing().without("Finalizing").add("Finalizing join-1 for 2 nodes (sync'ing CIB from node2)"),
                    "join-check", "the best CIB is of node1")

    def test_a_new_membership(self) -> None:
        changed = "Membership changed from 5 to 6 | highest=0"

        def moved(what: str = changed, by: str = FILTER) -> Log:
            log = dc().add("Updated cache after membership event 6.").request("node1", 1)
            return log.add(f"join-1: {what} state=S_INTEGRATION for={by}")

        self.fine(moved().takes("I_NODE_JOIN", "S_INTEGRATION", "check_join_state"), "join-check")
        self.broken(end(moved().without("join-1: Membership"), "S_INTEGRATION"), "join-check", "no check by")
        self.broken(moved("Membership changed from 4 to 6 | highest=0"), "join-check", "4 to 6")
        # reported once
        self.assertEqual(self.fine(moved()).open["join-check"], 1)
        again = moved().request("node2", 2).add(f"join-1: {changed[:-1]}6 state=S_INTEGRATION for={FILTER}")
        self.assertEqual(self.fine(again).open["join-check"], 1)
        self.broken(dc().add(f"join-1: {changed} state=S_INTEGRATION for=g"), "join-check", "but 5 to 5")

    def test_the_last_look(self) -> None:
        rest = ("Cancelling the transition: inactive", "Ensuring DC, quorum and node attributes are up-to-date",
                "Updating quorum status to true")

        def looks(*what: str) -> Log:
            log = finalizing().verdicts().confirmations().takes(
                "I_FINALIZED", "S_FINALIZE_JOIN", "check_join_state", "S_POLICY_ENGINE").add(*what)
            return log.add(*rest)

        self.broken(end(looks(), "S_POLICY_ENGINE"), "join-count", "does not look at the join")
        self.broken(looks("Sole active cluster node is fully joined"), "join-count", "1 active, but 2")
        self.broken(looks("1 cluster node failed to confirm join"), "join-count", "1 finalized")
        self.broken(looks("Only 1 of 2 active cluster nodes fully joined (0 did not respond to offer)"), "join-count",
                    "1 confirmed")
        self.broken(looks("New join needed because membership changed (5 -> 6)"), "join-count", "new offers")
        self.broken(dc().add("All 2 active cluster nodes are fully joined"), "join-count", "looks at the join")
        more = "New election needed because more nodes confirmed join than are in membership (2 > 1)"
        self.broken(looks(more), "join-count", "1 active, but 2")
        self.broken(looks(more.replace("> 1", "> 2")), "join-count", "an election without a cause")
        # the membership changed, but nobody is missing
        same = finalizing().verdicts().confirmations().add("Updated cache after membership event 6.")
        same.takes("I_FINALIZED", "S_FINALIZE_JOIN", "check_join_state", "S_POLICY_ENGINE").add(
            "New join needed because membership changed (5 -> 6)")
        self.broken(same, "join-count", "new offers")

        def left(*what: str) -> Log:
            log = finalizing().verdicts().confirmations().gone(node="node2")
            return log.takes("I_FINALIZED", "S_FINALIZE_JOIN", "check_join_state", "S_POLICY_ENGINE").add(*what, *rest)

        self.fine(left(more).takes("I_ELECTION", "S_POLICY_ENGINE", "check_join_counts"), "join-count")
        joined = appears(finalizing().verdicts().confirmations(), "S_FINALIZE_JOIN").without("Started Integ")
        del joined.events[-2:]  # it is not minded yet
        joined.takes("I_FINALIZED", "S_FINALIZE_JOIN", "check_join_state", "S_POLICY_ENGINE")
        fewer = "Only 2 of 3 active cluster nodes fully joined (0 did not respond to offer)"
        self.fine(joined.add("New join needed because membership changed (5 -> 6)", *rest).takes(
            "I_NODE_JOIN", "S_POLICY_ENGINE", "check_join_counts"), "join-count")
        self.broken(joined.without("New join").without("Processing I_NODE_JOIN").add(fewer), "join-count",
                    "goes on without a cause")
        # somebody is missing, but the membership is the same
        few = finalizing().verdicts().confirmations().add(*NODE3)
        few.takes("I_FINALIZED", "S_FINALIZE_JOIN", "check_join_state", "S_POLICY_ENGINE")
        self.fine(few.add(fewer, *rest), "join-count")
        self.broken(few.without("Only 2 of 3").add("New join needed because membership changed (5 -> 5)"),
                    "join-count", "new offers")

    def test_finalizing(self) -> None:
        self.broken(end(finalizing().without("Finalizing join"), "S_FINALIZE_JOIN"), "finalizing", "no finalize")
        for instead, what in (("Finalizing join-1 for 1 nodes (sync'ing from local CIB)", "1 integrated"),
                              ("Finalization not needed for join-1 at the current time", "none ('welcomed'")):
            self.broken(finalizing().without("Finalizing join").add(instead), "finalizing", what)
        nobody = finalizing().verdicts().confirmations().takes("I_NULL", "S_FINALIZE_JOIN")
        for instead in ("Finalizing join-1 for 0 nodes (sync'ing from local CIB)",
                        "Delaying join-1 finalization while transition in progress"):
            what = "waits, but for nobody" if "Delaying" in instead else "for nobody"
            self.broken(nobody.add(instead), "finalizing", what)
        self.broken(finalizing().add("Finalizing join-1 for 2 nodes (sync'ing from local CIB)"), "finalizing",
                    "join-finalized on I_INTEGRATED")
        # nobody waits for a verdict, so that it checks the join
        nobody = finalizing().verdicts().confirmations()
        nobody.takes("I_NODE_JOIN", "S_FINALIZE_JOIN", "route_message", "S_INTEGRATION").timer(
            "Integration Timer", "I_INTEGRATED")
        nobody.add("Making join-1 offers to any unconfirmed nodes because an unknown node joined",
                   *[f"Not making join-1 offer to already known node {n} (confirmed)" for n in nobody.members])
        nobody.looks("Integration of 0 peers complete", "do_dc_join_offer_one", "S_INTEGRATION")
        nobody.takes("I_INTEGRATED", "S_INTEGRATION", "check_join_state", "S_FINALIZE_JOIN")
        nobody.add("All cluster nodes (0) responded to join offer").timer("Finalization Timer", "I_ELECTION")
        nobody.add("Finalization not needed for join-1 at the current time", "join-1: node1=confirmed")
        self.broken(end(nobody, "S_FINALIZE_JOIN"), "join-check", "no check by do_dc_join_finalize")
        nobody.without("I_NULL")
        self.fine(nobody.looks("Complete", "do_dc_join_finalize"), "finalizing")

    def test_waiting(self) -> None:
        def runs() -> Log:
            log = dc().joins().takes("I_PE_SUCCESS", "S_POLICY_ENGINE", "g", "S_TRANSITION_ENGINE")
            return log.add("Processing graph 1 (ref=r) derived from f")

        def halted() -> Log:
            log = runs().add(*NODE3, "Updated cache after membership event 6.")
            log.takes("I_NODE_JOIN", "S_TRANSITION_ENGINE", "peer_update_callback", "S_INTEGRATION")
            return log.timer("Integration Timer", "I_INTEGRATED")

        report = self.fine(end(halted().add(*HALT), "S_INTEGRATION"), "waiting")
        self.assertEqual(report.open["offered"], 1)
        self.fine(end(offered(end(halted().add(*HALT), "S_INTEGRATION")), "S_INTEGRATION"), "waiting", "offered")
        self.broken(end(offered(halted()), "S_INTEGRATION"), "waiting", "a transition runs")
        put_off = end(halted().add("Resetting the current action list"), "S_INTEGRATION")
        self.assertEqual(self.fine(put_off).open["waiting"], 1)
        self.broken(end(offered(appears(idle())).add(*HALT), "S_INTEGRATION"), "waiting", "stops, but done")
        done = halted().add("Transition 1 is now complete")
        self.assertEqual(self.fine(end(offered(done), "S_INTEGRATION")).open["waiting"], 1)
        self.broken(runs().add("Cancelling the transition: inactive"), "waiting", "is inactive, but running")
        cancels = runs().add("Cancelling the transition: active")
        self.fine(end(cancels.add(*HALT), "S_TRANSITION_ENGINE"), "waiting")
        self.broken(end(runs().add("Cancelling the transition: active"), "S_TRANSITION_ENGINE"), "waiting", "goes on")

    def test_a_finalization_that_waits(self) -> None:
        delays = "Delaying join-2 finalization while transition in progress"
        stalls = [m.replace("do_te_invoke", "do_dc_join_finalize") for m in HALT]

        def waits() -> Log:
            """The DC wins another election while its transition goes on."""
            log = dc().joins().takes("I_PE_SUCCESS", "S_POLICY_ENGINE", "g", "S_TRANSITION_ENGINE")
            log.add("Processing graph 1 (ref=r) derived from f", "Updated cache after membership event 6.")
            log.takes("I_ELECTION", "S_TRANSITION_ENGINE", "f", "S_ELECTION").wait(3000).reads(600).votes(2)
            answer = "Processed election-DC round 2 {} (current round 2) from {} (Recorded)"
            log.add(answer.format("vote", "node1")).missing(1).add(answer.format("no-vote", "node2"))
            log.add("election-DC won by local node").takes("I_ELECTION_DC", "S_ELECTION", WIN, "S_INTEGRATION")
            log.timer("Integration Timer", "I_INTEGRATED").add("Taking over DC status for this partition")
            log.offers("Making join-2 offers based on membership event 6").requests().finalizes()
            return log.without("Finalizing join").add(delays)

        goes_on = ("Transition 1 is now complete", "Finalizing join-2 for 2 nodes (sync'ing from local CIB)")
        self.fine(end(waits().add(*stalls), "S_FINALIZE_JOIN").add(*goes_on), "finalizing", "waiting")
        self.broken(end(waits(), "S_FINALIZE_JOIN"), "waiting", "goes on while")
        self.broken(finalizing().without("Finalizing join").add(delays.replace("-2", "-1")), "finalizing",
                    "waits, but the transition is done")
        self.broken(end(waits().add(*stalls), "S_FINALIZE_JOIN").add(goes_on[1]), "finalizing", "is running")
        self.broken(finalizing().add(*stalls), "waiting", "does not wait to finalize")

    def test_synchronized(self) -> None:
        self.broken(end(finalizing().verdicts().without("Acknowledging join-1 request from node2"), "S_FINALIZE_JOIN"),
                    "synced", "no verdict to node2")
        waits = "Still waiting on 2 integrated nodes"
        self.broken(end(finalizing().looks(waits, SYNC), "S_FINALIZE_JOIN"), "synced", "no verdicts after")
        self.broken(finalizing().add("Notifying 2 nodes of join-1 results"), "synced", "verdicts in S_FINALIZE_JOIN")
        self.broken(dc().add("Acknowledging join-1 request from node2"), "synced", "a verdict alone")
        self.broken(finalizing().verdicts().looks("Still waiting on 2 finalized nodes", SYNC), "synced",
                    "did not begin")
        late = "Sync'ed CIB for join-1 but no longer in S_FINALIZE_JOIN (S_INTEGRATION)"
        self.broken(finalizing().add(late), "synced", "no verdicts in S_FINALIZE_JOIN")
        back = finalizing().takes("I_NODE_JOIN", "S_FINALIZE_JOIN", "route_message", "S_INTEGRATION")
        self.fine(back.timer("Integration Timer", "I_INTEGRATED").add(late), "synced")
        gone = "Sync'ed CIB for join-1 but no longer DC"
        self.broken(finalizing().add(gone), "synced", "but it is the DC")
        lost = finalizing().against("Lose", 500, 600).loses().denies()
        self.fine(lost.releases("S_FINALIZE_JOIN").add(gone), "synced")

    def test_a_rejected_node_is_told(self) -> None:
        log = dc().request("node1", 1, "(with first CIB generation) ")
        log.takes("I_JOIN_REQUEST", "S_INTEGRATION", "route_message").add(
            "Rejecting invalid join-1 request from node node2 missing CIB generation | ref=r",
            "1 node currently integrated in join-1")
        log.looks("Integration of 1 peer complete", FILTER, "S_INTEGRATION")
        log.takes("I_INTEGRATED", "S_INTEGRATION", "check_join_state", "S_FINALIZE_JOIN")
        log.add("All cluster nodes (1) responded to join offer").timer("Finalization Timer", "I_ELECTION")
        log.add("Finalizing join-1 for 2 nodes (sync'ing from local CIB)")
        log.looks("Still waiting on 1 integrated node", SYNC).add(
            "Notifying 2 nodes of join-1 results", "Acknowledging join-1 request from node1",
            "Nacking join-1 request from node2")
        self.fine(end(log, "S_FINALIZE_JOIN"), "synced")
        log.without("I_NULL").without("Nacking").add("Acknowledging join-1 request from node2")
        self.broken(log, "phase", "Acknowledging node2")

    def test_confirmations(self) -> None:
        def confirms(*msgs: str) -> Log:
            return finalizing().verdicts().takes("I_JOIN_RESULT", "S_FINALIZE_JOIN", "route_message").add(*msgs)

        early = "Ignoring out-of-sequence join-1 confirmation from node2 (currently {} not finalized)"
        self.broken(confirms(early.format("finalized")), "phase", "that is due")
        self.broken(confirms(early.format("welcomed")), "phase", "node2 is welcomed")
        self.broken(end(confirms(), "S_FINALIZE_JOIN"), "verdict", "no takeConfirmation")
        self.broken(confirms("Rejecting join-1 confirmation from node2 because currently on join-1"), "phase",
                    "rejects")
        self.fine(end(confirms("Rejecting join-3 confirmation from node2 because currently on join-1",
                               "join-1: node2=nack"), "S_FINALIZE_JOIN"), "phase")
        self.broken(confirms("Updating node history for node2 from join-3 confirmation"), "phase", "takes the conf")

    def test_who_is_written_to_be_the_dc(self) -> None:
        writes = "Updating quorum status to {}"
        self.broken(end(dc().joins().without("Updating quorum"), "S_POLICY_ENGINE"), "dc-written", "does not write")
        self.broken(dc().add(writes.format("true")), "dc-written", "without a cause")
        lost = "Quorum lost | membership=6 members=1"
        self.fine(end(dc().add(lost, writes.format("false")), "S_INTEGRATION"), "dc-written")
        self.broken(end(dc().add(lost), "S_INTEGRATION"), "dc-written", "the quorum changes")
        self.fine(end(member().add(lost), "S_NOT_DC"))
        self.broken(member().add(lost, writes.format("false")), "dc-written", "without a cause")

    def test_whom_a_node_takes_for_the_dc(self) -> None:
        self.broken(member().add("Set DC to node3 (3.19.6)"), "from-dc", "but node2 was")
        self.broken(dc().add("Set DC to node2 (3.19.6)"), "from-dc", "takes node2")
        self.broken(member().add("New DC node3 is not node4"), "from-dc", "but knows node2")
        self.broken(member().add("New DC node2 is not node2"), "from-dc", "but knows node2")
        conflict = "New DC node3 is not node2"
        self.fine(member().add(conflict, "Querying for a DC").timer("Election Trigger", "I_DC_TIMEOUT"), "from-dc")
        late = member().add(conflict)
        for _ in range(8):
            late.wait(3000).takes("I_NULL", "S_NOT_DC")
        self.broken(late, "from-dc", "does not ask for a DC again")
        self.broken(dc().add("Not updating DC to node1 (3.19.6): we are also a DC"), "from-dc", "node1")

    def test_offers_answered(self) -> None:
        def offer(join: int = 1) -> Log:
            log = Log().starts().add(f"Raising I_JOIN_OFFER: join-{join}")
            return log.takes("I_JOIN_OFFER", "S_PENDING", "route_message").add("Set DC to node2 (3.19.6)")

        answers = "Respond to join offer join-1 from node2"
        flux = "Membership is in flux, not continuing join-1"
        self.fine(offer().add(answers), "offer-answered")
        self.broken(offer(2).add(answers), "offer-answered", "answers offer 1")
        self.broken(offer().add(answers, answers), "offer-answered", "due None")
        self.broken(offer().add("Unset DC (was node2)", answers), "offer-answered", "knows None")
        self.fine(offer().add("Unset DC (was node2)", flux), "offer-answered")
        self.broken(offer().add(flux), "offer-answered", "knows node2")
        self.assertEqual(self.fine(offer()).open["offer-answered"], 1)
        late = offer()
        for _ in range(8):
            late.wait(3000).takes("I_NULL", "S_PENDING")
        self.assertEqual(self.fine(late).open["offer-answered"], 1)
        self.assertEqual(self.fine(late.add(answers)).open["offer-answered"], 1)  # its CIB manager was slow
        # only the last one is answered
        two = offer().add("Raising I_JOIN_OFFER: join-2").takes("I_JOIN_OFFER", "S_PENDING", "route_message")
        self.fine(two.add(answers.replace("join-1", "join-2")), "offer-answered")
        # one of another DC is dropped
        drops = offer().add(answers, "Raising I_JOIN_OFFER: join-1").takes("I_JOIN_OFFER", "S_PENDING", "route_message")
        drops.add("New DC node3 is not node2", "Discarding cluster join offer from node node3 (expected node2)")
        self.fine(drops, "from-dc")
        self.broken(offer().add("Discarding cluster join offer from node node3 (expected node2)"), "from-dc", "node3")

    def test_verdicts(self) -> None:
        def verdict(*msgs: str, join: int = 1) -> Log:
            log = Log().starts().add("Raising I_JOIN_OFFER: join-1").takes("I_JOIN_OFFER", "S_PENDING", "route_message")
            log.add("Set DC to node2 (3.19.6)", "Respond to join offer join-1 from node2",
                    f"Raising I_JOIN_RESULT: join-{join}")
            return log.takes("I_JOIN_RESULT", "S_PENDING", "route_message").add(*msgs)

        confirms = "Confirming join-1: sending local operation history to node2"
        self.fine(verdict(confirms), "verdict")
        self.broken(end(verdict(), "S_PENDING"), "verdict", "does not answer")
        self.assertEqual(self.fine(end(verdict("Resetting the current action list"), "S_PENDING")).open["verdict"], 1)
        self.broken(verdict(confirms, join=2), "verdict", "due 2")
        self.broken(verdict(confirms.replace("node2", "node3")), "verdict", "to node3")
        rejects = "Shutting down because cluster join with leader node2 failed | join-1 NACK'd"
        gives_up = verdict(rejects).takes("I_ERROR", "S_PENDING", "do_cl_join_finalize_respond", "S_RECOVERY")
        self.fine(gives_up, "verdict")
        late = verdict(rejects)
        for _ in range(8):
            late.wait(3000).takes("I_NULL", "S_PENDING")
        self.broken(late, "verdict", "I_ERROR by")
        self.fine(verdict("Discarding our own welcome - we're no longer the DC"), "verdict")
        drops = "Discarding join_ack_nack from node node3 (expected from node2)"
        self.fine(verdict("New DC node3 is not node2", drops), "verdict", "from-dc")
        self.broken(verdict(drops), "from-dc", "drops a verdict")

    def test_a_dc_processes_its_own_verdict(self) -> None:
        log = finalizing().verdicts().add("Raising I_JOIN_RESULT: join-1", "Set DC to node1 (3.19.6)")
        log.takes("I_JOIN_RESULT", "S_FINALIZE_JOIN", "route_message").add(
            "Ignoring 'join_ack_nack' message from node1 while waiting for 'join_confirm'")
        self.broken(end(log, "S_FINALIZE_JOIN"), "verdict", "does not answer")
        self.fine(end(log.without("I_NULL").confirms("node1"), "S_FINALIZE_JOIN"), "verdict")
        # nor is one that it does not answer, in an election, taken for that of the next DC
        log = finalizing().verdicts().add("Raising I_JOIN_RESULT: join-1").pops("Finalization Timer", "I_ELECTION")
        log.takes("I_ELECTION", "S_FINALIZE_JOIN", "crm_timer_popped", "S_ELECTION").votes(2)
        log.takes("I_JOIN_RESULT", "S_ELECTION", "route_message").against("Lose", 500, 600).loses().denies()
        log.releases("S_ELECTION").add("Raising I_JOIN_OFFER: join-7")
        log.takes("I_JOIN_OFFER", "S_PENDING", "route_message").add(
            "Set DC to node2 (3.19.6)", "Respond to join offer join-7 from node2", "Raising I_JOIN_RESULT: join-7")
        log.takes("I_JOIN_RESULT", "S_PENDING", "route_message").add(
            "Confirming join-7: sending local operation history to node2")
        self.fine(log, "verdict")
        # one of another DC, from before the takeover, is dropped
        log = finalizing().verdicts().add("Raising I_JOIN_RESULT: join-4")
        log.takes("I_JOIN_RESULT", "S_FINALIZE_JOIN", "route_message").add(
            "Ignoring 'join_ack_nack' message from node2 while waiting for 'join_confirm'",
            "Not updating DC to node2 (3.19.6): we are also a DC",
            "Discarding join_ack_nack from node node2 (expected from node1)")
        self.fine(end(log, "S_FINALIZE_JOIN"), "verdict")
        # a confirmation that comes before it is not taken for it
        log = finalizing().verdicts().add("Raising I_JOIN_RESULT: join-1", "Set DC to node1 (3.19.6)")
        log.confirmation("node2").looks("Still waiting on 1 finalized nodes", COMMIT)
        log.takes("I_JOIN_RESULT", "S_FINALIZE_JOIN", "route_message").add(
            "Ignoring 'join_ack_nack' message from node1 while waiting for 'join_confirm'")
        self.fine(end(log.confirms("node1"), "S_FINALIZE_JOIN"), "verdict")

    def test_what_a_process_that_ends_leaves(self) -> None:
        def leaves(log: Log, prop: str) -> None:
            self.assertEqual({p: n for p, n in self.fine(log).open.items() if n and p in PROPERTIES}, {prop: 1})

        leaves(dc().request("node1", 1).without("currently"), "join-check")
        leaves(dc().request("node1", 1), "join-check")
        leaves(finalizing().looks("Still waiting on 2 integrated nodes", SYNC), "synced")
        leaves(dc().add("Quorum lost | membership=6 members=1"), "dc-written")
        leaves(dc().joins().without("Updating quorum"), "dc-written")

    def test_verdicts_that_were_sent(self) -> None:
        """What a node confirms is what the DC sent it."""
        def two(join: int = 1) -> Log:
            log = finalizing().verdicts().on("node2").starts()
            log.add(f"Raising I_JOIN_OFFER: join-{join}").takes("I_JOIN_OFFER", "S_PENDING", "route_message")
            log.add("Set DC to node1 (3.19.6)", f"Respond to join offer join-{join} from node1",
                    f"Raising I_JOIN_RESULT: join-{join}").takes("I_JOIN_RESULT", "S_PENDING", "route_message")
            return log.add(f"Confirming join-{join}: sending local operation history to node1")

        self.assertEqual(self.fine(two(), "verdict").open["verdict"], 1)  # its input, as the log ends
        self.broken(two(3), "verdict", "node1 sent no such verdict for 3")
        rejected = two().without("Confirming").add(
            "Shutting down because cluster join with leader node1 failed | join-1 NACK'd")
        self.broken(rejected, "verdict", "node1 sent no such verdict for 1")


if __name__ == "__main__":
    unittest.main()
