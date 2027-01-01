# SPDX-License-Identifier: GPL-2.0-or-later
"""Tests of the part of testbed/design_controld.py that checks the fencing of nodes
(design_controld_fencing.py), on the synthetic logs of tests/scripts/test_design_controld_logs.py."""

from __future__ import annotations

from testbed.design_cib import Report
from testbed.design_controld_fencing import KINDS, PROPERTIES, SITUATIONS
from testbed.logcat import SITES
from tests.scripts.test_design_controld_logs import Log, LogCase, dc, member
from tests.scripts.test_design_controld_orders import NAME, Run

OWN = "pacemaker-controld.28"
EVENT = "Making join-1 offers based on membership event 5"


class Fenced(Run):
    """The log of a controller with the lines on fencing."""

    state = "S_TRANSITION_ENGINE"

    def requests_fencing(self, node: str = "node2", action: int = 1, kind: str = "reboot") -> Fenced:
        self.add(f"Requesting fencing ({kind}) targeting node {node} | action={action} timeout=40")
        return self

    def writes(self, node: str = "node2") -> Fenced:
        self.add(f"Updating node state for {node} after fencing (call 9)")
        return self

    def deletes(self, node: str = "node2", what: str = "all state") -> Fenced:
        self.add(f"Deleting {what} for node {node} (via CIB call 10) | xpath=//x")
        return self

    def succeeds(self, node: str = "node2") -> Fenced:
        self.add(f"Fence operation 3 for {node} succeeded")
        return self

    def answers(self, node: str = "node2") -> Fenced:
        return self.succeeds(node).writes(node).deletes(node)

    def fails(self, node: str = "node2", giving_up: str = "", why: str = "Timed Out") -> Fenced:
        self.add(f"Fence operation 3 for {node} failed: {why} (aborting transition{giving_up})")
        return self

    def stops(self, complete: str = "false", graph: int = 1) -> Fenced:
        self.aborts(complete, graph, "Stonith failed")
        return self

    def limit(self, count: int, node: str = "node2") -> Fenced:
        self.add(f"Too many failures ({count}) to fence {node}, giving up")
        return self

    def news(self, node: str = "node2", no: str = "", by: str = "node1", client: str = OWN,
             origin: str = "node1") -> Fenced:
        self.add(f"Peer {node} was{no} terminated (reboot) by {by} on behalf of {client}@{origin}: OK | event=e")
        return self

    def drops(self, complete: str = "true", graph: int = 1, current: int = 1, name: str = NAME) -> Fenced:
        self.add("Ignoring fence operation 3 result: Not from current transition | "
                 f"complete={complete} action=1 uuid={name} (vs {NAME}) transition={graph} (vs {current})")
        return self

    def was_dc(self, node: str = "node2", sure: str = "was") -> Fenced:
        self.add(f"Fencing target {node} {sure} our DC")
        return self

    def back(self, node: str = "node2") -> Fenced:
        self.add(f"Cluster node {node} is now member (was lost)", f"Node {node} is now a peer | DC=x old=0 new=0x4")
        return self

    def over(self) -> Fenced:
        """Something more, so that what comes before is judged."""
        self.wait(1000).takes("I_NULL", self.state)
        return self


def fenced(log: Log) -> Fenced:
    out = Fenced()
    out.__dict__.update(log.__dict__)
    return out


def leader() -> Fenced:
    """A DC whose transition runs."""
    log = fenced(dc().joins().without("Transitioner is now active"))
    log.named().runs()
    return log


def asking() -> Fenced:
    return leader().requests_fencing()


def follower() -> Fenced:
    """A node that takes node2 for the DC."""
    log = fenced(member())
    log.state = "S_NOT_DC"
    return log


def bereft() -> Fenced:
    """A node whose DC, node2, is gone, as it hears of it."""
    log = follower()
    log.gone().add("Our peer on the DC (node2) is dead")
    return log


def orphan() -> Fenced:
    """A node whose DC, node2, is gone, and that knows no DC."""
    log = bereft()
    log.takes("I_ELECTION", "S_NOT_DC", "peer_update_callback", "S_ELECTION").add(
        "Unset DC (was node2)").reads(5).votes()
    log.state = "S_ELECTION"
    return log


def heir() -> Fenced:
    """A node that remembers that node2 was fenced."""
    return orphan().news(by="node3", origin="node3").was_dc(sure="may have been")


class FencingTest(LogCase):
    def happens(self, log: Log, *situations: str) -> Report:
        report = self.fine(log)
        self.assertEqual(set(report.happened), set(situations))
        return report

    def test_the_kinds_are_listed(self) -> None:
        self.assertLessEqual(KINDS, {s.kind for s in SITES})
        self.assertEqual(len(set(PROPERTIES)), 7)

    def test_a_fencing(self) -> None:
        log = asking().gone().add("Shutdown action 1 (stonith-node2-reboot) found for node 2")
        report = self.fine(fenced(log).answers().news().writes().deletes().over(), "fence-answered", "fence-news",
                           "fenced-written", "down-expected")
        self.assertEqual(report.happened, {})
        self.assertEqual({p: report.open[p] for p in PROPERTIES if report.open[p]}, {})

    def test_answers(self) -> None:
        self.broken(leader().answers().over(), "fence-answered", "not asked")
        done = asking()
        done.completes()
        self.broken(done.answers().over(), "fence-answered", "running False")
        self.broken(follower().requests_fencing(), "fence-answered", "but is not the DC")
        self.broken(asking().succeeds().over(), "fence-answered", "no fenced-recorded of node2")
        self.broken(asking().succeeds().writes("node3"), "fence-answered", "no fenced-recorded of node2")
        self.broken(asking().succeeds().writes().over(), "fenced-written", "no state-deleted of node2")
        self.broken(asking().succeeds().writes().deletes(what="transient attributes"), "fenced-written", "no state-del")
        # an unfencing is not recorded, nor is a second success
        self.fine(leader().requests_fencing(kind="on").succeeds().over(), "fence-answered")
        self.assertEqual(self.fine(asking().answers().succeeds().over()).open["fence-answered"], 1)
        self.fine(asking().answers().requests_fencing(action=2).answers().over())
        # of an earlier transition
        anew = asking()
        anew.completes().anew().goes(2)
        self.broken(anew.answers().over(), "fence-answered", "not asked")

    def test_dropped_answers(self) -> None:
        done = asking()
        done.completes()
        self.fine(done.drops().over(), "fence-answered")
        self.fine(asking().drops("false", name="other").over(), "fence-answered")
        self.fine(asking().drops("false", graph=0).over(), "fence-answered")
        self.broken(asking().drops("false"), "fence-answered", "drops an answer for 1 in 1")
        self.broken(asking().drops(), "fence-answered", "complete=true, but in 1")
        self.broken(asking().drops("false", graph=1, current=2), "fence-answered", "is in 2")
        self.broken(follower().drops(), "fence-answered", "DC: False")
        told = "Result of fence operation 3: 0 (complete) | key=1:1:0:x"
        self.fine(follower().add(told), "fence-answered")
        self.broken(asking().add(told), "fence-answered", "but is the DC")

    def test_what_is_written_needs_a_cause(self) -> None:
        self.broken(asking().writes(), "fenced-written", "which nothing said was fenced")
        self.broken(asking().deletes(), "fenced-written", "which it does not record")
        self.fine(asking().deletes(what="transient attributes").over())

    def test_news_to_the_dc(self) -> None:
        self.broken(asking().news().over(), "fence-news", "no fenced-recorded of node2")
        self.broken(asking().news("node1"), "fence-news", "after its own fencing")
        minds = "External fencing operation from {} fenced node2"
        other = leader().news(client="stonith_admin.5").writes().deletes()
        self.broken(fenced(other).over(), "fence-news", "minded: False")
        other = leader().news(client="stonith_admin.5").writes().deletes()
        self.fine(fenced(other.add(minds.format("stonith_admin.5"))).over(), "fence-news")
        mine = asking().news().writes().deletes().add(minds.format(OWN))
        self.assertEqual(self.fine(mine).open["fence-news"], 1)  # an earlier process of the node may have asked
        mine = asking().news().writes().deletes().news().writes().deletes().add(minds.format(OWN))
        self.broken(mine, "fence-news", "minded: True")
        self.assertEqual(self.fine(leader().news("node3", client="x").over()).open["fence-news"], 1)
        self.broken(leader().add(minds.format("x")), "fence-news", "of which it had no news")
        # a controller of another node, whose process may have the same number
        taken = leader().news(origin="node3").writes().deletes().over()
        self.assertEqual(self.happens(taken, "fencing-taken-for-own").open["fence-news"], 1)
        told = leader().news(origin="node3").writes().deletes().add(minds.format(OWN))
        self.happens(fenced(told).over())

    def test_news_to_others(self) -> None:
        self.happens(follower().news("node3").over())
        self.fine(follower().news(by="node3").was_dc().over(), "fence-news")
        self.broken(follower().news(by="node3").over(), "fence-news", "no fenced-dc of node2")
        self.broken(follower().news(by="node3").was_dc(sure="may have been"), "fence-news", "no fenced-dc of node2")
        self.broken(follower().was_dc("node3"), "fence-news", "which is node2")
        self.broken(orphan().back("node3").news("node3").over(), "fence-news", "no fenced-maybe-dc of node3")
        # one that it may not know
        self.assertEqual(self.fine(orphan().news("node3", by="node3").over()).open["fence-news"], 1)
        self.fine(orphan().news("node3", by="node3").was_dc("node3", "may have been").over(), "fence-news")
        self.broken(follower().news(by="node1").was_dc().over(), "fence-news", "no fenced-recorded")
        self.fine(follower().news(by="node1").was_dc().writes().deletes().over(), "fence-news")
        self.fine(follower().add("We were allegedly just fenced by node2 for node2!"), "fence-news")
        # the DC is gone, and nobody records the fencing of a third node
        self.happens(bereft().news("node3", by="node3"), "fenced-unrecorded")

    def test_cleanup(self) -> None:
        takes = "Taking over DC status for this partition"
        marks = "Marking node2, target of a previous stonith action, as clean"

        def wins(*lines: str) -> Fenced:
            log = heir()
            log.voice("node1", "vote").add("election-DC won by local node")
            log.takes("I_ELECTION_DC", "S_ELECTION", "election_win_cb", "S_INTEGRATION")
            log.timer("Integration Timer", "I_INTEGRATED").add("Transitioner is now active", takes, *lines)
            return log

        self.fine(wins(marks).writes().deletes().offers(EVENT), "cleanup")
        self.broken(wins().offers(EVENT), "cleanup", "node2 is still remembered")
        self.broken(wins(marks).offers(EVENT), "cleanup", "no fenced-recorded of node2")
        self.broken(leader().add(marks), "cleanup", "but remembers []")
        self.assertEqual(wins().check().open["cleanup"], 1)
        # one whose ID was lost as a node was forgotten
        log = heir().add("Removed 1 inactive node with uname=node2 from the membership cache", takes, marks)
        report = fenced(log).over().check()
        self.assertEqual((report.open["cleanup"], report.violations["cleanup"]), (1, []))
        # a node that is a member again is not remembered
        log = heir().back()
        self.broken(log.add(takes, marks), "cleanup", "but remembers []")

    def test_a_node_that_follows_a_dc_forgets(self) -> None:
        purges = "Purging node2 from stonith cleanup list"

        def follows(*lines: str) -> Fenced:
            log = heir()
            log.add("State transition S_PENDING -> S_NOT_DC | input=I_NOT_DC cause=C origin=f", *lines)
            return log

        def faults(log: Log) -> list[str]:
            return log.check().violations["cleanup"]

        self.assertEqual(faults(follows(purges).add("Querying for a DC")), [])
        self.assertIn("node2 is still remembered", faults(follows().add("Querying for a DC"))[0])
        self.assertIn("but remembers ['node2']", faults(heir().add(purges))[0])
        # one that it hears of after that is remembered
        again = fenced(follows(purges)).news(by="node3").was_dc(sure="may have been").add("Querying for a DC")
        self.assertEqual(faults(again), [])

    def test_failures(self) -> None:
        self.fine(asking().fails().stops().over(), "fence-failed")
        self.broken(asking().fails().over(), "fence-failed", "no fence-limit")
        self.broken(leader().fails().stops(), "fence-answered", "not asked")
        given = asking().fails(giving_up=" and giving up for now", why="No fence device")
        self.broken(given.over(), "fence-failed", "no te-aborted")
        given = asking().fails(giving_up=" and giving up for now", why="No fence device").stops()
        self.assertIn("No fence device", self.happens(given.over(), "fencing-given-up").happened["fencing-given-up"][0])

    def test_what_follows_a_failure(self) -> None:
        def ends(log: Fenced, what: str) -> Fenced:
            log.completes().add(f"Transition 1 status: {what} - Stonith failed")
            return log.over()

        def given() -> Fenced:
            return asking().fails(giving_up=" and giving up for now").stops()

        self.fine(ends(asking().fails().stops(), "restart"), "fence-failed")
        self.fine(ends(asking().fails().stops(), "shutdown"), "fence-failed")
        for what in ("stop", "done"):
            self.broken(ends(asking().fails().stops(), what), "fence-failed", f"{what} follows, but another")
        self.fine(ends(asking().fails().limit(1).stops(), "stop"), "fence-failed")
        self.fine(ends(given(), "stop"), "fence-failed")
        self.broken(ends(given(), "done"), "fence-failed", "is not to")
        self.assertEqual(self.fine(ends(given(), "restart")).open["fence-failed"], 1)  # for something else
        # without a failure, and of a transition that is over
        self.assertEqual(ends(asking(), "done").check().judged["fence-failed"], 0)
        twice = ends(asking().fails().stops(), "restart")
        self.fine(twice.add("Transition 1 status: done - unspecified reason"))

    def test_a_node_that_it_did_not_take_for_lost(self) -> None:
        """What the loss brings about comes before the record."""
        finds = "Shutdown action 1 (stonith-node3-reboot) found for node 3"

        def loses(log: Fenced) -> Fenced:
            log.add("Cluster node node3 is now lost (was in unknown state)")
            return log

        log = loses(leader().requests_fencing("node3").succeeds("node3"))
        self.fine(fenced(log.add(finds)).writes("node3").deletes("node3").over(), "fence-answered", "fenced-written")
        log = loses(leader().back("node3").news("node3", client="stonith_admin.5"))
        log.add("No reason to expect node 3 to be down")
        log.aborts()
        log = log.writes("node3").deletes("node3")
        log.add("External fencing operation from stonith_admin.5 fenced node3")
        self.fine(log.over(), "fence-news", "fenced-written")
        # but it has to come, and for that node
        log = loses(leader().requests_fencing("node3").succeeds("node3"))
        self.broken(log.over(), "fence-answered", "no fenced-recorded of node3")
        log = loses(asking().succeeds())
        self.broken(log, "fence-answered", "no fenced-recorded of node2")

    def test_a_change_that_is_refused_at_once(self) -> None:
        log = asking().succeeds().add("Updating node state for node2 after fencing (call -107)")
        aborts = "Transition 1 aborted: CIB update failed | source=f:1 complete=false"
        self.fine(fenced(log.add(aborts)).deletes().over(), "fenced-written")
        self.broken(asking().succeeds().writes().add(aborts), "fenced-written", "no state-deleted")

    def test_the_number_of_failures(self) -> None:
        def twice(between: str = "") -> Fenced:
            log = asking().fails().stops()
            if between:
                log.add(between)
            return log.requests_fencing(action=2).fails()

        self.happens(twice().limit(2).stops().over(), "fencing-given-up")
        self.broken(twice().limit(3), "fence-counted", "counts 3 for node2, not 2")
        self.broken(twice().limit(2).over(), "fence-failed", "no te-aborted")
        # as a node is forgotten the line may not tell which, so nothing is counted from then on
        forgets = "Removed 1 inactive node with uname=node3 from the membership cache"
        report = self.happens(twice(forgets).limit(2).stops().over(), "fencing-given-up")
        self.assertEqual(report.open["fence-counted"], 2)
        # the news do not count for the DC, and a success sets the number to 0
        self.fine(asking().fails().stops().news(no=" not").requests_fencing(action=2).fails().limit(2).stops().over())
        reset = asking().fails().stops().requests_fencing(action=2).answers().requests_fencing(action=3).fails()
        self.fine(reset.limit(1).stops().over(), "fence-counted")

    def test_others_count_by_the_news(self) -> None:
        log = follower().news("node3", " not").news("node3", " not").limit(2, "node3")
        self.assertEqual(log.check().violations["fence-counted"], [])
        log = follower().news("node3", " not").news("node3").news("node3", " not").limit(2, "node3")
        self.assertIn("not 1", log.check().violations["fence-counted"][0])

    def test_back(self) -> None:
        """What was recorded of a node that had come back."""
        log = asking().gone()
        report = self.happens(fenced(log).back().answers().over(), "fenced-back")
        self.assertIn("node2, whose phase is", report.happened["fenced-back"][0])
        # once for the answer and the news
        log = fenced(asking().gone()).back().answers().news().writes().deletes().over()
        self.assertEqual(len(log.check().happened["fenced-back"]), 1)
        log = fenced(asking().gone()).back().gone()
        self.happens(fenced(log).answers().over())
        self.happens(bereft().back().news(by="node3").was_dc().over(), "listed-back")

    def test_the_loss_of_the_node(self) -> None:
        finds = "Shutdown action 1 (stonith-node2-reboot) found for node 2"
        none = "No reason to expect node 2 to be down"
        self.broken(asking().gone().add(none), "down-expected", "does not expect node2")
        self.fine(leader().gone().add(none), "down-expected")
        # its attributes are deleted in between
        self.broken(fenced(asking().gone()).deletes(what="transient attributes").add(none), "down-expected",
                    "does not expect node2")
        self.broken(leader().gone().add(finds), "down-expected", "which was not asked for")
        two = asking().requests_fencing("node3", 2).gone(node="node3").add(finds)
        self.broken(two, "down-expected", "node3 is down")
        self.fine(asking().add(finds), "down-expected")
        # for a node that did not just leave, the line tells no name; one that shuts down is not meant
        self.assertEqual(asking().add(none).check().judged["down-expected"], 0)
        shuts = asking().gone().add("Shutdown action 4 (do_shutdown-node2) found for node 2")
        self.assertEqual(shuts.check().judged["down-expected"], 0)

    def test_what_is_left_at_the_end(self) -> None:
        self.assertEqual(asking().succeeds().check().open["fence-answered"], 1)
        self.assertEqual(asking().news().writes().deletes().check().open["fence-news"], 1)
        self.assertEqual(asking().fails().check().open["fence-failed"], 1)

    def test_all_situations_are_named(self) -> None:
        self.assertEqual(len(set(SITUATIONS)), 5)
