# SPDX-License-Identifier: GPL-2.0-or-later
"""Tests of the part of testbed/design_controld.py that checks the transitions
(design_controld_orders.py), on the synthetic logs of tests/scripts/test_design_controld_logs.py."""

from __future__ import annotations

from testbed.design_cib import Report
from testbed.design_controld_orders import KINDS, PROPERTIES, SITUATIONS
from testbed.logcat import SITES
from tests.scripts.test_design_controld_logs import Log, LogCase, dc, member

NAME, OTHER = "0ac5cffd", "78cd7a5e"


class Run(Log):
    """The log of a DC, or of a node, with the lines of transitions."""

    def named(self, name: str = NAME) -> Run:
        self.add(f"Registering TE UUID: {name}", "Transitioner is now active")
        return self

    def runs(self, graph: int = 1) -> Run:
        self.takes("I_PE_SUCCESS", "S_POLICY_ENGINE", "g", "S_TRANSITION_ENGINE")
        return self.goes(graph)

    def anew(self) -> Run:
        """The DC goes to ask the scheduler anew."""
        self.takes("I_PE_CALC", "S_TRANSITION_ENGINE", "g", "S_POLICY_ENGINE")
        self.add(f"All {len(self.members)} active cluster nodes are fully joined")
        return self

    def goes(self, graph: int) -> Run:
        self.add(f"Processing graph {graph} (ref=r) derived from f")
        return self

    def orders(self, action: int = 5, key: str = "p1_stop_0", node: str = "node2", how: str = "") -> Run:
        self.add(f"Initiating {key.split('_')[1]} operation {key} on {node}{how} | action {action}")
        return self

    def ends(self, action: int = 5, key: str = "p1_stop_0", graph: int = 1) -> Run:
        self.add(f"Transition {graph} action {action} ({key} on node2) confirmed: ok | rc=0 call-id=9")
        return self

    def other(self, why: str, graph: int, action: int = 5) -> Run:
        self.add(f"Transition {graph} action {action} (p1_stop_0 on node2): {why} | rc=0 target-rc=0 call-id=9")
        return self

    def completes(self, graph: int = 1) -> Run:
        self.add(f"Transition {graph} is now complete")
        return self

    def aborts(self, complete: str = "false", graph: int = 1, why: str = "Node failure") -> Run:
        self.add(f"Transition {graph} aborted: {why} | source=f:1 complete={complete}")
        return self

    def late(self, ms: int = 100, node: str = "node2") -> Run:
        self.add(f"Node {node} did not send stop result (via controller) within {ms}ms "
                 "(action timeout plus cluster-delay)")
        return self

    def asks(self, rsc: str = "p1") -> Run:
        self.add(f"Retrieving metadata for {rsc} (ocf:testbed:Probe) asynchronously")
        return self

    def gets(self, task: str = "stop", rsc: str = "p1", name: str = NAME) -> Run:
        self.add(f"Requesting local execution of {task} operation for {rsc} on node1 | "
                 f"transition_key=5:1:0:{name} op_key={rsc}_{task}_0")
        return self

    def records(self, task: str = "stop", rsc: str = "p1") -> Run:
        self.add(f"Recording pending 0s-interval {task} for {rsc} on node1 in the CIB")
        return self

    def refuses(self, task: str, state: str, shutdown: str = "false") -> Run:
        self.add(f"Discarding attempt to perform action {task} on p1 in state {state} (shutdown={shutdown})")
        return self

    def result(self, task: str = "stop", rsc: str = "p1", text: str = "") -> Run:
        self.by("log_executor_event", text or f"Result of {task} operation for {rsc} on node1: ok | "
                f"graph action confirmed; call=9 key={rsc}_{task}_0 rc=0")
        return self


def like(log: Log) -> Run:
    out = Run(log.node)
    out.__dict__.update(log.__dict__)
    return out


def running() -> Run:
    """A DC with a transition that runs."""
    return like(dc().joins()).named().runs()


def node() -> Run:
    """A node that joined node2."""
    return like(member())


class OrdersTest(LogCase):
    def happens(self, log: Log, *situations: str) -> Report:
        report = self.fine(log)
        self.assertEqual(set(report.happened), set(situations))
        return report

    def test_the_kinds_are_listed(self) -> None:
        self.assertLessEqual(KINDS, {s.kind for s in SITES})

    def test_a_transition(self) -> None:
        log = running().orders().orders(6, "p2_start_0").orders(8, "p3_stop_0", how=" without waiting")
        log.ends().ends(6, "p2_start_0").add("Pseudo-action 7 (g_stopped_0) fired and confirmed")
        report = self.happens(log.completes().aborts("true"))
        for p in ("ordered", "over", "aborted", "answer-taken", "result-matched", "numbered", "role-change"):
            self.assertGreater(report.judged[p], 0, p)
        self.assertEqual({p: report.open[p] for p in PROPERTIES if report.open[p]}, {})

    def test_ordered(self) -> None:
        self.broken(running().completes().orders(), "ordered", "running: False")
        self.broken(running().orders().orders(), "ordered", "orders 5 again")
        self.broken(like(running().takes("I_PENDING", "S_TRANSITION_ENGINE", "g", "S_PENDING")).orders(),
                    "ordered", "in S_PENDING")
        self.broken(running().completes().add("Pseudo-action 7 (x_0) fired and confirmed"), "ordered", "orders 7")
        votes = running().takes("I_ELECTION", "S_TRANSITION_ENGINE", "g", "S_ELECTION").votes()
        self.happens(like(votes).orders(), "ordered-in-election")

    def test_over(self) -> None:
        self.broken(running().orders().completes(), "over", "[5] did not end")
        self.broken(running().completes(2), "over", "2 is over, but 1")
        self.fine(running().completes().completes(), "over")  # it looks again
        self.broken(running().goes(2), "over", "2 begins before 1")

    def test_aborted(self) -> None:
        self.fine(running().aborts().completes().aborts("true"), "aborted")
        self.broken(running().aborts("true"), "aborted", "complete=true, running: True")
        self.broken(running().aborts(graph=3), "aborted", "aborts 3, not 1")
        self.broken(node().aborts("true"), "aborted", "aborts in S_NOT_DC")
        self.fine(node().add("Abort x suppressed: state=S_NOT_DC (complete)"), "aborted")
        self.broken(running().add("Abort x suppressed: state=S_TRANSITION_ENGINE (incomplete)"), "aborted",
                    "aborts nothing")
        # each line of an abort is read
        for by in ("a.b: x | cib=0.1.2 source=f:1 path=/cib", "deletion of a: x | cib=0.1.2 source=f:1 path=/cib",
                   "i doing create a=b: x | cib=0.1.2 source=f:1 path=/cib",
                   "operation p_stop_0 'create' on node2: x | magic=0:0;1:2:0:u cib=0.1.2 source=f:1",
                   "node_state 'modify' on node2: x | cib=0.1.2 source=f:1",
                   "a.b 'create': x | cib=0.1.2 source=f:1 path=/cib"):
            self.broken(running().add(f"Transition 1 aborted by {by} complete=true"), "aborted", "running: True")

    def test_order_taken(self) -> None:
        self.happens(node().gets().records().result().asks().gets("start").records("start").result("start"))
        self.broken(node().gets("start").records("start"), "order-taken", "whose agent was not asked")
        # a stop overtakes a start that waits for the agent
        self.happens(node().asks().gets().records().gets("start").records("start"))
        pending = like(Log().starts())
        self.fine(pending.asks().gets("start").refuses("start", "S_PENDING").gets().records(), "order-taken")
        pending = like(Log().starts())
        self.broken(pending.asks().gets("start").records("start"), "order-taken", "carries out p1_start_0 in S_PENDING")
        self.broken(node().gets().refuses("stop", "S_NOT_DC"), "order-taken", "refuses p1_stop_0")
        self.broken(node().refuses("stop", "S_NOT_DC"), "order-taken", "did not get")
        self.broken(node().gets().refuses("stop", "S_IDLE"), "order-taken", "in S_IDLE, not S_NOT_DC")
        # while it shuts down
        self.fine(node().asks().gets("start").refuses("start", "S_NOT_DC", "true"), "order-taken")
        self.broken(node().gets("monitor").refuses("monitor", "S_NOT_DC", "true"), "order-taken", "refuses")

    def test_reported(self) -> None:
        self.broken(node().gets().result(), "reported", "does not record that p1_stop_0 began")
        self.fine(node().gets("notify").result("notify"), "reported")
        self.broken(node().records(), "reported", "not any")
        self.broken(node().gets().records("start"), "reported", "start of p1 as begun, not p1_stop_0")
        self.broken(node().gets().records(rsc="p2"), "reported", "stop of p2 as begun, not p1_stop_0")
        self.broken(node().result(text="Result"), "reported", "cannot read")
        self.assertEqual(self.fine(node().gets()).open["reported"], 1)

    def test_result_matched(self) -> None:
        self.broken(running().ends(), "result-matched", "not ordered")
        self.broken(running().orders().ends().ends(), "result-matched", "5 ends, which was over")
        self.broken(running().orders().ends(graph=2), "result-matched", "a result of 2 in 1")
        self.broken(running().orders().ends().completes().ends(), "result-matched", "running: False")
        self.fine(running().other("arrived really late", 7), "result-matched")
        self.broken(running().other("arrived really late", 1), "result-matched", "1 is the last")
        self.fine(running().completes().other("arrived late", 1), "result-matched")
        self.broken(running().other("arrived late", 1), "result-matched", "running: True")
        self.broken(running().other("arrived after initial scheduling", 1), "result-matched", "1 runs")
        failed = "Transition 1 action 5 (p1_stop_0 on node2): expected 'ok' but got 'error' | " \
                 "target-rc=0 rc=1 call-id=9"
        self.fine(like(running().orders().add(failed)).completes(), "result-matched")
        self.broken(running().add(failed + " event='arrived really late'"), "result-matched", "1 is the last")
        self.assertEqual(self.fine(running().other("initiated by a different DC", 1)).open["result-matched"], 1)
        # a refusal may end the action
        refused = "Transition {} action 5 (p1_start_0 on node2): Error"
        report = self.fine(like(running().orders(key="p1_start_0").add(refused.format(1))).completes())
        self.assertEqual(report.open["result-matched"], 1)
        self.broken(like(running().orders().add(refused.format(2))).completes(), "over", "did not end")

    def test_ended_by_another(self) -> None:
        self.happens(running().orders().ends(key="p1_start_0"), "ended-by-another")
        self.happens(running().orders(node="node3").ends(), "ended-by-another")
        self.happens(running().orders(key="c:1_monitor_0").ends(key="c:0_monitor_0"), "ended-by-another")
        self.happens(running().orders(key="c:1_monitor_0").ends(key="c_monitor_0"))

    def test_an_outdated_transition(self) -> None:
        redundant = "Transition is redundant: no reference expected but r received"
        late = running().completes().anew()
        late.takes("I_PE_SUCCESS", "S_POLICY_ENGINE", "g", "S_TRANSITION_ENGINE").add(redundant)
        self.happens(like(late).aborts("true").goes(2), "outdated-transition")
        self.happens(like(running().completes().add(redundant)).anew().runs(2))
        self.broken(running().completes().anew().goes(2), "answer-taken", "begins 2 in S_POLICY_ENGINE")

    def test_numbered(self) -> None:
        self.broken(running().named(OTHER), "numbered", f"was named {NAME}, is {OTHER}")
        self.broken(running().completes().goes(1), "numbered", "1 comes after 1")
        two = running()
        self.broken(two.on("node3").add("Changed active directory to /var", f"Registering TE UUID: {NAME}"),
                    "numbered", "is the name of node1")
        self.fine(running().named(NAME), "numbered")

    def test_the_role_of_the_dc(self) -> None:
        log = running().orders().add("Transitioner is now inactive")
        self.broken(like(log).orders(6), "role-change", "orders 6, but is not active")
        self.broken(like(log).goes(2), "role-change", "runs transition 2, but is not active")
        again = running().completes().add("Transitioner is now inactive")
        self.happens(like(again).named().goes(1), "numbered-again")
        again = running().completes().add("Transitioner is now inactive")
        self.happens(like(again).named().goes(2))

    def test_time_up(self) -> None:
        def waits(ms: int = 200) -> Run:
            return like(running().orders().wait(ms))
        self.fine(waits().late().aborts(why="Action lost").completes(), "time-up")
        self.broken(waits().late().aborts(), "time-up", "aborts by Node failure")
        self.broken(waits().late().completes(), "time-up", "nothing is aborted")
        self.broken(waits(0).late(), "time-up", "waits for 100 ms")
        self.broken(waits().late(node="node3"), "time-up", "no action on node3")
        self.broken(waits().ends().completes().late(), "time-up", "nothing runs")
        self.assertEqual(self.fine(waits().late()).open["time-up"], 1)

    def test_node_lost(self) -> None:
        was = "Action {} (p_stop_0) was pending on 2 (offline)"
        will = "Action {} (p_stop_0) is scheduled for 2 (offline)"
        self.fine(like(running().orders().add(was.format(5), will.format(6))).completes(), "node-lost")
        # its result comes after all, once
        lost = running().orders().orders(6).add(was.format(5))
        self.happens(like(lost).ends(), "ended-after-loss")
        self.broken(like(lost).ends(), "result-matched", "which was over")
        lost = running().orders().orders(6).add(was.format(5), "Transition 1 action 5 (p1_stop_0 on node2): Error")
        self.happens(like(lost), "ended-after-loss")
        self.broken(like(lost).ends(), "result-matched", "which was over")
        self.broken(running().add(was.format(5)), "node-lost", "which was not")
        self.broken(running().orders().ends().add(was.format(5)), "node-lost", "which was over")
        self.broken(running().orders().add(will.format(5)), "node-lost", "5 was ordered")

    def test_joins(self) -> None:
        def rejoins(log: Log) -> Run:
            log.add("Raising I_JOIN_OFFER: join-2").takes("I_JOIN_OFFER", "S_NOT_DC", "route_message", "S_PENDING")
            log.add("Unset DC (was node2)", "Set DC to node2 (3.19.6)", "Respond to join offer join-2 from node2",
                    "Raising I_JOIN_RESULT: join-2")
            log.takes("I_JOIN_RESULT", "S_PENDING", "route_message")
            return like(log.add("Confirming join-2: sending local operation history to node2"))
        self.happens(rejoins(node().gets().records()), "join-underway")
        self.happens(rejoins(node().asks()), "join-underway")
        self.happens(rejoins(node().gets().records().result()))

    def test_begun_for_an_earlier_dc(self) -> None:
        for owner, situations in (("node3", ["begun-for-earlier-dc"]), ("node2", [])):
            log = node().gets().records().on(owner).add("Changed active directory to /var",
                                                        f"Registering TE UUID: {NAME}")
            self.assertEqual(list(log.check().happened), situations)
        self.happens(node().gets().records())  # by one whose log is not there

    def test_the_situations_are_reported(self) -> None:
        self.assertIn("ended-by-another", SITUATIONS)
        total = Report(PROPERTIES)
        self.assertNotIn("happened", total.to_json())
        report = running().orders().ends(key="p1_start_0").check()
        for _ in range(2):
            total.add(Report(PROPERTIES))
            total.happened["ended-by-another"] += report.happened["ended-by-another"]
        both = Report(PROPERTIES)
        both.add(total)
        self.assertEqual(len(both.to_json()["happened"]["ended-by-another"]), 2)
