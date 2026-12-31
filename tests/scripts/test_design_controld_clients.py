# SPDX-License-Identifier: GPL-2.0-or-later
"""Tests of the part of testbed/design_controld.py that checks what clients ask of the controllers
(design_controld_clients.py), on the synthetic logs of tests/scripts/test_design_controld_logs.py."""

from __future__ import annotations

import unittest

from testbed.design_cib import Report
from testbed.design_controld_clients import KINDS, PROPERTIES
from testbed.logcat import SITES
from tests.scripts.test_design_controld_logs import Log, LogCase
from tests.scripts.test_design_controld_orders import Run, node


class Asked(Run):
    """The log of a node with the lines of what clients ask for."""

    def drops(self, rsc: str = "p1", sys: str = "crm_resource", user: str = " as root") -> Asked:
        self.add(f"Removing resource {rsc} from executor for {sys}{user}")
        return self

    def waits(self, rsc: str = "p1") -> Asked:
        self.add(f"Deletion of resource '{rsc}' from executor is pending")
        return self

    def tells(self, rsc: str = "p1", sys: str = "crm_resource", no: str = "") -> Asked:
        self.add(f"Notifying {sys} on node3 that {rsc} was{no} deleted")
        return self

    def marks(self, rsc: str = "p1", sys: str = "crm_resource") -> Asked:
        self.add(f"Triggering a refresh after {sys} cleaned {rsc}")
        return self

    def answers(self, rsc: str = "p1", no: str = "") -> Asked:
        return self.tells(rsc, no=no).marks(rsc)

    def begins(self, task: str = "start", rsc: str = "p1") -> Asked:
        self.asks(rsc).gets(task, rsc).records(task, rsc)
        return self

    def omits(self, key: str = "p1_start_0") -> Asked:
        self.add(f"Not recording {key} result in CIB because resource information was removed since it was initiated")
        return self

    def erases(self, key: str = "p1_start_0", rsc: str = "p1") -> Asked:
        self.add(f"Deletion of resource '{rsc}' complete after {key}")
        return self

    def ends_erased(self) -> Asked:
        self.omits().result("start")
        return self.erases()

    def over(self) -> Asked:
        """Something more, so that what comes before is judged."""
        self.wait(1000).takes("I_NULL", self.state)
        return self

    state = "S_NOT_DC"


def asked(log: Log | None = None) -> Asked:
    out = Asked()
    out.__dict__.update((log or node()).__dict__)
    return out


class ClientsTest(LogCase):
    def happens(self, log: Log, *situations: str) -> Report:
        report = self.fine(log)
        self.assertEqual(set(report.happened), set(situations))
        return report

    def test_the_kinds_are_listed(self) -> None:
        self.assertLessEqual(KINDS, {s.kind for s in SITES})

    def test_an_erasure(self) -> None:
        report = self.happens(asked().drops().answers().over())
        self.assertEqual((report.judged["erase-taken"], report.judged["erase-seen"]), (2, 2))
        self.assertEqual({p: report.open[p] for p in PROPERTIES if report.open[p]}, {})
        # of a resource that the executor does not have; that it could not drop; that the DC asked for
        self.happens(asked().answers().over())
        self.happens(asked().drops(user="").answers(no=" not").over())
        self.happens(asked().drops(sys="tengine", user="").tells(sys="tengine").over())

    def test_an_erasure_that_waits(self) -> None:
        log = asked().begins().drops().waits().ends_erased().answers().over()
        report = self.happens(log, "erase-waits")
        self.assertGreater(report.judged["erased-result"], 1)
        self.assertIn("p1, for p1_start_0", report.happened["erase-waits"][0])
        self.broken(asked().drops().waits(), "erase-taken", "nothing is under way")
        self.broken(asked().begins().drops("p2").waits(), "erase-taken", "but dropped p2")
        self.broken(asked().begins().waits(), "erase-taken", "but dropped None")
        self.broken(asked().begins().drops().waits().ends_erased().over(), "erase-taken", "1 earlier")
        # the first run of a repeated operation
        log = asked()
        log.add("Requesting local execution of monitor operation for p1 on node1 | "
                "transition_key=5:1:0:u op_key=p1_monitor_10000", "Recording pending 10s-interval monitor for p1 on "
                "node1 in the CIB")
        report = self.happens(log.drops().waits(), "erase-waits")
        self.assertIn("p1_monitor_10000", report.happened["erase-waits"][0])
        self.assertEqual(report.open["erase-taken"], 1)  # never answered

    def test_a_second_request(self) -> None:
        self.happens(asked().begins().drops().waits().answers().answers().over(), "erase-waits", "erased-underway")
        self.broken(asked().begins().drops().waits().answers().over(), "erase-taken", "1 earlier requests to erase p1")

    def test_erase_taken(self) -> None:
        self.broken(asked().drops().over(), "erase-taken", "fsa-input follows as p1 was dropped")
        self.broken(asked().drops().answers("p2"), "erase-taken", "answers for p2")
        self.broken(asked().answers(no=" not"), "erase-taken", "which was not dropped")
        # the end of the operation may be on its way
        report = self.happens(asked().begins().drops().answers(), "erased-underway")
        self.assertEqual(report.open["erase-taken"], 1)

    def test_all_that_a_node_has(self) -> None:
        log = asked().begins()
        log.add("Clearing resource history on node node1")
        self.happens(log.drops("p2").drops().waits().over())
        self.broken(log.drops().over(), "erase-taken", "p1 was dropped")

    def test_all_that_a_node_has_answers_those_that_wait(self) -> None:
        def log() -> Asked:
            out = asked().begins().drops().waits()
            out.add("Clearing resource history on node node1")
            return out.drops()
        self.assertEqual(self.happens(log().answers().over(), "erase-waits", "erased-underway").open["erase-taken"], 0)
        self.broken(log().over(), "erase-taken", "1 earlier requests to erase p1")
        self.broken(log().drops("p2").over(), "erase-taken", "1 earlier requests to erase p1")

    def test_later_runs_of_a_repeated_operation(self) -> None:
        log = asked()
        log.add("Requesting local execution of monitor operation for f on node1 | "
                "transition_key=5:1:0:u op_key=f_monitor_10000", "Recording pending 10s-interval monitor for f on "
                "node1 in the CIB")
        log.result(text="Result of monitor operation for f on node1: ok | graph action confirmed; call=9 "
                   "key=f_monitor_10000 rc=0")
        report = self.happens(log.drops("f").waits("f"), "erase-waits")
        self.assertEqual(report.open["erase-taken"], 2)  # why it waits, and the answer

    def test_what_is_not_recorded_as_pending(self) -> None:
        log = asked()
        log.gets("notify")
        self.happens(log.drops().waits(), "erase-waits")

    def test_a_migration(self) -> None:
        log = asked()
        log.gets("migrate_to").records("migrate_to")
        log.drops().waits().omits("p1_migrate_to_0").result("migrate_to")
        self.happens(log.erases("p1_migrate_to_0").answers().over(), "erase-waits")

    def test_a_later_process(self) -> None:
        def log() -> Asked:
            return asked(node().starts())
        report = self.happens(log().drops().waits(), "erase-waits")
        self.assertEqual(report.open["erase-taken"], 2)
        report = self.fine(log().omits().erases())
        self.assertEqual(report.open["erased-result"], 2)

    def test_an_answer_for_another_resource(self) -> None:
        self.broken(asked().begins().drops().waits().answers().answers("p2"), "erase-taken", "1 earlier")

    def test_erase_seen(self) -> None:
        self.broken(asked().drops().tells().over(), "erase-seen", "no erase-marked of p1")
        self.broken(asked().drops().tells().marks("p2"), "erase-seen", "no erase-marked of p1")
        self.broken(asked().marks(sys="tengine"), "erase-seen", "as the DC had p1 erased")
        self.assertEqual(self.happens(asked().drops().tells()).open["erase-seen"], 1)

    def test_erased_result(self) -> None:
        self.broken(asked().begins().omits(), "erased-result", "dropped no p1")
        self.broken(asked().begins().drops().waits().omits().over(), "erased-result", "no erase-complete of p1")
        self.broken(asked().erases(), "erased-result", "did not have dropped")
        # erased between the end and its handling
        late = "Unable to record p1_start_0 result in CIB: No resource information"
        self.fine(asked().begins().drops().answers().add(late), "erased-result")
        self.broken(asked().begins().add(late), "erased-result", "cannot record p1_start_0")

    def test_registered_anew(self) -> None:
        log = asked().begins().drops().waits()
        self.happens(log.gets("monitor"), "erase-waits", "registered-anew")

    def test_unregistered(self) -> None:
        log = asked()
        log.asks()
        log.drops().answers()
        log.gets("start").records("start")
        log.add("Could not initiate start action for resource p1 locally: No such device | rc=19",
                "Unable to record p1_start_0 result in CIB: No resource information")
        failed = asked(log.result("start")).add("Resetting the current action list")
        report = self.happens(failed.takes("I_FAIL", "S_NOT_DC", "do_lrm_rsc_op", "S_RECOVERY"), "begun-unregistered")
        self.assertEqual(report.judged["unregistered"], 2)

    def test_unregistered_broken(self) -> None:
        lacks = "Could not initiate start action for resource p1 locally: No such device | rc=19"
        self.broken(asked().begins().add(lacks), "unregistered", "the executor lacks p1")
        self.broken(asked().takes("I_FAIL", "S_NOT_DC", "do_lrm_rsc_op", "S_RECOVERY"), "raised", "without a cause")
        log = asked().drops().answers().begins().add(lacks)
        for _ in range(8):
            log.wait(1000).takes("I_NULL", "S_NOT_DC")
        self.broken(log, "unregistered", "I_FAIL by do_lrm_rsc_op does not come")
        other = "Could not initiate start action for resource p1 locally: Broken pipe | rc=32"
        failed = asked().begins().add(other).takes("I_FAIL", "S_NOT_DC", "do_lrm_rsc_op", "S_RECOVERY")
        self.assertEqual(self.happens(failed).open["unregistered"], 1)

    def test_forget(self) -> None:
        def removed(what: str) -> str:
            return f"Removed 1 inactive node with {what} from the membership cache"
        self.broken(asked().add(removed("uname=node2")), "forget", "forgets node2, which is active")
        self.assertEqual(self.fine(asked().add(removed("uname=node3")), "forget").open["forget"], 0)
        self.assertEqual(self.fine(asked().add(removed("id=3"))).open["forget"], 1)
        kept = "No inactive cluster nodes with uname=node2 to remove from the membership cache"
        self.assertEqual(self.fine(asked().add(kept)).open["forget"], 1)


if __name__ == "__main__":
    unittest.main()
