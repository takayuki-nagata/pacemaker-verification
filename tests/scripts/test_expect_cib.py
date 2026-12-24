# SPDX-License-Identifier: GPL-2.0-or-later
"""Tests of testbed/expect_cib.py on synthetic logs: each check on logs that have the property and
on logs that break it, and what it leaves open."""

from __future__ import annotations

import contextlib
import io
import json
import tempfile
import unittest
from pathlib import Path
from typing import Any

from testbed import expect_cib
from testbed.design_cib import Report
from tests.scripts import logsite

CONFIG = "+  /cib/configuration/crm_config:  @a=1"
STATUS = "+  /cib/status/node_state[@id='1']:  @a=1"
MOVE = "+~ /cib/configuration/constraints/rsc_location[@id='l'] moved to offset 1"
EPOCH = "+  /cib:  @epoch=6, @num_updates=0"
SECOND = 1_000_000_000


class Logs:
    """The logs of the CIB managers of a cluster, one clock for all, a line each 10 ms."""

    def __init__(self) -> None:
        self.t = 0
        self.pid = {"node1": 11, "node2": 12, "node3": 13}
        self.events: list[dict[str, Any]] = []

    def add(self, node: str, msg: str, func: str | None = None) -> Logs:
        self.t += SECOND // 100
        self.events.append({"type": "log", "src": f"{node}/pacemaker-based", "seq": len(self.events),
                            "t": self.t, "pid": self.pid[node], "msg": msg,
                            **logsite.stamp(msg, func)})
        return self

    def start(self, *nodes: str) -> Logs:
        for node in nodes:
            self.add(node, "Changed active directory to /var")
        return self

    def send(self, node: str, number: int) -> Logs:
        return self.add(node, f"Queueing CPG message {number} to all (9 bytes, 9 bytes payload): <x/>")

    def deliver(self, node: str, sender: str, number: int) -> Logs:
        return self.add(node, f"Verified 9-byte CPG message {number} from cib[{self.pid[sender]}]@{sender}"
                              " to cib@<all>")

    def done(self, node: str, v: str, *patch: str, op: str = "cib_modify", rc: int = 0,
             origin: str = "node2", client: str = "crm_attribute") -> Logs:
        for line in patch:
            self.add(node, line, func="cib_perform_op")
        return self.add(node, f"Completed {op} operation for section 'all': OK (rc={rc}, "
                              f"origin={origin}/{client}/1, version={v})")

    def took(self, node: str, old: str, new: str, peer: str, rc: int = 0) -> Logs:
        self.add(node, f"Replaced {old} with {new} from {peer}")
        return self.done(node, old if rc else new, op="cib_replace", rc=rc, origin=peer, client="crmd")

    def check(self) -> Report:
        return expect_cib.check(self.events, "run")


def shared(number: int = 1, *, late: str = STATUS, own: tuple[str, ...] = (STATUS,),
           rc: int = 0, receiver: str = "0.4.9") -> Logs:
    """node1 (0.5.1) and node2 (behind) apply a message of node3, which node1 counts to 0.5.2."""
    logs = Logs().start("node1", "node2", "node3").send("node3", number)
    logs.deliver("node2", "node3", number).done("node2", receiver, *own, rc=rc)
    return logs.deliver("node1", "node3", number).done("node1", "0.5.2", late, rc=rc)


class NotRolledBack(unittest.TestCase):
    def report(self, logs: Logs) -> tuple[int, int, list[str]]:
        r = logs.check()
        return r.judged["not-rolled-back"], r.open["not-rolled-back"], r.violations["not-rolled-back"]

    def test_undone(self) -> None:
        judged, left, found = self.report(shared().took("node2", "0.4.9", "0.5.1", "node1"))
        self.assertEqual((judged, left), (1, 0))
        self.assertEqual(found, ["run node2 seq 10: the copy (0, 5, 1) of node1 undid 1 changes that "
                                 "both made, 0 of the configuration"])
        found = self.report(shared(late=CONFIG).took("node2", "0.4.9", "0.5.1", "node1"))[2]
        self.assertTrue(found[0].endswith("1 of the configuration (crm_attribute)"), found)

    def test_already_so_on_the_receiver(self) -> None:
        """A change that the receiver's older CIB had already is undone as well."""
        self.assertEqual(len(self.report(
            shared(own=()).took("node2", "0.4.9", "0.5.1", "node1"))[2]), 1)

    def test_sender_applies_later(self) -> None:
        logs = Logs().start("node1", "node2", "node3").send("node3", 1)
        logs.deliver("node2", "node3", 1).done("node2", "0.4.9", STATUS)
        logs.took("node2", "0.4.9", "0.5.1", "node1")
        logs.deliver("node1", "node3", 1).done("node1", "0.5.2", STATUS)
        self.assertEqual(len(self.report(logs)[2]), 1)

    def test_kept(self) -> None:
        """The copy has the change; or it changed nothing on the sender; or it failed."""
        for logs in (shared().took("node2", "0.4.9", "0.5.2", "node1"),
                     shared(rc=-6).took("node2", "0.4.9", "0.5.1", "node1")):
            self.assertEqual(self.report(logs), (1, 0, []))
        logs = Logs().start("node1", "node2", "node3").send("node3", 1)
        logs.deliver("node2", "node3", 1).done("node2", "0.4.9", STATUS)
        logs.deliver("node1", "node3", 1).done("node1", "0.5.2")
        self.assertEqual(self.report(logs.took("node2", "0.4.9", "0.5.1", "node1")), (1, 0, []))

    def test_one_side_only(self) -> None:
        """A change that only the receiver applied, as in another part, is lost by design."""
        logs = Logs().start("node1", "node2", "node3").send("node3", 1)
        logs.deliver("node2", "node3", 1).done("node2", "0.4.9", CONFIG)
        logs.took("node2", "0.4.9", "0.5.1", "node1")
        self.assertEqual(self.report(logs), (1, 0, []))
        # nor is one that the receiver had not applied yet
        logs = Logs().start("node1", "node2", "node3").send("node3", 1)
        logs.deliver("node1", "node3", 1).done("node1", "0.5.2", CONFIG)
        logs.took("node2", "0.4.9", "0.5.1", "node1")
        self.assertEqual(self.report(logs), (1, 0, []))

    def test_restarts(self) -> None:
        """What a process before a restart applied does not count, on either side."""
        for node in ("node1", "node2"):
            logs = shared().start(node).took("node2", "0.4.9", "0.5.1", "node1")
            self.assertEqual(self.report(logs), (1, 0, []), node)

    def test_own_copy(self) -> None:
        self.assertEqual(self.report(shared().took("node1", "0.5.2", "0.5.2", "node1")), (0, 0, []))

    def test_undone_once(self) -> None:
        """A second copy as old undoes nothing more."""
        logs = shared().took("node2", "0.4.9", "0.5.1", "node1").took("node2", "0.5.1", "0.5.1", "node1")
        judged, _, found = self.report(logs)
        self.assertEqual((judged, len(found)), (2, 1))

    def test_numbers_used_again(self) -> None:
        """A sender that restarted numbers its messages from 1 again, maybe with the same pid."""
        logs = Logs().start("node1", "node2", "node3").send("node3", 1)
        logs.deliver("node2", "node3", 1).done("node2", "0.4.9", STATUS)
        logs.t += 40 * SECOND
        logs.start("node3").send("node3", 1).deliver("node1", "node3", 1).done("node1", "0.5.2", STATUS)
        self.assertEqual(self.report(logs.took("node2", "0.4.9", "0.5.1", "node1")), (1, 0, []))

    def test_message_not_told(self) -> None:
        """Queued twice shortly before, or never, or no message at all: open, on either side."""
        for lag, told in ((expect_cib.LAG - 1000, False), (expect_cib.LAG + 1000, True)):
            logs = Logs().start("node1", "node2", "node3").send("node3", 1)
            logs.t += lag * 1_000_000
            logs.send("node3", 1).deliver("node2", "node3", 1).done("node2", "0.4.9", STATUS)
            logs.deliver("node1", "node3", 1).done("node1", "0.5.2", STATUS)
            judged, left, found = self.report(logs.took("node2", "0.4.9", "0.5.1", "node1"))
            self.assertEqual((judged, left, len(found)), (1, 0, 1) if told else (0, 1, 0))
        # only the sender's is not told: it was queued again before the sender got it
        logs = Logs().start("node1", "node2", "node3").send("node3", 1)
        logs.deliver("node2", "node3", 1).done("node2", "0.4.9", STATUS).start("node3").send("node3", 1)
        logs.deliver("node1", "node3", 1).done("node1", "0.5.2", STATUS)
        self.assertEqual(self.report(logs.took("node2", "0.4.9", "0.5.1", "node1")), (0, 1, []))
        for node in ("node1", "node2"):  # a completion without a delivery
            logs = Logs().start("node1", "node2", "node3").send("node3", 7).send("node3", 1)
            logs.deliver(node, "node3", 7).done(node, "0.4.8")  # its message is not the next one's
            for n, v in (("node2", "0.4.9"), ("node1", "0.5.2")):
                if n != node:
                    logs.deliver(n, "node3", 1)
                logs.done(n, v, STATUS)
            self.assertEqual(self.report(logs.took("node2", "0.4.9", "0.5.1", "node1")), (0, 1, []))

        # only the receiver's: the sender got it when the first was long gone
        logs = Logs().start("node1", "node2", "node3").send("node3", 1).send("node3", 1)
        logs.deliver("node2", "node3", 1).done("node2", "0.4.9", STATUS)
        logs.t += expect_cib.LAG * 1_000_000
        logs.deliver("node1", "node3", 1).done("node1", "0.5.2", STATUS)
        self.assertEqual(self.report(logs.took("node2", "0.4.9", "0.5.1", "node1")), (0, 1, []))

    def test_told_loss_beside_one_not_told(self) -> None:
        logs = shared()
        logs.done("node2", "0.4.10", STATUS)  # no message
        self.assertEqual(self.report(logs.took("node2", "0.4.10", "0.5.1", "node1"))[:2], (1, 0))

    def test_not_told_elsewhere(self) -> None:
        """A message that is not told leaves nothing open when the sender has no such change."""
        logs = shared(late=STATUS).done("node2", "0.4.10", STATUS)
        self.assertEqual(self.report(logs.took("node2", "0.4.10", "0.5.2", "node1")), (1, 0, []))

    def test_versions_across_epochs(self) -> None:
        logs = Logs().start("node1", "node2", "node3").send("node3", 1)
        logs.deliver("node2", "node3", 1).done("node2", "0.4.9", CONFIG)
        logs.deliver("node1", "node3", 1).done("node1", "0.42.0", CONFIG)
        self.assertEqual(len(self.report(logs.took("node2", "0.4.9", "0.41.2", "node1"))[2]), 1)

    def test_after_the_copy(self) -> None:
        """What the receiver applies after the copy is not undone; a restart of the sender after it
        does not hide a loss."""
        logs = Logs().start("node1", "node2", "node3").send("node3", 1)
        logs.took("node2", "0.4.9", "0.5.1", "node1")
        logs.deliver("node2", "node3", 1).done("node2", "0.5.2", STATUS)
        logs.deliver("node1", "node3", 1).done("node1", "0.5.2", STATUS)
        self.assertEqual(self.report(logs), (1, 0, []))
        logs = shared().took("node2", "0.4.9", "0.5.1", "node1").start("node1")
        self.assertEqual(len(self.report(logs)[2]), 1)

    def test_replacement_that_fails(self) -> None:
        logs = shared().took("node2", "0.4.9", "0.5.1", "node1", rc=-203)
        self.assertEqual(self.report(logs), (0, 0, []))

    def test_operations(self) -> None:
        for op, count in (("cib_create", 1), ("cib_delete", 1), ("cib_replace", 0)):
            logs = Logs().start("node1", "node2", "node3").send("node3", 1)
            logs.deliver("node2", "node3", 1).done("node2", "0.4.9", STATUS, op=op)
            logs.deliver("node1", "node3", 1).done("node1", "0.5.2", STATUS, op=op)
            found = self.report(logs.took("node2", "0.4.9", "0.5.1", "node1"))[2]
            self.assertEqual(len(found), count, op)

    def test_commits(self) -> None:
        """A commit changed what its requests changed: its own patchset may have only moves that
        none of them made (finding F-0014)."""
        def commit(asked: list[tuple[str, ...]]) -> Logs:
            logs = Logs().start("node1", "node2", "node3").send("node3", 1)
            for node, v in (("node2", "0.4.9"), ("node1", "0.6.0")):
                logs.deliver(node, "node3", 1)
                for patch in asked:
                    logs.done(node, v, *patch, origin="local")
                logs.done(node, v, EPOCH, MOVE, op="cib_commit_transact")
            return logs.took("node2", "0.4.9", "0.5.1", "node1")
        self.assertEqual(self.report(commit([(), ()])), (1, 0, []))
        self.assertEqual(self.report(commit([])), (0, 1, []))
        self.assertIn(" 0 of the configuration", self.report(commit([(STATUS,), ()]))[2][0])
        self.assertIn(" 1 of the configuration", self.report(commit([(STATUS,), (CONFIG,)]))[2][0])

    def test_order_of_events(self) -> None:
        """The lines of a node are read by their number, in whatever order the trace has them."""
        logs = shared().took("node2", "0.4.9", "0.5.1", "node1")
        logs.events.reverse()
        self.assertEqual(len(self.report(logs)[2]), 1)


class EpochAsked(unittest.TestCase):
    def report(self, logs: Logs) -> tuple[int, int, list[str]]:
        r = logs.check()
        return r.judged["epoch-asked"], r.open["epoch-asked"], r.violations["epoch-asked"]

    def held(self) -> Logs:
        return Logs().start("node1").done("node1", "0.5.1", STATUS)

    def test_requests(self) -> None:
        self.assertEqual(self.report(self.held().done("node1", "0.6.0", EPOCH, CONFIG)), (1, 0, []))
        self.assertEqual(self.report(self.held().done("node1", "0.5.2", STATUS)), (0, 0, []))
        for patch in ((EPOCH, STATUS), (EPOCH, MOVE, STATUS)):
            judged, _, found = self.report(self.held().done("node1", "0.6.0", *patch))
            self.assertEqual((judged, len(found)), (1, 1))
        self.assertEqual(found, ["run node1 seq 6: cib_modify of node2/crm_attribute from (0, 5, 1) to "
                                 "(0, 6, 0) without a change of the configuration"])

    def commit(self, *asked: str) -> Logs:
        logs = self.held()
        for patch in asked:
            logs.done("node1", "0.5.2", patch, origin="local")
        return logs.done("node1", "0.6.0", EPOCH, MOVE, STATUS, op="cib_commit_transact")

    def test_commits(self) -> None:
        self.assertEqual(self.report(self.commit(STATUS, CONFIG)), (1, 0, []))
        self.assertEqual(len(self.report(self.commit(STATUS))[2]), 1)
        self.assertEqual(len(self.report(self.commit(STATUS, MOVE))[2]), 1)
        # nor does the patchset of the request before
        logs = self.held().done("node1", "0.6.0", EPOCH, CONFIG).done("node1", "0.7.0", STATUS)
        self.assertEqual(len(self.report(logs)[2]), 1)
        # what an earlier transaction asked for does not count
        logs = self.commit(CONFIG).done("node1", "0.6.1", STATUS, origin="local")
        logs.done("node1", "0.7.0", EPOCH, STATUS, op="cib_commit_transact")
        self.assertEqual(len(self.report(logs)[2]), 1)

    def test_replacement_in_a_transaction(self) -> None:
        """It is no copy of a peer's CIB, and the commit is judged like any other."""
        logs = self.held().add("node1", "Replaced 0.5.1 with 0.5.2 from (null)")
        logs.done("node1", "0.5.2", STATUS, op="cib_replace", origin="local")
        logs.done("node1", "0.6.0", EPOCH, STATUS, op="cib_commit_transact")
        self.assertEqual(len(self.report(logs)[2]), 1)
        self.assertEqual(logs.check().judged["not-rolled-back"], 0)

    def test_not_judged(self) -> None:
        self.assertEqual(self.report(self.commit()), (0, 1, []))
        # one that brings a version; the first of a process, whose version before is not known
        logs = self.held().done("node1", "0.9.0", op="cib_replace").done("node1", "0.10.0", op="cib_upgrade")
        self.assertEqual(self.report(logs), (0, 0, []))
        logs = self.held().start("node1").done("node1", "0.6.0", STATUS)
        self.assertEqual(self.report(logs), (0, 0, []))


class CommandLine(unittest.TestCase):
    def test_runs(self) -> None:
        good, bad = EpochAsked().held(), shared().took("node2", "0.4.9", "0.5.1", "node1")
        bad.events.append({"type": "op-start", "src": "driver", "seq": 0, "t": 0})
        with tempfile.TemporaryDirectory() as tmp:
            dirs = []
            for name, logs in (("good", good), ("bad", bad)):
                d = Path(tmp) / name
                d.mkdir()
                (d / "events.jsonl").write_text("".join(json.dumps(e) + "\n" for e in logs.events))
                dirs.append(str(d))
            for runs, rc in ((dirs[:1], 0), (dirs, 1)):
                out = io.StringIO()
                with contextlib.redirect_stdout(out):
                    self.assertEqual(expect_cib.main(runs), rc)
                got = json.loads(out.getvalue())
                self.assertEqual(sorted(got), sorted(expect_cib.PROPERTIES))
                self.assertEqual(len(got["not-rolled-back"]["violations"]), rc)


if __name__ == "__main__":
    unittest.main()
