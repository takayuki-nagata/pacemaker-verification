# SPDX-License-Identifier: GPL-2.0-or-later
"""Tests of testbed/design_cib.py on synthetic logs, each check on a log that has the property and
on one that breaks it, and of its table against upstream's and the Lean module's."""

from __future__ import annotations

import contextlib
import io
import json
import re
import shutil
import subprocess
import tempfile
import unittest
from pathlib import Path
from typing import Any

from testbed import design_cib
from testbed.design_cib import PROPERTIES, STATES, TABLE, Report
from tests.scripts import logsite

ROOT = Path(__file__).resolve().parents[2]
MATRIX = ROOT / "upstream/pacemaker/daemons/controld/controld_matrix.c"
BASED, CONTROLD = "pacemaker-based", "pacemaker-controld"
CONFIG = "+  /cib/configuration/crm_config:  @a=1"
STATUS = "+  /cib/status/node_state[@id='1']:  @a=1"


class Log:
    """The log of node1, a line each `step` ms."""

    def __init__(self) -> None:
        self.step = 100
        self.events: list[dict[str, Any]] = []

    def add(self, msg: str, daemon: str = BASED, func: str | None = None, dt: int = 0) -> Log:
        seq = len(self.events)
        t = (self.events[-1]["t"] if self.events else 0) + (dt or self.step) * 1_000_000
        self.events.append({"type": "log", "src": f"node1/{daemon}", "seq": seq, "t": t, "msg": msg,
                            **logsite.stamp(msg, func)})
        return self

    def start(self, daemon: str = BASED) -> Log:
        return self.add("Changed active directory to /var", daemon)

    def wrote(self, v: str) -> Log:
        return self.add(f"Wrote version {v}.0 of the CIB to disk (digest: d)")

    def done(self, op: str, v: str, *patch: str, rc: int = 0, origin: str = "node2",
             client: str = "crmd") -> Log:
        for line in patch:
            self.add(line, func="cib_perform_op")
        return self.add(f"Completed {op} operation for section 'all': OK (rc={rc}, "
                        f"origin={origin}/{client}/1, version={v})")

    def replaced(self, old: str, new: str) -> Log:
        return self.add(f"Replaced {old} with {new} from node2")

    def refused(self, new: str, cur: str) -> Log:
        return self.add(f"Replacement {new} from node2 not applied to {cur}: current epoch is greater "
                        "than the replacement")

    def to(self, a: str, b: str, by: str) -> Log:
        return self.add(f"State transition {a} -> {b} | input={by} cause=C origin=f", CONTROLD)

    def join(self, msg: str) -> Log:
        return self.add(msg, CONTROLD)

    def round(self) -> Log:
        return self.join("Starting new join round join-2")

    def accept(self, node: str, form: str = "") -> Log:
        return self.join(f"Accepting join-2 request from {node} {form}| ref=r")

    def finalize(self, source: str) -> Log:
        return self.join(f"Finalizing join-2 for 2 nodes (sync'ing {source})")

    def check(self) -> Report:
        return design_cib.check(self.events)


def running() -> Log:
    """A CIB manager at 0.5.1 that has written its CIB."""
    return Log().start().wrote("0.5").done("cib_modify", "0.5.1", STATUS)


FIRST = "(with first CIB generation) "


def better(than: str) -> str:
    return f"(with better CIB generation than current best from {than}) "


class DesignTest(unittest.TestCase):
    def broken(self, log: Log) -> set[str]:
        return {p for p, v in log.check().violations.items() if v}

    def judged(self, log: Log, prop: str) -> int:
        report = log.check()
        self.assertEqual({p: v for p, v in report.violations.items() if v}, {})
        return report.judged[prop]

    def test_counts(self) -> None:
        log = running().done("cib_modify", "0.5.2", STATUS).done("cib_delete", "0.5.2")
        log.done("cib_modify", "0.6.0", CONFIG).wrote("0.6")
        self.assertEqual(self.judged(log, "counted"), 3)
        self.assertEqual(self.broken(running().done("cib_modify", "0.5.3", STATUS)), {"counted"})
        self.assertEqual(self.broken(running().done("cib_modify", "0.5.2")), {"counted"})
        self.assertEqual(self.broken(running().done("cib_modify", "0.5.2", CONFIG)), {"counted"})

    def test_version_kept(self) -> None:
        self.assertEqual(self.broken(running().done("cib_upgrade", "0.4.0")), {"version-kept"})
        # a new process may start from a lower version, though the pid may be the same
        log = running().start().wrote("0.5").done("cib_modify", "0.5.1", STATUS)
        self.assertEqual(self.judged(log, "version-kept"), 0)

    def test_commit(self) -> None:
        log = running().done("cib_modify", "0.5.2", STATUS, origin="local")
        log.done("cib_commit_transact", "0.5.3", STATUS).wrote("0.5")
        log.done("cib_commit_transact", "0.5.3").wrote("0.5")
        log.done("cib_commit_transact", "0.7.0", CONFIG).wrote("0.7")
        self.assertEqual(self.judged(log, "commit-counted"), 3)
        for v, patch in (("0.5.2", [STATUS]), ("0.6.0", [CONFIG]), ("0.5.2", [])):
            log = running().done("cib_commit_transact", v, *patch).wrote("0.6" if v == "0.6.0" else "0.5")
            self.assertEqual(self.broken(log), {"commit-counted"}, v)

    def test_commit_after_a_refusal_is_open(self) -> None:
        log = running().refused("0.4.0", "0.5.1").done("cib_commit_transact", "0.6.0", STATUS).wrote("0.6")
        report = log.check()
        self.assertEqual(report.open["commit-counted"], 1)
        self.assertEqual(self.broken(log), set())
        log.done("cib_commit_transact", "0.6.1", STATUS).wrote("0.6")
        self.assertEqual(self.broken(log), {"commit-counted"})

    def test_failures(self) -> None:
        self.assertEqual(self.judged(running().done("cib_modify", "0.5.1", rc=-6), "failure-keeps"), 1)
        self.assertEqual(self.broken(running().done("cib_modify", "0.5.2", rc=-6)), {"failure-keeps"})
        self.assertEqual(self.broken(running().done("cib_modify", "0.5.1", rc=-22)), {"missing"})
        self.assertEqual(self.broken(running().done("cib_delete", "0.5.1", rc=-6)), {"missing"})

    def test_replacements(self) -> None:
        log = running().replaced("0.5.1", "0.5.1").done("cib_replace", "0.5.1").wrote("0.5")
        log.refused("0.4.9", "0.5.1")
        self.assertEqual(self.judged(log, "replaced"), 5)
        self.assertEqual(self.broken(running().refused("0.5.2", "0.5.1")), {"replaced"})
        self.assertEqual(self.broken(running().refused("0.4.0", "0.5.0")), {"replaced"})
        self.assertEqual(self.broken(running().replaced("0.5.1", "0.4.0")), {"replaced"})
        log = running().replaced("0.5.1", "0.6.0").done("cib_replace", "0.7.0").wrote("0.6")
        self.assertEqual(self.broken(log), {"replaced"})
        # a replacement by a client or of a section is not judged as a copy
        log = running().replaced("0.5.1", "0.6.0").done("cib_replace", "0.7.0", CONFIG, client="cibadmin")
        log.done("cib_modify", "0.7.1", STATUS).done("cib_replace", "0.8.0", CONFIG).wrote("0.8")
        self.assertEqual(self.broken(log), set())
        self.assertEqual(log.check().open["replaced"], 2)
        # nor is it with no line of its own, but it does not lower the version
        self.assertEqual(self.broken(running().done("cib_replace", "0.4.0").wrote("0.4")), {"version-kept"})
        # one that is refused after all leaves the version there was
        log = running().replaced("0.5.1", "0.7.0").done("cib_replace", "0.5.1", rc=-203)
        self.assertEqual(self.broken(copied(log).done("cib_modify", "0.5.2", STATUS)), set())
        self.assertEqual(self.broken(log.done("cib_modify", "0.6.0", CONFIG).wrote("0.7")), {"written"})
        self.assertEqual(self.broken(running().done("cib_replace", "0.5.9", rc=-205)), {"failure-keeps"})
        # before the first version is known, only the line itself is judged
        self.assertEqual(self.judged(Log().start().replaced("0.4.0", "0.5.0"), "replaced"), 1)
        for rc in (0, -205):
            self.assertEqual(self.judged(Log().start().done("cib_replace", "0.5.0", rc=rc), "version-kept"), 0)
        # a refused replacement is a failure of the operation, too, and no cause of a write
        log = running().refused("0.4.0", "0.5.1").done("cib_replace", "0.5.1", rc=-205)
        self.assertEqual(self.judged(log, "replaced"), 2)
        self.assertEqual(log.check().open["write-pending"], 0)

    def test_writes(self) -> None:
        # a commit that changes nothing is written too
        silent = running().done("cib_commit_transact", "0.5.1").done("cib_modify", "0.5.2", STATUS)
        self.assertEqual(self.broken(silent), set())  # open: the log ends too soon
        self.assertEqual(silent.check().open["write-pending"], 1)
        silent.step = 1000
        for v in ("0.5.3", "0.5.4", "0.5.5", "0.5.6"):
            silent.done("cib_modify", v, STATUS)
        self.assertEqual(self.broken(silent), {"write-pending"})
        self.assertEqual(silent.start().check().judged["write-pending"], 2)  # at a restart, too
        self.assertEqual(self.broken(silent), {"write-pending"})
        self.assertEqual(self.broken(running().wrote("0.5")), {"write-pending"})  # nothing made it
        # many causes make no more than the write under way and the next
        log = running()
        for v in ("0.6.0", "0.7.0", "0.8.0"):
            log.done("cib_modify", v, CONFIG)
        log.wrote("0.6").wrote("0.8")
        self.assertEqual(self.judged(log, "write-pending"), 3)
        self.assertEqual(self.broken(log.wrote("0.8")), {"write-pending"})
        # a write that comes late, though for another cause; a silence may be a stopped process
        for busy, broken in ((True, {"write-pending"}), (False, set())):
            log = running().done("cib_modify", "0.6.0", CONFIG)
            log.step = 1000
            for n in range(1, 7 if busy else 1):
                log.done("cib_modify", f"0.6.{n}", STATUS)
            log.add("Wrote version 0.6.0 of the CIB to disk (digest: d)", dt=60_000)
            self.assertEqual(self.broken(log), broken)
        # none follows a failed write
        log = running().done("cib_modify", "0.6.0", CONFIG).add("Disabling disk writes after fork failure: e")
        log.step = 1000
        for n in range(1, 9):
            log.done("cib_modify", f"0.6.{n}", STATUS)
        self.assertEqual(self.broken(log), set())
        # but one does after a writer that a signal ended
        log = running().done("cib_modify", "0.6.0", CONFIG)
        log.add("CIB writer: process 7 terminated with signal 9 (Killed)")
        log.step = 1000
        for n in range(1, 9):
            log.done("cib_modify", f"0.6.{n}", STATUS)
        self.assertEqual(self.broken(log), {"write-pending"})
        # an upgrade is written, whatever it changed
        self.assertEqual(self.broken(running().done("cib_upgrade", "0.5.2", STATUS).wrote("0.5")), set())
        # a process that logs no version leaves it open
        log = Log().start()
        log.step = 1000
        for _ in range(8):
            log.add("x", func="f")
        self.assertEqual(self.broken(log), set())
        self.assertEqual(log.check().open["write-pending"], 1)
        log = running().done("cib_modify", "0.6.0", CONFIG).wrote("0.7")
        self.assertEqual(self.broken(log), {"written"})
        # nor may a write go back to a version replaced before the last one
        log = running().done("cib_modify", "0.6.0", CONFIG).wrote("0.6")
        log.done("cib_commit_transact", "0.6.2", STATUS)
        self.assertEqual(self.broken(copied(log).wrote("0.6")), set())
        self.assertEqual(self.broken(log.wrote("0.5")), {"written"})

    def test_starts(self) -> None:
        log = running().done("cib_modify", "0.6.0", CONFIG).wrote("0.6").start()
        self.assertEqual(self.judged(copied(log).wrote("0.6"), "started"), 1)
        # the last write may not have been put in place
        self.assertEqual(self.judged(copied(log).wrote("0.5"), "started"), 1)
        self.assertEqual(self.broken(copied(log).wrote("0.4")), {"started"})
        # but it is once the process has run on
        old = running().done("cib_modify", "0.6.0", CONFIG).wrote("0.6")
        old.step = 1000
        for n in range(1, 7):
            old.done("cib_modify", f"0.6.{n}", STATUS)
        old.step = 100
        self.assertEqual(self.broken(old.start().wrote("0.5")), {"started"})
        # a process that dies before its first write does not tell that the last one is in place
        self.assertEqual(self.broken(copied(log).start().wrote("0.5")), set())
        # of the versions written, only the last two may be there
        many = copied(log).wrote("0.6").done("cib_modify", "0.7.0", CONFIG).wrote("0.7").start()
        self.assertEqual(self.broken(many.wrote("0.5")), {"started"})
        unusable = copied(log).add("Primary configuration corrupt or unusable, trying backups in /d")
        self.assertEqual(self.judged(unusable.wrote("0.0"), "started"), 0)

    def offer(self, held: tuple[str, ...], best: str, gap: int = 2000, second: int = 0,
              answers: tuple[int, ...] = (0,)) -> Report:
        """node1, the DC, held each version of `held` for `gap` ms, answered its own offer when it
        held those at `answers` (from the last), and accepted with version `best`."""
        log, at = Log().start().start(CONTROLD).round(), 0
        for i, v in enumerate(held):
            log.add(f"Completed cib_modify operation for section 'all': OK (rc=0, origin=node2/crmd/1, "
                    f"version={v})", dt=gap)
            if len(held) - 1 - i in answers:
                log.add("Respond to join offer join-2 from node1", CONTROLD, dt=1)
                at = log.events[-1]["t"] // 10**9
        log.join(f"Accepting join-2 request from node1 {FIRST}| ref=join_request-crmd-{at + second}-7")
        a, e, n = best.split(".")
        log.finalize("from local CIB")
        log.add(f'Requested CIB version   <generation_tuple admin_epoch="{a}" epoch="{e}" '
                f'num_updates="{n}"/>', CONTROLD, func="do_dc_join_finalize")
        return log.check()

    def test_the_version_of_an_offer(self) -> None:
        held = ("0.1.1", "0.1.2", "0.1.3")
        for what, report, want in (
                ("the one at the answer", self.offer(held, "0.1.3"), (1, 0, 0)),
                ("the one before the last update", self.offer(held, "0.1.2", answers=(1,)), (1, 0, 0)),
                ("the one at the acceptance", self.offer(held, "0.1.3", answers=(1,)), (1, 0, 1)),
                ("an older one", self.offer(held, "0.1.1"), (1, 0, 1)),
                ("one just before the answer", self.offer(held, "0.1.2", gap=300), (0, 1, 0)),
                ("one of two answers", self.offer(held, "0.1.2", gap=10, answers=(1, 0)), (0, 1, 0)),
                ("no answer in that second", self.offer(held, "0.1.3", second=5), (0, 1, 0)),
                ("no version known", self.offer((), "0.1.3"), (0, 1, 0))):
            with self.subTest(what):
                p = "offer-version"
                self.assertEqual((report.judged[p], report.open[p], len(report.violations[p])), want)

    def test_join(self) -> None:
        log = Log().start(CONTROLD).round().accept("node1", FIRST).accept("node2", better("node1"))
        log.accept("node3").finalize("CIB from node2")
        self.assertEqual(self.judged(log, "best-offer"), 3)
        self.assertEqual(self.judged(log, "finalized"), 1)
        # an offer to one node keeps the best, a new round and a new process forget it
        kept = copied(log).accept("node3", FIRST)
        self.assertEqual(self.broken(kept), {"best-offer"})
        self.assertEqual(self.broken(copied(log).round().accept("node3", FIRST)), set())
        self.assertEqual(self.broken(copied(log).start(CONTROLD).accept("node3", FIRST)), set())
        self.assertEqual(self.broken(copied(log).accept("node3", better("node1"))), {"best-offer"})
        self.assertEqual(self.broken(copied(log).round().accept("node3")), {"best-offer"})
        self.assertEqual(self.broken(copied(log).finalize("from local CIB")), {"finalized"})
        self.assertEqual(self.broken(Log().finalize("from local CIB")), set())

    def test_transitions(self) -> None:
        log = Log().to("S_IDLE", "S_INTEGRATION", "I_NODE_JOIN").finalize("from local CIB")
        log.to("S_IDLE", "S_POLICY_ENGINE", "I_PE_CALC").to("S_STARTING", "S_PENDING", "I_PENDING")
        self.assertEqual(self.judged(log, "table"), 2)
        self.assertEqual(self.broken(Log().to("S_IDLE", "S_ELECTION", "I_NODE_JOIN")), {"table"})
        won = Log().to("S_ELECTION", "S_INTEGRATION", "I_ELECTION_DC")
        for start, broken in ((copied(won).round(), set()), (won, {"table"})):
            start.to("S_INTEGRATION", "S_FINALIZE_JOIN", "I_INTEGRATED").finalize("from local CIB")
            self.assertEqual(self.broken(start), broken)

    def test_other_lines_are_not_read(self) -> None:
        log = running()
        log.events += [{"type": "log", "src": "node1/pacemaker-attrd", "seq": 99, "t": 0, "msg": "x"},
                       {"type": "power", "src": "driver", "t": 0},
                       {"type": "log", "src": f"node1/{BASED}", "seq": 98, "t": log.events[-1]["t"],
                        "msg": "x", "func": "f", "loc": "f.c:1"}]
        self.assertEqual(self.broken(log), set())

    def test_main(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            for name, log in (("good", running()), ("bad", running().done("cib_modify", "0.5.9", STATUS))):
                (Path(tmp) / name).mkdir()
                (Path(tmp) / name / "events.jsonl").write_text(
                    "".join(json.dumps(e) + "\n" for e in log.events))
            for args, status in ((["good"], 0), (["good", "bad"], 1)):
                out = []
                for jobs in ("1", "2"):
                    text = io.StringIO()
                    with contextlib.redirect_stdout(text):
                        got = design_cib.main([*(f"{tmp}/{a}" for a in args), "--jobs", jobs])
                    self.assertEqual(got, status)
                    out.append(json.loads(text.getvalue()))
                self.assertEqual(out[0], out[1])
                self.assertEqual(set(out[0]), set(PROPERTIES))
            self.assertIn("bad node1 seq", out[0]["counted"]["violations"][0])


def copied(log: Log) -> Log:
    new = Log()
    new.events = [dict(e) for e in log.events]
    return new


def upstream_table() -> dict[tuple[str, str], tuple[str, str]]:
    """TABLE as controld_matrix.c has it: the next states, and of the actions, those of the join."""
    states, actions = MATRIX.read_text(encoding="utf-8").split("fsa_actions[", 1)
    names = {"A_DC_JOIN_OFFER_ALL": "offerAll", "A_DC_JOIN_OFFER_ONE": "offerOne",
             "A_DC_JOIN_PROCESS_REQ": "processRequest", "A_DC_JOIN_FINALIZE": "finalize"}
    out = {}
    for i in {i for _, i in TABLE}:
        rows = []
        for text in (states, actions):
            block = re.search(rf"Got an {i} \*/\s*\{{(.*?)\n     \}},", text, re.S)
            assert block is not None
            rows.append(dict(re.findall(r"/\* (S_\w+) +==> \*/\s*([^,]*),", block[1])))
        for s in STATES:
            done = [names[a] for a in re.findall(r"\w+", rows[1][s]) if a in names]
            assert len(done) <= 1
            out[s, i] = (rows[0][s].strip(), done[0] if done else "none")
    return out


class DigestTest(unittest.TestCase):
    """The digests that a primary, node1, compares."""

    def report(self, own: str = "0.2.1.aa", peer: str = "0.2.1.bb", mine: str | None = "aa for 0.2.1",
               answer: str = "bb for 0.2.1", to: str = "node1") -> Report:
        log = Log().start().done("cib_modify", "0.2.1", STATUS)
        if mine is not None:
            log.add(f"Reporting our current digest to node1: {mine}")
        log.add(f"Reporting our current digest to {to}: {answer}")
        log.events[-1]["src"] = f"node2/{BASED}"
        log.add("Reporting our current digest to node2: cc for 0.2.1")  # of another primary's round
        return design_cib.check(log.add(f"Local CIB {own} differs from node2: {peer} 0x1f").events)

    def test_a_digest_that_differs(self) -> None:
        r = self.report()
        self.assertEqual((r.judged["digest-copy"], r.open["digest-copy"], r.violations["digest-copy"]),
                         (4, 0, []))

    def test_its_own_is_not_logged(self) -> None:
        r = self.report(mine=None)
        self.assertEqual((r.judged["digest-copy"], r.open["digest-copy"], r.violations["digest-copy"]),
                         (3, 1, []))

    def test_a_peer_without_a_version(self) -> None:
        r = self.report(peer="_._._.bb")
        self.assertEqual((r.judged["digest-copy"], r.violations["digest-copy"]), (3, []))

    def test_violations(self) -> None:
        for args, what in (({"peer": "0.2.1.aa", "answer": "aa for 0.2.1"}, "is no other digest"),
                           ({"own": "0.2.2.aa", "mine": "aa for 0.2.2"}, "held"),
                           ({"mine": "ab for 0.2.1"}, "but answered"),
                           ({"mine": "aa for 0.2.0"}, "but answered"),
                           ({"answer": "bb for 0.2.0"}, "did not answer"),
                           ({"answer": "bc for 0.2.1"}, "did not answer"),
                           ({"to": "node3"}, "did not answer")):
            with self.subTest(args=args):
                violations = self.report(**args).violations["digest-copy"]
                self.assertEqual(len(violations), 1, violations)
                self.assertIn(what, violations[0])


class TableTest(unittest.TestCase):
    @unittest.skipUnless(MATRIX.is_file(), "the submodule is not checked out")
    def test_upstream(self) -> None:
        self.assertEqual(TABLE, upstream_table())

    @unittest.skipUnless(shutil.which("lake"), "lake is not on PATH")
    def test_lean(self) -> None:
        built = subprocess.run(["lake", "build", "PcmkVerif"], cwd=ROOT, capture_output=True, text=True)
        self.assertEqual(built.returncode, 0, built.stdout + built.stderr)
        run = subprocess.run(["lake", "env", "lean", "tests/lean/CibDesignTable.lean"], cwd=ROOT,
                             capture_output=True, text=True)
        self.assertEqual(run.returncode, 0, run.stdout + run.stderr)

        def upper(prefix: str, name: str) -> str:
            return prefix + re.sub(r"(?<!^)([A-Z])", r"_\1", name).upper()

        table = {}
        for line in run.stdout.splitlines():
            s, i, to, action = line.split()
            table[upper("S_", s), upper("I_", i)] = (upper("S_", to), action)
        self.assertEqual(table, TABLE)


if __name__ == "__main__":
    unittest.main()
