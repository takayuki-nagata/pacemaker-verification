# SPDX-License-Identifier: GPL-2.0-or-later
"""Tests of testbed/reduce_cib.py on synthetic events."""

from __future__ import annotations

import contextlib
import io
import json
import tempfile
import unittest
from pathlib import Path
from typing import Any

from testbed import reduce_cib, reduce_group
from testbed.reduce_cib import patchset_changes, reduce
from testbed.reduce_common import UnsupportedError
from tests.scripts import logsite

MS = 1_000_000
BASED, CONTROLD = "pacemaker-based", "pacemaker-controld"


class Events:
    """Builds events.jsonl contents: log lines of the CIB managers and controllers, and driver
    events."""

    def __init__(self) -> None:
        self.events: list[dict[str, Any]] = []
        self.seq: dict[str, int] = {}
        self.cpg: dict[str, int] = {}

    def log(self, host: str, msg: str, t: int, daemon: str = BASED, sev: str = "info",
            func: str | None = None, pid: int | None = None) -> Events:
        seq = self.seq.get(host, 0)
        self.seq[host] = seq + 1
        self.events.append({"type": "log", "src": f"{host}/{daemon}", "host": host,
                            **logsite.stamp(msg, func), "msg": msg, "t": t * MS, "seq": seq,
                            "sev": sev, **({} if pid is None else {"pid": pid})})
        return self

    def ctl(self, host: str, msg: str, t: int, sev: str = "debug") -> Events:
        return self.log(host, msg, t, CONTROLD, sev)

    def driver(self, type: str, t: int, **fields: Any) -> Events:
        self.events.append({"src": "driver", "type": type, "t": t * MS, **fields})
        return self

    def nodes(self, *names: str) -> Events:
        """The nodes start, and each one's controller logs a line at debug level of its own."""
        for n in names:
            self.driver("power", 0, node=n, state="on", reason="start")
            self.events.append({"type": "log", "src": f"{n}/{CONTROLD}", "host": n,
                                "func": "s_crmd_fsa", "loc": "controld_fsa.c:230",
                                "msg": "Processing I_STARTUP: [ state=S_STARTING cause=C_STARTUP "
                                       "origin=crmd_init ]", "t": MS, "seq": -1, "sev": "debug"})
        return self

    def group(self, host: str, t: int, members: list[str], joined: dict[str, str] | None = None,
              left: dict[str, str] | None = None) -> Events:
        """`host`'s CIB manager logs a change of its process group."""
        e = self.cpg.get(host, 0)
        self.cpg[host] = e + 1
        for n, why in (left or {}).items():
            self.log(host, f"Group cib event {e}: {n} (node {n[4:]} pid 9) left{why}", t)
        for n, why in (joined or {}).items():
            self.log(host, f"Group cib event {e}: node {n[4:]} pid 9 joined{why}", t)
        for n in members:
            self.log(host, f"Group cib event {e}: {n} (node {n[4:]} pid 9) is member", t)
        return self

    def forward(self, host: str, op: str, call: str, t: int, to: str = "all") -> Events:
        return self.log(host, f"Forwarding {op} operation for section status to {to} "
                        f"(origin={host}/{call})", t)

    def patch(self, host: str, t: int, *lines: str) -> Events:
        for line in ("Diff: --- 0.1.0 2", "Diff: +++ 0.1.1 (null)", *lines):
            self.log(host, line, t, func="cib_perform_op")
        return self

    def done(self, host: str, op: str, origin: str, version: str, t: int, rc: int = 0,
             section: str = "status") -> Events:
        return self.log(host, f"Completed {op} operation for section {section}: OK (rc={rc}, "
                        f"origin={origin}, version={version})", t)

    def wrote(self, host: str, version: str, t: int) -> Events:
        return self.log(host, f"Wrote version {version} of the CIB to disk (digest: d1)", t)

    def started(self, *hosts: str) -> Events:
        """The CIB managers of `hosts` join the group one after the other, from t=10, and the
        controller of the first takes over as DC and finalizes a join with its own CIB."""
        for i, h in enumerate(hosts):
            members = list(hosts[:i + 1])
            for other in hosts[:i]:
                self.group(other, 10 * (i + 1), members, joined={h: " via cpg_join"})
            self.group(h, 10 * (i + 1), members, joined={h: " via cpg_join"})
        dc = hosts[0]
        self.ctl(dc, "Starting new join round join-1", 50)
        self.ctl(dc, f"Set DC to {dc} (3.19.6)", 51, "info")
        for i, h in enumerate(hosts):
            form = " (with first CIB generation)" if i == 0 else ""
            self.answer(h, dc, 1, 51).accept(dc, h, 1, 52, form)
        return self.ctl(dc, f"Finalizing join-1 for {len(hosts)} nodes (sync'ing from local CIB)", 53)

    def answer(self, host: str, dc: str, join: int, t: int) -> Events:
        return self.ctl(host, f"Respond to join offer join-{join} from {dc}", t)

    def accept(self, dc: str, host: str, join: int, t: int, form: str = "", second: int = 0) -> Events:
        return self.ctl(dc, f"Accepting join-{join} request from {host}{form} | "
                        f"ref=join_request-crmd-{second}-7", t)

    def trace(self) -> dict[str, Any]:
        return reduce(self.events)


def kinds(trace: dict[str, Any], j: int) -> list[str]:
    return [o["kind"] for o in trace["sequences"][j]]


def at_the_time_of_day(ev: Events) -> tuple[dict[str, Any], dict[str, Any]]:
    """The trace that `ev` should have, and has, when it happens at a time of day, with every event
    a little before the next millisecond."""
    base = 1_750_000_000_000  # ms
    want = ev.trace()
    for seq in want["sequences"]:
        for o in seq:
            o["t"] += base
    for e in ev.events:
        for k in ("t", "begun"):
            if k in e:
                e[k] += base * MS + 999_999
        if "msg" in e:
            for second in (0, 10, 11):
                e["msg"] = e["msg"].replace(f"crmd-{second}-7", f"crmd-{base // 1000 + second}-7")
    return want, ev.trace()


class Patchsets(unittest.TestCase):
    def test_lines(self) -> None:
        self.assertEqual(patchset_changes([
            "Diff: --- 0.1.0 2", "Diff: +++ 0.1.1 (null)",
            "+  /cib:  @num_updates=1, @have-quorum=1",
            "+  /cib/status/node_state[@id='1']:  @crmd=member, @join=down",
            "-- /cib/status/node_state[@id='1']:  @expected",
            "-- /cib/status/node_state[@id='2']",
            "-- /cib/configuration/nodes/node[@id='3'] (2)",
            "+~ /cib/configuration/nodes/node[@id='1'] moved to offset 0",
            "++ /cib/status:  <node_state id=\"2\"/>",
            "++                 <transient_attributes id=\"2\">",
            "++                   <instance_attributes/>",
            "++                 </transient_attributes>",
            "++               </node_state>",
            "++ /cib/configuration/nodes:  <node id=\"4\" uname=\"node4\"/>",
        ]), [
            ("/cib", "have-quorum", "1"),
            ("/cib/status/node_state[@id='1']", "crmd", "member"),
            ("/cib/status/node_state[@id='1']", "join", "down"),
            ("/cib/status/node_state[@id='1']", "expected", None),
            ("/cib/status/node_state[@id='2']", "*", None),
            ("/cib/configuration/nodes/node[@id='3']", "*", None),
            ("/cib/status/node_state[@id='2']", "", ""),
            ("/cib/status/node_state[@id='2']", "id", "2"),
            ("/cib/status/node_state[@id='2']/transient_attributes[@id='2']", "", ""),
            ("/cib/status/node_state[@id='2']/transient_attributes[@id='2']", "id", "2"),
            ("/cib/status/node_state[@id='2']/transient_attributes[@id='2']/instance_attributes",
             "", ""),
            ("/cib/configuration/nodes/node[@id='4']", "", ""),
            ("/cib/configuration/nodes/node[@id='4']", "id", "4"),
            ("/cib/configuration/nodes/node[@id='4']", "uname", "node4"),
        ])

    def test_bad_lines(self) -> None:
        for lines in (["Local-only: 0.1.1"], ["+  /cib/status"], ["+  /cib:  @a"],
                      ["++ /cib/status <x/>"], ["++ /cib/status:  <x"], ["-- /cib:  a"]):
            with self.subTest(lines=lines), self.assertRaises(UnsupportedError):
                patchset_changes(lines)


    def test_separators_in_values_and_ids(self) -> None:
        at = "/cib/status/x"
        for lines, want in (
                ([f"+  {at}:  @a=b:  c=d"], [(at, "a", "b:  c=d")]),
                (['++ /cib/status:  <x a="b:  c"/>'], [(at, "", ""), (at, "a", "b:  c")]),
                # an element closed on a line of its own, with the least indentation
                (['++ /cib/status:  <x a="b"/>', "++ </x>"], [(at, "", ""), (at, "a", "b")]),
                # only a number in parentheses at the end is a position
                ([f"-- {at}[@id='a (b'] (2)"], [(f"{at}[@id='a (b']", "*", None)]),
                ([f"-- {at}[@id='a (b']"], [(f"{at}[@id='a (b']", "*", None)]),
                ([f"-- {at} (2a)"], [(f"{at} (2a)", "*", None)]),
                # the versions are attributes of /cib only
                (["-- /cib:  @num_updates, @have-quorum"], [("/cib", "have-quorum", None)]),
                ([f"-- {at}:  @epoch"], [(at, "epoch", None)]),
                # a copy with the same version and another content
                (["Local-only Change: 0.1.1", f"+  {at}:  @a=b"], [(at, "a", "b")])):
            with self.subTest(lines=lines):
                self.assertEqual(patchset_changes(lines), want)

    def test_what_a_write_to_disk_holds(self) -> None:
        for line, want in (
                ("++ /cib/configuration/nodes:  <node/>", True), ("-- /cib/configuration/x", True),
                ("+  /cib/configuration/x:  @a=b", True), ("+  /cib:  @have-quorum=1", True),
                ("+  /cib:  @cib-last-written=a=b", False), ("++ /cib/status:  <x/>", False),
                ("+~ /cib/configuration/x moved to offset 0", False)):
            with self.subTest(line=line):
                self.assertEqual(reduce_cib.changes_disk(["Diff: --- 0.1.0 2", line]), want)

    def test_merged(self) -> None:
        a, b = ("/cib/x", "a", "1"), ("/cib/x", "b", "2")
        self.assertEqual(reduce_cib.merged([[a], [a, b]]), [a, b])


class Requests(unittest.TestCase):
    def two(self) -> Events:
        return Events().nodes("node1", "node2").started("node1", "node2")

    def test_patch_transaction_and_removal(self) -> None:
        ev = self.two()
        ev.forward("node2", "cib_modify", "crm_attribute/3", 100)
        for h in ("node1", "node2"):
            ev.patch(h, 101, "+  /cib/status/node_state[@id='2']:  @a=x")
            ev.done(h, "cib_modify", "node2/crm_attribute/3", "0.1.1", 101)
        ev.forward("node1", "cib_commit_transact", "attrd/5", 110)
        for h in ("node1", "node2"):
            ev.patch(h, 111, "++ /cib/status/node_state[@id='2']:  <lrm id=\"2\"/>")
            ev.done(h, "cib_modify", "local/attrd/5", "0.1.1", 111)
            ev.patch(h, 111, "+  /cib/status/node_state[@id='2']:  @a=y")
            ev.done(h, "cib_delete", "local/attrd/5", "0.1.2", 111)
            ev.done(h, "cib_commit_transact", "node1/attrd/5", "0.1.3", 112)
        ev.forward("node1", "cib_delete", "crmd/7", 120)
        ev.patch("node1", 121, "-- /cib/status/node_state[@id='2']/lrm[@id='2']")
        ev.done("node1", "cib_delete", "node1/crmd/7", "0.1.4", 121)
        # a sync to one node, a replacement and another operation are left out
        ev.forward("node1", "cib_sync", "crmd/8", 130, to="node2")
        ev.done("node2", "cib_replace", "node1/crmd/8", "0.1.4", 131)
        ev.done("node1", "cib_master", "local/crmd/9", "0.1.4", 132)
        ev.log("node2", "Replaced 0.1.3 with 0.1.4 from node1", 131)
        ev.log("node2", "Replacement 0.1.2 from node1 not applied to 0.1.4: current version "
                        "is greater than the replacement", 133)
        tr = ev.trace()
        a, lrm = {"section": "status", "id": 0}, [{"section": "status", "id": i} for i in (1, 2)]
        self.assertEqual(tr["requests"], [
            {"op": "patch", "changes": [{"key": a, "value": 1}]},
            {"op": "transaction", "requests": [
                [{"key": lrm[0], "value": 2}, {"key": lrm[1], "value": 3}],
                [{"key": a, "value": 4}]]},
            {"op": "patch", "changes": [{"key": lrm[0], "value": None},
                                        {"key": lrm[1], "value": None}]}])
        self.assertEqual(kinds(tr, 0), ["set-dc", "answered", "offered", "offered", "finalized", "applied",
                                        "forwarded", "applied", "forwarded", "applied"])
        self.assertEqual(tr["sequences"][1][-2:], [
            {"t": 131, "kind": "replaced", "from": 0, "old": "0.1.3", "new": "0.1.4"},
            {"t": 133, "kind": "not-applied", "from": 0, "new": "0.1.2", "old": "0.1.4"}])
        self.assertEqual([o for o in tr["sequences"][1] if o["kind"] == "applied"], [
            {"t": 101, "kind": "applied", "from": 1, "request": 0, "version": "0.1.1",
             "changes": [{"key": {"section": "status", "id": 0}, "value": 1}]},
            # the commit's own patchset, which this log lacks, not those of its requests
            {"t": 112, "kind": "applied", "from": 0, "request": 1, "version": "0.1.3", "changes": []}])
        self.assertEqual(tr["sequences"][1][0], {"t": 51, "kind": "answered", "dc": 0})
        self.assertEqual(tr["sequences"][0][:5], [
            {"t": 51, "kind": "set-dc", "dc": 0},
            {"t": 51, "kind": "answered", "dc": 0},
            {"t": 52, "kind": "offered", "dc": 0, "member": 0},
            {"t": 52, "kind": "offered", "dc": 0, "member": 1},
            {"t": 53, "kind": "finalized", "dc": 0, "host": 0}])
        self.assertEqual((tr["nodes"], tr["node_names"], tr["pings"]), (2, ["node1", "node2"], 0))

    def test_ids_repeat_and_are_numbered_by_forwarding(self) -> None:
        ev = self.two()
        for i, t in enumerate((100, 110)):
            ev.forward("node2", "cib_modify", "cibadmin/2", t)
            ev.patch("node1", t + 1, f"+  /cib/status/node_state[@id='2']:  @w={i}")
            ev.done("node1", "cib_modify", "node2/cibadmin/2", f"0.1.{i + 1}", t + 1)
        tr = ev.trace()
        self.assertEqual([o["request"] for o in tr["sequences"][0] if o["kind"] == "applied"], [0, 1])
        self.assertEqual([r["changes"][0]["value"] for r in tr["requests"]], [1, 2])

    def test_unsupported(self) -> None:
        cases: list[tuple[Events, str]] = []
        ev = self.two().forward("node1", "cib_erase", "c/1", 100)
        cases.append((ev, "a forwarded cib_erase"))
        ev = self.two().done("node1", "cib_bump", "node1/c/1", "0.2.0", 100)
        cases.append((ev, "a cib_bump on node1"))
        ev = self.two().forward("node1", "cib_modify", "c/1", 100)
        for h, rc in (("node1", -6), ("node2", 0)):  # node2 changed nothing, but did not fail
            ev.done(h, "cib_modify", "node1/c/1", "0.1.0", 101, rc=rc)
        cases.append((ev, "whose missing element the other nodes do not show"))
        ev = self.two().forward("node1", "cib_modify", "c/1", 100)
        ev.done("node1", "cib_modify", "node1/c/1", "0.1.0", 101, rc=-203)
        cases.append((ev, "a failed cib_modify on node1"))
        ev = self.two().forward("node1", "cib_delete", "c/1", 100)
        ev.done("node1", "cib_delete", "node1/c/1", "0.1.0", 101, rc=-6)
        cases.append((ev, "a failed cib_delete on node1"))
        ev = self.two().done("node1", "cib_modify", "node2/c/1", "0.1.1", 100)
        cases.append((ev, "node1 processed node2/c/1 at 100 ms, which no forwarding explains"))
        ev = self.two().forward("node1", "cib_modify", "c/1", 100)
        for h, v in (("node1", "x"), ("node2", "y")):
            ev.patch(h, 101, f"+  /cib:  @have-quorum={v}")
            ev.done(h, "cib_modify", "node1/c/1", "0.1.1", 101)
        cases.append((ev, "node2 processed node1/c/1 at 101 ms, which no forwarding explains"))
        # the origin did not process its request (it crashed), and the others disagree
        ev = Events().nodes("node1", "node2", "node3").started("node1", "node2", "node3")
        ev.forward("node1", "cib_modify", "c/1", 100)
        for h, v in (("node2", "x"), ("node3", "y")):
            ev.patch(h, 101, f"+  /cib:  @have-quorum={v}")
            ev.done(h, "cib_modify", "node1/c/1", "0.1.1", 101)
        cases.append((ev, "nodes made one request differently"))
        ev = self.two().forward("node1", "cib_modify", "c/1", 100, to="node2")
        cases.append((ev, "a cib_modify forwarded to node2 on node1"))
        ev = self.two().log("node1", "Replaced 0.1.0 with 0.1.1 from node9", 100)
        cases.append((ev, "a node the run does not have: 'node9'"))
        ev = self.two()
        ev.events.append({"type": "log", "src": "node1/pacemaker-based", "host": "node1",
                          "raw": "x", "t": 100 * MS, "seq": 99})
        cases.append((ev, "a line of pacemaker-based on node1 names no call: 'x'"))
        ev = self.two()
        ev.events.append({"type": "log", "src": "node1/pacemaker-controld", "host": "node1",
                          "msg": "y", "raw": "x", "t": 100 * MS, "seq": 99})
        cases.append((ev, "a line of pacemaker-controld on node1 names no call: 'y'"))
        ev = self.two().log("node1", "Forwarding x", 100, func="forward_request")
        ev.events[-1]["loc"] = "based_callbacks.c:952"
        cases.append((ev, "does not fit"))
        cases.append((Events(), "no nodes"))
        for ev, message in cases:
            with self.subTest(message=message):
                with self.assertRaises(UnsupportedError) as e:
                    ev.trace()
                self.assertIn(message, str(e.exception))

    def test_lines_for_the_design_check_change_nothing(self) -> None:
        """Such a line, which has a later time than the one after it, does not move that one."""
        def trace(extra: bool) -> Any:
            ev = self.two()
            if extra:
                ev.ctl("node1", "Received CIB diff notification: DC=false", 150)
            return ev.ctl("node1", "Set DC to node1 (3.19.6)", 100).trace()

        self.assertEqual(trace(True), trace(False))

    def test_controller_without_debug(self) -> None:
        ev = Events().nodes("node1").ctl("node1", "Set DC to node1 (3.19.6)", 5, "info")
        ev.events = [e for e in ev.events if e.get("sev") != "debug"]
        with self.assertRaisesRegex(UnsupportedError, "did not log at debug level"):
            ev.trace()

    def test_times_do_not_decrease_and_the_trace_ends_with_the_activity(self) -> None:
        ev = self.two()
        ev.forward("node1", "cib_modify", "c/1", 100).forward("node1", "cib_modify", "c/2", 99)
        ev.driver("activity-end", 200).forward("node1", "cib_modify", "c/3", 201)
        tr = ev.trace()
        self.assertEqual([o["t"] for o in tr["sequences"][0] if o["kind"] == "forwarded"], [100, 100])
        self.assertEqual(len(tr["requests"]), 2)

    def test_digests(self) -> None:
        ev = self.two()
        for h, digest in (("node1", "abc"), ("node2", "def"), ("node2", "abc")):
            ev.log(h, f"Reporting our current digest to node1: {digest} for 0.1.0", 100)
        ev.log("node1", "Local CIB 0.1.0.abc differs from node2: 0.1.0.def 0x5a", 101)
        ev.patch("node1", 102, "++ /cib/status:  <node_state id=\"1\" crm-debug-origin=\"f\" a=\"b\"/>")
        ev.done("node1", "cib_modify", "node1/c/1", "0.1.1", 102)
        ev.forward("node1", "cib_modify", "c/1", 101)
        tr = ev.trace()
        digested = [[(o["t"], o["from"], o["version"], o["digest"]) for o in seq if o["kind"] == "digested"]
                    for seq in tr["sequences"]]
        self.assertEqual(digested, [[(100, 0, "0.1.0", 0)], [(100, 0, "0.1.0", 1), (100, 0, "0.1.0", 0)], []])
        self.assertEqual([o for seq in tr["sequences"] for o in seq if o["kind"] == "differs"],
                         [{"t": 101, "kind": "differs", "from": 1, "own": "0.1.0", "other": "0.1.0"}])
        self.assertEqual(tr["pings"], 3)
        # the element, its id, the attribute that a digest leaves out, and the other
        changes = tr["requests"][0]["changes"]
        self.assertEqual(len(changes), 4)
        self.assertEqual(len(tr["undigested"]), 1)
        self.assertIn(tr["undigested"][0], [c["key"] for c in changes])

    def test_a_digest_shows_the_version_that_the_node_holds(self) -> None:
        # the write goes right after the line, the last one that shows the version written
        for text, shown in (
                ("Reporting our current digest to node1: abc for 0.1.0",
                 {"kind": "digested", "from": 0, "version": "0.1.0", "digest": 0}),
                ("Local CIB 0.1.0.abc differs from node2: 0.2.3.def 0x5a",
                 {"kind": "differs", "from": 1, "own": "0.1.0", "other": "0.2.3"})):
            with self.subTest(kind=shown["kind"]):
                ev = Events().nodes("node1", "node2").started("node1", "node2")
                ev.log("node1", text, 100).wrote("node1", "0.1.0", 110)
                self.assertEqual(ev.trace()["sequences"][0][-2:],
                                 [{"t": 100, **shown}, {"t": 100, "kind": "wrote", "version": "0.1.0"}])

    def test_a_digest_compared_without_a_version(self) -> None:
        ev = self.two()
        ev.log("node1", "Local CIB 0.1.0.abc differs from node2: _._._.def (nil)", 101)
        with self.assertRaisesRegex(UnsupportedError, "without a version"):
            ev.trace()


    def test_removed_elements_and_attributes(self) -> None:
        # the removal of an element removes everything known under it, but not under another whose
        # path begins the same
        ev = self.two()
        for i, lines in enumerate((
                ("++ /cib/status:  <x a=\"1\"><y b=\"2\"/></x>", "++ /cib/status:  <xy c=\"3\"/>"),
                ("+  /cib/status/x/y:  @b=4", "-- /cib/status/xy:  @c", "-- /cib/status/x"))):
            ev.forward("node1", "cib_modify", f"c/{i}", 100 + 10 * i)
            ev.patch("node1", 101 + 10 * i, *lines)
            ev.done("node1", "cib_modify", f"node1/c/{i}", f"0.1.{i + 1}", 101 + 10 * i)
        created, removed = (r["changes"] for r in ev.trace()["requests"])
        x, x_a, y, y_b, _, xy_c = (c["key"] for c in created)
        self.assertEqual(removed[:2], [{"key": y_b, "value": 5}, {"key": xy_c, "value": None}])
        self.assertCountEqual(removed[2:], [{"key": k, "value": None} for k in (x, x_a, y, y_b)])

    def test_attributes_of_the_cib_itself(self) -> None:
        """They stay on disk, but for dc-uuid, and count like the status section."""
        ev = Events().nodes("node1").started("node1").forward("node1", "cib_modify", "crmd/9", 60)
        ev.patch("node1", 61, "+  /cib:  @have-quorum=1, @dc-uuid=1, @num_updates=1",
                 "+  /cib/configuration/crm_config:  @a=1", "+  /cib/status/node_state[@id='1']:  @a=1")
        ev.done("node1", "cib_modify", "node1/crmd/9", "0.1.1", 61)
        self.assertEqual([c["key"] for c in ev.trace()["requests"][0]["changes"]],
                         [{"section": "cib", "id": 0}, {"section": "status", "id": 0},
                          {"section": "configuration", "id": 0}, {"section": "status", "id": 1}])

    def test_changes_that_the_nodes_logged(self) -> None:
        """What each node changed goes with its observation: the commit's patchset of a transaction,
        and that of a copy, with keys that no request sets."""
        ev = Events().nodes("node1", "node2").started("node1", "node2")
        ev.forward("node1", "cib_commit_transact", "crmd/9", 60)
        for h in ("node1", "node2"):
            ev.patch(h, 61, "+  /cib/status/x:  @a=1").done(h, "cib_modify", "local/crmd/9", "0.1.1", 61)
            ev.patch(h, 62, "+  /cib/status/x:  @a=1", "+~ /cib/status/x moved to offset 1")
            ev.done(h, "cib_commit_transact", "node1/crmd/9", "0.1.2", 62)
        ev.log("node2", "Replaced 0.1.2 with 0.1.2 from node1", 70)
        ev.log("node2", "Local-only Change: 0.1.2", 71, func="cib_perform_op")
        ev.log("node2", "+  /cib:  @have-quorum=1", 71, func="cib_perform_op")
        ev.log("node2", "-- /cib/status/x", 71, func="cib_perform_op")
        ev.done("node2", "cib_replace", "node1/crmd/10", "0.1.2", 71)
        a, quorum = {"section": "status", "id": 0}, {"section": "cib", "id": 0}
        for j in (0, 1):
            applied = [o for o in ev.trace()["sequences"][j] if o["kind"] == "applied"]
            self.assertEqual([o["changes"] for o in applied], [[{"key": a, "value": 1}]])
        self.assertEqual(ev.trace()["sequences"][1][-1], {
            "t": 70, "kind": "replaced", "from": 0, "old": "0.1.2", "new": "0.1.2",
            "changes": [{"key": quorum, "value": 1}, {"key": a, "value": None}]})
        # a copy whose end the trace does not show, as the trace ends or the node crashes first
        cut = Events().nodes("node1").started("node1").log("node1", "Replaced 0.0.0 with 0.0.0 from node1", 60)
        self.assertNotIn("changes", cut.trace()["sequences"][0][-1])
        cut.driver("fault", 80, node="node1", id="crash-reboot", disk="keep")
        cut.driver("heal", 90, node="node1", id="crash-reboot")
        cut.patch("node1", 95, "+  /cib/status/x:  @a=1").done("node1", "cib_replace", "node1/crmd/1", "0.0.0", 95)
        self.assertNotIn("changes", cut.trace()["sequences"][0][-1])

    def test_forwarded_three_times(self) -> None:
        ev = self.two()
        for t in (100, 110, 120):
            ev.forward("node2", "cib_modify", "cibadmin/2", t)
        self.assertEqual(ev.trace()["sequences"][1][1:], [
            {"t": 100 + 10 * i, "kind": "forwarded", "request": i} for i in range(3)])

    def test_forwardings_that_are_not_updates(self) -> None:
        ev = self.two().forward("node1", "cib_upgrade", "c/1", 100)
        ev.forward("node1", "cib_delete", "c/2", 101)  # which no node processed
        tr = ev.trace()
        self.assertEqual(tr["requests"], [{"op": "patch", "changes": []}])
        self.assertEqual(kinds(tr, 0).count("forwarded"), 1)
        with self.assertRaisesRegex(UnsupportedError, "a forwarded cib_sync on node1"):
            self.two().forward("node1", "cib_sync", "c/1", 100).trace()

    def test_a_patchset_without_its_request(self) -> None:
        ev = self.two().forward("node1", "cib_modify", "c/1", 100)
        ev.patch("node1", 101, "+  /cib/status/x:  @a=1").patch("node1", 102, "+  /cib/status/x:  @b=2")
        ev.done("node1", "cib_modify", "node1/c/1", "0.1.1", 102)
        self.assertEqual(len(ev.trace()["requests"][0]["changes"]), 1)

    def test_a_transaction_after_a_copy(self) -> None:
        ev = self.two().done("node1", "cib_replace", "node2/crmd/9", "0.1.0", 90)
        ev.forward("node1", "cib_commit_transact", "attrd/5", 100)
        ev.patch("node1", 101, "+  /cib/status/x:  @a=1")
        ev.done("node1", "cib_modify", "local/attrd/5", "0.1.1", 101)
        ev.done("node1", "cib_commit_transact", "node1/attrd/5", "0.1.1", 101)
        self.assertEqual([len(r["requests"]) for r in ev.trace()["requests"]], [1])
        # a request of a transaction that failed is not one that lacked an element
        ev = self.two().done("node1", "cib_modify", "local/attrd/5", "0.1.0", 100, rc=-6)
        with self.assertRaisesRegex(UnsupportedError, "a failed cib_modify on node1"):
            ev.trace()

    def test_transactions_compared(self) -> None:
        def tr(*values: str) -> reduce_cib.Processing:
            requests: list[list[reduce_cib.Change]] = [[("/cib/x", "a", v)] for v in values]
            return reduce_cib.Processing(0, "cib_commit_transact", requests, 0, 0)
        for a, b, want in ((tr("1", "2"), tr("1", "2"), True), (tr("1", "2"), tr("1", "3"), False),
                           (tr("1"), tr("1", "2"), False)):
            with self.subTest(a=a.content, b=b.content):
                self.assertEqual(reduce_cib.compatible(a, b), want)

    def test_shown_changes(self) -> None:
        """Of the requests, of those of transactions, and of the observations; not removals."""
        a, b, c, d = ((f"/cib/{x}", "k", "v") for x in "abcd")
        gone = ("/cib/e", "*", None)
        patch, commit = reduce_cib.Request("cib_modify"), reduce_cib.Request("cib_commit_transact")
        patch.changes["node1"] = [a, gone]
        commit.subs["node1"] = [[b], [c, gone]]
        seqs: list[list[dict[str, Any]]] = [[{"kind": "demoted"}, {"changes": [d, gone]}]]
        self.assertEqual(reduce_cib.shown_changes({"r": patch, "s": commit}, seqs), {a, b, c, d})

    def test_times_are_cut_to_milliseconds(self) -> None:
        """The same run at the time of day, a little before the next millisecond, has the same
        trace but for the times."""
        ev = Faults().long_run()
        ev.ctl("node1", "Starting new join round join-2", 9950)
        ev.answer("node2", "node1", 2, 10950).answer("node3", "node1", 2, 10960)
        ev.accept("node1", "node2", 2, 11001, " (with first CIB generation)", 11)
        ev.accept("node1", "node3", 2, 11002, second=10)
        ev.ctl("node1", "Finalizing join-2 for 2 nodes (sync'ing from local CIB)", 11003)
        ev.forward("node2", "cib_modify", "cibadmin/2", 11100)
        for h in ("node1", "node2", "node3"):
            ev.patch(h, 11100, "+  /cib/status/x:  @a=1")
            ev.done(h, "cib_modify", "node2/cibadmin/2", "0.1.1", 11100)
        ev.group("node1", 11200, ["node1"], left={"node2": " via cluster exit", "node3": " via cluster exit"})
        for h in ("node2", "node3"):
            ev.group(h, 11200, ["node2", "node3"], left={"node1": " via cluster exit"})
        ev.group("node1", 11300, ["node1", "node2", "node3"], joined={"node2": " via cluster join"})
        ev.driver("activity-end", 11300)
        want, got = at_the_time_of_day(ev)
        self.assertEqual(want["sequences"][3][-1]["kind"], "partition")
        self.assertEqual(got, want)


class Conditions(unittest.TestCase):
    """Requests that need an element that some nodes lack."""

    def one(self, op: str, section: str, *lines: str, rc: int = 0, version: str = "0.1.1") \
            -> Events:
        """node1 changes an element with a request that makes no change on node2."""
        ev = Events().nodes("node1", "node2").started("node1", "node2")
        ev.forward("node1", op, "crmd/1", 100)
        ev.patch("node1", 101, *lines)
        ev.done("node1", op, "node1/crmd/1", version, 101, section=section)
        return ev.done("node2", op, "node1/crmd/1", "0.1.0", 102, rc=rc, section=section)

    def test_a_modification_that_failed(self) -> None:
        tr = self.one("cib_modify", "status",
                      "+  /cib/status/node_state[@id='2']:  @join=down",
                      "+  /cib/status/node_state[@id='2']/lrm[@id='2']:  @x=y", rc=-6).trace()
        ids = [{"section": "status", "id": i} for i in range(3)]
        self.assertEqual(tr["requests"], [{
            "op": "patch", "strict": True,
            "changes": [{"key": ids[0], "value": 1}, {"key": ids[1], "value": 2}],
            "needs": [{"key": ids[2], "value": 3}]}])
        self.assertEqual([o for j in (0, 1) for o in tr["sequences"][j] if "version" in o], [
            {"t": 101, "kind": "applied", "from": 0, "request": 0, "version": "0.1.1",
             "changes": [{"key": {"section": "status", "id": i}, "value": i + 1} for i in range(2)]},
            {"t": 102, "kind": "failed", "from": 0, "request": 0, "version": "0.1.0"}])

    def test_a_modification_that_failed_and_created_a_child_elsewhere(self) -> None:
        # The request names the element it creates a child of, here with nothing else changed.
        [req] = self.one("cib_modify", "status", "++ /cib/status/node_state[@id='2']:  "
                         "<transient_attributes id=\"2\"/>", rc=-6).trace()["requests"]
        self.assertTrue(req["strict"])
        self.assertEqual(len(req["needs"]), 1)

    def test_a_modification_that_failed_and_changed_deeper_elements_elsewhere(self) -> None:
        # As crm_attribute does: it may name the nvpair or everything from the node_state on, and
        # the request needs the node_state, without which either is missing.
        at = "/cib/status/node_state[@id='2']/transient_attributes[@id='2']"
        for line in (f"+  {at}/nvpair[@id='y']:  @value=1", f"++ {at}:  <nvpair id=\"y\"/>"):
            ev = Events().nodes("node1", "node2").started("node1", "node2")
            for i, (change, rc) in enumerate((
                    ("++ /cib/status:  <node_state id=\"2\"/>", 0), (line, -6))):
                t = 100 + 10 * i
                ev.forward("node1", "cib_modify", f"crm_attribute/{i}", t)
                ev.patch("node1", t + 1, change)
                ev.done("node1", "cib_modify", f"node1/crm_attribute/{i}", f"0.1.{i + 1}", t + 1)
                ev.done("node2", "cib_modify", f"node1/crm_attribute/{i}", "0.1.0", t + 2, rc=rc)
            with self.subTest(line=line):
                created, failed = ev.trace()["requests"]
                self.assertTrue(failed["strict"])
                self.assertEqual(failed["needs"], [created["changes"][0]])

    def test_a_modification_that_failed_everywhere(self) -> None:
        for section, of in (("status", "status"), ("nodes", "configuration")):
            for hosts in (("node1",), ("node1", "node2")):
                ev = Events().nodes("node1", "node2").started("node1", "node2")
                for i, t in enumerate((100, 110)):
                    ev.forward("node1", "cib_modify", f"c/{i}", t)
                    for h in hosts:
                        ev.done(h, "cib_modify", f"node1/c/{i}", "0.1.0", t + 1, rc=-6,
                                section=section)
                tr = ev.trace()
                missing = {"key": {"section": of, "id": 0}, "value": 1}
                with self.subTest(section=section, hosts=hosts):
                    self.assertEqual(tr["requests"], 2 * [
                        {"op": "patch", "changes": [], "needs": [missing], "strict": True}])
                    self.assertEqual([o["kind"] for s in tr["sequences"][:2] for o in s
                                      if "request" in o and o["kind"] != "forwarded"],
                                     2 * len(hosts) * ["failed"])

    SET = ("crm_attribute", "-N", "node2", "-n", "standby", "-l", "forever", "-v", "off")

    def unshown(self, *ops: tuple[str, tuple[str, ...], int, int | None], rc: int | None = 0,
                node: str = "node[@id='2']/instance_attributes[@id='nodes-2']",
                names: tuple[str, ...] = ("standby",), client: str = "crm_attribute",
                section: str = "nodes") -> Events:
        """node1 forwards at 200 an update that changes nothing on it and fails on node2, after it
        created an nvpair of each of `names` under `node`; `ops` are the driver's operations:
        node, command, start and end, with the exit status `rc`."""
        ev = Events().nodes("node1", "node2").started("node1", "node2")
        ev.forward("node1", "cib_modify", "c/1", 100)
        ev.patch("node1", 101, *(line for i, n in enumerate(names) for line in (
            f"++ /cib/configuration/nodes/{node}:  <nvpair id=\"p{i}\" name=\"{n}\" value=\"off\"/>",)))
        ev.done("node1", "cib_modify", "node1/c/1", "0.2.0", 101, section="nodes")
        for i, (at, argv, start, end) in enumerate(ops):
            ev.driver("op-start", start, node=at, op="x", op_id=i, argv=list(argv))
            if end is not None:
                ev.driver("op-end", end, node=at, op_id=i, rc=rc)
        ev.forward("node1", "cib_modify", f"{client}/5", 200)
        ev.done("node1", "cib_modify", f"node1/{client}/5", "0.2.0", 201, section=section)
        return ev.done("node2", "cib_modify", f"node1/{client}/5", "0.1.0", 202, rc=-6, section=section)

    def test_what_was_missing_by_the_command_that_ran(self) -> None:
        other = ("crm_attribute", "-N", "node2", "-n", "r", "-l", "reboot", "-v", "off")
        for ops in ((("node1", self.SET, 150, 250),), (("node1", self.SET, 200, 200),),
                    (("node1", self.SET, 150, None),),
                    # others that did not run then or there, or that are another tool
                    (("node1", other, 110, 199), ("node1", self.SET, 150, 250), ("node2", other, 150, 250),
                     ("node1", other, 201, 250), ("node1", ("attrd_updater", "-n", "a"), 150, 250))):
            with self.subTest(ops=ops):
                tr = self.unshown(*ops, names=("other", "standby")).trace()
                created, failed = tr["requests"]
                element, _, _, value = created["changes"][4:]
                self.assertEqual(failed, {"op": "patch", "strict": True, "changes": [value],
                                          "needs": [element]})
                self.assertEqual([(o["kind"], o.get("changes")) for s in tr["sequences"][:2] for o in s
                                  if o.get("request") == 1], [("forwarded", None), ("applied", []),
                                                              ("failed", None)])

    def test_the_command_sets_its_value(self) -> None:
        # not the one that the nvpair has: the model then counts a version that the log lacks
        created, failed = self.unshown(("node1", (*self.SET[:-1], "on"), 150, 250)).trace()["requests"]
        value, asked = created["changes"][-1], failed["changes"][0]
        self.assertEqual(asked["key"], value["key"])
        self.assertNotIn(asked["value"], (value["value"], None))

    def test_a_command_that_does_not_tell_what_was_missing(self) -> None:
        good = ("node1", self.SET, 150, 250)
        cases: list[Events] = [self.unshown(*ops) for ops in (
            (), (good, good), (("node2", self.SET, 150, 250),), (("node1", self.SET, 201, 250),),
            (("node1", self.SET, 150, 199),),
            *((("node1", argv, 150, 250),) for argv in (
                self.SET[:-2], (*self.SET, "-q"), (*self.SET[:-1], "standby++"),
                (*self.SET[:6], "reboot", *self.SET[7:]),
                ("crm_attribute", "-N", "node3", *self.SET[3:]),
                ("crm_attribute", "-t", *self.SET[2:]))))]
        cases += [self.unshown(good, names=n) for n in ((), ("other",), ("standby", "standby"))]
        # the first command timed out, and may have gone on
        cases += [self.unshown(("node1", self.SET, 110, 140), good, rc=None)]
        cases += [self.unshown(good, node=n) for n in (
            "node[@id='1']/instance_attributes[@id='nodes-1']", "node[@id='2']/utilization[@id='u']")]
        cases += [self.unshown(good, client="cibadmin"),
                  self.unshown(good, section="crm_config")]
        for i, ev in enumerate(cases):
            with self.subTest(i=i), self.assertRaisesRegex(UnsupportedError, "whose missing element"):
                ev.trace()

    def test_what_was_missing_is_not_clear(self) -> None:
        for lines in (
                ("+  /cib/status/node_state[@id='1']:  @a=b",
                 "+  /cib/status/node_state[@id='2']:  @a=b"),
                ("+  /cib/configuration/nodes/node[@id='2']:  @a=b",),
                ("-- /cib/status/node_state[@id='2']",),
                ("++ /cib/status:  <node_state id=\"2\"/>",)):
            with self.subTest(lines=lines), \
                    self.assertRaisesRegex(UnsupportedError, "whose missing element"):
                self.one("cib_modify", "status", *lines, rc=-6).trace()

    def test_a_removal_by_a_condition(self) -> None:
        section = "//node_state[@uname='node2']/transient_attributes"
        ev = Events().nodes("node1", "node2").started("node1", "node2")
        ev.forward("node1", "cib_modify", "crmd/0", 90)
        ev.patch("node1", 91, "++ /cib/status:  <node_state id=\"2\" uname=\"node2\"/>")
        ev.done("node1", "cib_modify", "node1/crmd/0", "0.1.1", 91)
        ev.forward("node1", "cib_delete", "crmd/1", 100)
        ev.patch("node1", 101, "-- /cib/status/node_state[@id='2']/transient_attributes[@id='2']")
        ev.done("node1", "cib_delete", "node1/crmd/1", "0.1.2", 101, section=section)
        ev.done("node2", "cib_delete", "node1/crmd/1", "0.1.0", 102, section=section)
        created, removal = ev.trace()["requests"]
        # one of the values that the creation set: the element, its id or its uname
        self.assertEqual(removal["needs"], [created["changes"][2]])
        self.assertNotIn("strict", removal)

    def test_what_was_missing_in_the_configuration(self) -> None:
        tr = self.one("cib_modify", "nodes", "+  /cib/configuration/nodes/node[@id='2']/x:  @a=b",
                      rc=-6).trace()
        self.assertEqual(tr["requests"][0]["needs"],
                         [{"key": {"section": "configuration", "id": 1}, "value": 2}])

    def test_a_condition_on_the_removed_element(self) -> None:
        section, line = "//node_state[@uname='node2']", "-- /cib/status/node_state[@id='2']"
        self.assertEqual(len(self.one("cib_delete", section, line).trace()["requests"][0]["needs"]), 1)
        # only a removal does nothing without the element
        tr = self.one("cib_modify", section, "+  /cib/status/node_state[@id='2']:  @a=b").trace()
        self.assertNotIn("needs", tr["requests"][0])

    def test_a_removal_of_several_elements(self) -> None:
        with self.assertRaisesRegex(UnsupportedError, "which matched several elements"):
            self.one("cib_delete", "//rsc_location[@rsc='p']/rule",
                     "-- /cib/configuration/constraints/rsc_location[@id='a']/rule[@id='r']",
                     "-- /cib/configuration/constraints/rsc_location[@id='b']/rule[@id='s']").trace()

    def test_the_section_tells_requests_apart(self) -> None:
        a, b = (reduce_cib.Processing(0, "cib_delete", [], 0, 0, x) for x in ("//a", "//b"))
        self.assertTrue(reduce_cib.compatible(a, a))
        self.assertFalse(reduce_cib.compatible(a, b))

    def test_removals_without_a_condition(self) -> None:
        for section in ("status", "/cib/status/node_state[@id='2']/lrm[@id='2']",
                        "//node_state[@id='2']/lrm", "//rsc_location[@id='a'][rule[@id='b']]"):
            with self.subTest(section=section):
                tr = self.one("cib_delete", section,
                              "-- /cib/status/node_state[@id='2']/lrm[@id='2']").trace()
                self.assertNotIn("needs", tr["requests"][0])


class RepeatedIds(unittest.TestCase):
    """Request IDs that repeat, with nodes that processed some of their forwardings only."""

    def parted(self) -> Events:
        """node1 is parted from node2 and node3 from 1000 to 3000 ms."""
        ev = Events().nodes("node1", "node2", "node3").started("node1", "node2", "node3")
        ev.driver("fault", 1000, id="partition", begun=1000 * MS, groups=[["node1"], ["node2", "node3"]])
        ev.group("node1", 1010, ["node1"], left={"node2": " via cluster exit", "node3": " via cluster exit"})
        for h in ("node2", "node3"):
            ev.group(h, 1010, ["node2", "node3"], left={"node1": " via cluster exit"})
        ev.driver("heal", 3000, id="partition", begun=3000 * MS)
        for h in ("node1", "node2", "node3"):
            back = ("node2", "node3") if h == "node1" else ("node1",)
            ev.group(h, 3010, ["node1", "node2", "node3"], joined=dict.fromkeys(back, " via cluster join"))
        return ev

    def update(self, ev: Events, hosts: tuple[str, ...], t: int, value: str) -> None:
        for h in hosts:
            ev.patch(h, t, f"+  /cib/status/node_state[@id='1']:  @w={value}")
            ev.done(h, "cib_modify", "node1/cibadmin/3", "0.1.1", t)

    def test_a_forwarding_missed_in_a_partition(self) -> None:
        # node1 forwards cibadmin/3 during the partition and again after it; node2 and node3
        # processed only the second, which the order alone would take for the first
        ev = self.parted()
        ev.forward("node1", "cib_modify", "cibadmin/3", 2000)
        self.update(ev, ("node1",), 2001, "a")
        ev.forward("node1", "cib_modify", "cibadmin/3", 4000)
        self.update(ev, ("node1", "node2", "node3"), 4001, "b")
        tr = ev.trace()
        for j in (1, 2):
            self.assertEqual([o["request"] for o in tr["sequences"][j] if o["kind"] == "applied"], [1])
        self.assertEqual([r["changes"][0]["value"] for r in tr["requests"]], [1, 2])

    def test_a_late_view_of_the_merge(self) -> None:
        # node1 forwards crm_attribute/4 in a partition not yet seen (both views still have
        # each other), and again after the merge, which node2 logs 400 ms later, just before it
        # processes the second: not the first, which did something else that does not conflict
        ev = Events().nodes("node1", "node2").started("node1", "node2")
        ev.driver("fault", 90, id="partition", begun=90 * MS, groups=[["node1"], ["node2"]])
        ev.forward("node1", "cib_modify", "crm_attribute/4", 500)
        ev.patch("node1", 501, "+  /cib/status/node_state[@id='1']:  @a=1")
        ev.done("node1", "cib_modify", "node1/crm_attribute/4", "0.1.1", 501)
        ev.group("node1", 1010, ["node1"], left={"node2": " via cluster exit"})
        ev.group("node2", 1010, ["node2"], left={"node1": " via cluster exit"})
        ev.group("node1", 3010, ["node1", "node2"], joined={"node2": " via cluster join"})
        ev.forward("node1", "cib_modify", "crm_attribute/4", 3100)
        ev.patch("node1", 3101, "+  /cib/status/node_state[@id='1']:  @b=2")
        ev.done("node1", "cib_modify", "node1/crm_attribute/4", "0.1.2", 3101)
        ev.group("node2", 3500, ["node1", "node2"], joined={"node1": " via cluster join"})
        ev.patch("node2", 3501, "+  /cib/status/node_state[@id='1']:  @b=2")
        ev.done("node2", "cib_modify", "node1/crm_attribute/4", "0.1.2", 3501)
        tr = ev.trace()
        self.assertEqual([o["request"] for o in tr["sequences"][1] if o["kind"] == "applied"], [1])
        self.assertEqual([len(r["changes"]) for r in tr["requests"]], [1, 1])

    def test_a_late_view_of_the_origin(self) -> None:
        # node1 forwards crm_attribute/4 while node2 is down (node1 has not seen it leave), and
        # again after node2 rejoined, before it logs the join: node2 processed the second
        ev = Events().nodes("node1", "node2").started("node1", "node2")
        ev.driver("fault", 1000, id="crash-reboot", begun=1000 * MS, node="node2", disk="keep")
        ev.forward("node1", "cib_modify", "crm_attribute/4", 1200)
        ev.patch("node1", 1201, "+  /cib/status/node_state[@id='1']:  @a=1")
        ev.done("node1", "cib_modify", "node1/crm_attribute/4", "0.1.1", 1201)
        ev.group("node1", 2000, ["node1"], left={"node2": " via cluster exit"})
        ev.driver("heal", 3000, id="crash-reboot", begun=3000 * MS, node="node2")
        ev.group("node2", 3500, ["node1", "node2"], joined={"node2": " via cpg_join"})
        ev.forward("node1", "cib_modify", "crm_attribute/4", 3600)
        ev.group("node1", 3950, ["node1", "node2"], joined={"node2": " via cpg_join"})
        for h, t in (("node1", 3951), ("node2", 3952)):
            ev.patch(h, t, "+  /cib/status/node_state[@id='1']:  @b=2")
            ev.done(h, "cib_modify", "node1/crm_attribute/4", "0.1.2", t)
        tr = ev.trace()
        self.assertEqual([o["request"] for o in tr["sequences"][1] if o["kind"] == "applied"], [1])
        self.assertEqual([len(r["changes"]) for r in tr["requests"]], [1, 1])

    def test_content_tells_forwardings_apart(self) -> None:
        # the two forwardings come before node2's processings, which did what the second did
        ev = Events().nodes("node1", "node2").started("node1", "node2")
        ev.forward("node1", "cib_modify", "cibadmin/3", 100)
        self.update(ev, ("node1",), 101, "a")
        ev.forward("node1", "cib_modify", "cibadmin/3", 110)
        self.update(ev, ("node1",), 111, "b")
        self.update(ev, ("node2",), 120, "b")
        tr = ev.trace()
        self.assertEqual([o["request"] for o in tr["sequences"][1] if o["kind"] == "applied"], [1])

    def crashed_origin(self) -> Events:
        """node1 forwards cibadmin/3 at 990 and crashes, seen by node2 at 1300, and is back at 3500."""
        ev = Events().nodes("node1", "node2").started("node1", "node2")
        ev.forward("node1", "cib_modify", "cibadmin/3", 990)
        ev.driver("fault", 1000, id="crash-reboot", begun=1000 * MS, node="node1", disk="keep")
        ev.group("node2", 1300, ["node2"], left={"node1": " via cluster exit"})
        ev.driver("heal", 3000, id="crash-reboot", begun=3000 * MS, node="node1")
        for h in ("node1", "node2"):
            ev.group(h, 3500, ["node1", "node2"], joined={"node1": " via cpg_join"})
        return ev

    def test_a_forwarding_lost_in_a_crash_of_its_origin(self) -> None:
        ev = self.crashed_origin()
        ev.forward("node1", "cib_modify", "cibadmin/3", 4000)
        self.update(ev, ("node1", "node2"), 4001, "b")
        tr = ev.trace()
        for j in (0, 1):
            self.assertEqual([o["request"] for o in tr["sequences"][j] if o["kind"] == "applied"], [1])

    def test_a_forwarding_processed_as_its_origin_crashes(self) -> None:
        # after the driver began the crash: by node2, or by node1 itself before it stopped
        for j, host in enumerate(("node1", "node2")):
            ev = Events().nodes("node1", "node2").started("node1", "node2")
            ev.forward("node1", "cib_modify", "cibadmin/3", 990)
            ev.driver("fault", 1000, id="crash-reboot", begun=1000 * MS, node="node1", disk="keep")
            self.update(ev, (host,), 1002, "a")
            ev.group("node2", 1300, ["node2"], left={"node1": " via cluster exit"})
            with self.subTest(host=host):
                self.assertEqual([o["request"] for o in ev.trace()["sequences"][j]
                                  if o["kind"] == "applied"], [0])

    def test_a_forwarding_does_not_survive_a_crash_of_its_origin(self) -> None:
        ev = self.crashed_origin()
        self.update(ev, ("node1",), 4001, "a")
        with self.assertRaisesRegex(UnsupportedError,
                                    "^node1 processed node1/cibadmin/3 at 4001 ms, which no forwarding explains"):
            ev.trace()

    def test_a_forwarding_while_a_node_was_down(self) -> None:
        # node2 logs a line after the driver began its crash, and is down when node1, which has
        # not seen it leave, forwards crm_attribute/4: it processed the one after it rejoined
        ev = Events().nodes("node1", "node2").started("node1", "node2")
        ev.driver("fault", 1000, id="crash-reboot", begun=1000 * MS, node="node2")
        ev.log("node2", "Something", 1002, func="other")
        ev.forward("node1", "cib_modify", "crm_attribute/4", 1200)
        ev.patch("node1", 1201, "+  /cib/status/x:  @a=1")
        ev.done("node1", "cib_modify", "node1/crm_attribute/4", "0.1.1", 1201)
        ev.group("node1", 2000, ["node1"], left={"node2": " via cluster exit"})
        ev.driver("heal", 3000, id="crash-reboot", begun=3000 * MS, node="node2")
        for h in ("node1", "node2"):
            ev.group(h, 3500, ["node1", "node2"], joined={"node2": " via cpg_join"})
        ev.forward("node1", "cib_modify", "crm_attribute/4", 3600)
        for h in ("node1", "node2"):
            ev.patch(h, 3601, "+  /cib/status/x:  @b=2")
            ev.done(h, "cib_modify", "node1/crm_attribute/4", "0.1.2", 3601)
        self.assertEqual([o["request"] for o in ev.trace()["sequences"][1] if o["kind"] == "applied"], [1])

    def test_assign(self) -> None:
        def assign(procs: int, fws: int, allowed: set[int]) -> list[str]:
            names = [f"f{i}" for i in range(fws)]
            return reduce_cib.assign("node1", "b", [reduce_cib.Processing(5, "cib_modify", [], 0, 0)] * procs,
                                     names, dict.fromkeys(names, 5), lambda i, _: i in allowed)
        self.assertEqual(assign(2, 2, {0, 1}), ["f0", "f1"])
        self.assertEqual(assign(1, 3, {1}), ["f1"])
        with self.assertRaisesRegex(UnsupportedError, "node1 processed b 2 of 3 times"):
            assign(2, 3, {0, 1, 2})
        with self.assertRaisesRegex(UnsupportedError, "node1 processed b at 5 ms, which no"):
            assign(2, 2, {0})

    def test_views(self) -> None:
        def change(t: int, seq: int, *members: str) -> reduce_group.GroupChange:
            return reduce_group.GroupChange(t, seq, "n", {}, {}, frozenset(members))
        a, none = frozenset("a"), frozenset[str]()
        logs = {"n": [{"t": t * MS, "seq": seq} for t, seq in ((900, 4), (1000, 5), (1001, 6))]}
        # from its first line after the crash, before a change logged at that line
        for first in (1000, 999):
            with self.subTest(first=first):
                self.assertEqual(
                    reduce_cib.views(logs, [change(1000, 5, "a"), change(1, 2, "a")], {"n": [(first, 3000)]}),
                    {"n": [(1, 2, a), (1000, 5, none), (1000, 5, a)]})
        # in the order of the log, where a line may carry a time a little before the one above it
        self.assertEqual(reduce_cib.views(logs, [change(1000, 6, "a"), change(1001, 5)], {}),
                         {"n": [(1001, 5, none), (1000, 6, a)]})
        # a crash without a later line comes after every change
        [*_, last] = reduce_cib.views(logs, [change(1, 1000, "a")], {"n": [(1500, 3000)]})["n"]
        self.assertEqual((last[0], last[2]), (3000, none))

    def test_in_view(self) -> None:
        a, b, none = frozenset("a"), frozenset("b"), frozenset[str]()
        # seen within 300 ms of 1000 ms, or in the last view before
        for view, want in (([(0, 0, a)], True), ([(0, 0, a), (100, 1, b)], False), ([(700, 0, a)], True),
                           ([(0, 0, a), (900, 1, b)], True), ([(700, 0, a), (700, 1, b)], False),
                           ([(1300, 0, a)], True), ([(1301, 0, a)], False), ([], False)):
            with self.subTest(view=view):
                self.assertEqual(reduce_cib.saw(view, "a", 1000), want)
        self.assertEqual([reduce_cib.held([(0, 3, a), (1, 5, b)], "a", s) for s in (3, 4, 5, 6)],
                         [False, True, True, False])
        # down from the first line after the crash, or without one from the boot
        downs = [(1000, 3000)]
        for view, times in (([(0, 0, a), (1002, 1, none)], (1002, 3000)), ([(1000, 0, none)], (1000, 3000)),
                            ([(0, 0, a)], (3000, 3000)), ([(0, 0, none)], (3000, 3000))):
            with self.subTest(view=view):
                self.assertEqual([t for t in range(990, 3010) if reduce_cib.down(view, downs, t)],
                                 list(range(times[0], times[1] + 1)))
        # a view without the origin ends what it sent before, not what it sent at that time
        view = [(0, 0, a), (1000, 1, none), (1100, 2, a)]
        self.assertEqual([reduce_cib.received(view, "a", t, 3) for t in (999, 1000)], [False, True])
        self.assertEqual([reduce_cib.received(view, "a", 1000, s) for s in (0, 2)], [False, False])

    def test_not_clear_which(self) -> None:
        # the origin did not process them (no content to go by), and node2 processed one
        ev = Events().nodes("node1", "node2").started("node1", "node2")
        ev.forward("node1", "cib_modify", "cibadmin/3", 100)
        ev.forward("node1", "cib_modify", "cibadmin/3", 110)
        self.update(ev, ("node2",), 120, "b")
        with self.assertRaisesRegex(UnsupportedError, "node2 processed node1/cibadmin/3 1 of 2 times"):
            ev.trace()

    def test_a_processing_before_its_forwarding(self) -> None:
        ev = Events().nodes("node1", "node2").started("node1", "node2")
        self.update(ev, ("node2",), 100, "a")
        ev.forward("node1", "cib_modify", "cibadmin/3", 110)
        with self.assertRaisesRegex(UnsupportedError, "at 100 ms, which no forwarding explains"):
            ev.trace()

    def test_transactions_of_different_requests(self) -> None:
        ev = Events().nodes("node1", "node2", "node3").started("node1", "node2", "node3")
        ev.forward("node1", "cib_commit_transact", "attrd/5", 100)
        for h, n in (("node2", 1), ("node3", 2)):
            for _ in range(n):
                ev.patch(h, 101, "+  /cib:  @have-quorum=1")
                ev.done(h, "cib_modify", "local/attrd/5", "0.1.1", 101)
            ev.done(h, "cib_commit_transact", "node1/attrd/5", "0.1.2", 101)
        with self.assertRaisesRegex(UnsupportedError, "of different requests"):
            ev.trace()

    def test_a_transaction_cut_short_by_a_crash(self) -> None:
        # node2 crashes after processing a request of a transaction, before its commit: the
        # next transaction it processes has only its own requests
        ev = Events().nodes("node1", "node2").started("node1", "node2")
        ev.patch("node2", 100, "+  /cib:  @have-quorum=0")
        ev.done("node2", "cib_modify", "local/attrd/4", "0.1.1", 100)
        ev.driver("fault", 200, id="crash-reboot", begun=200 * MS, node="node2", disk="keep")
        ev.group("node1", 300, ["node1"], left={"node2": " via cluster exit"})
        ev.driver("heal", 1000, id="crash-reboot", begun=1000 * MS, node="node2")
        for h in ("node1", "node2"):
            ev.group(h, 1100, ["node1", "node2"], joined={"node2": " via cpg_join"})
        ev.forward("node1", "cib_commit_transact", "attrd/9", 1200)
        for h in ("node1", "node2"):
            ev.patch(h, 1201, "+  /cib:  @have-quorum=1")
            ev.done(h, "cib_modify", "local/attrd/9", "0.1.1", 1201)
            ev.done(h, "cib_commit_transact", "node1/attrd/9", "0.1.2", 1202)
        want, got = at_the_time_of_day(ev)
        self.assertEqual([len(r["requests"]) for r in want["requests"]], [1])
        self.assertEqual(got, want)

    def test_a_line_at_the_boot(self) -> None:
        # the first line after the boot may come in its millisecond
        ev = Events().nodes("node1", "node2").started("node1", "node2")
        ev.patch("node2", 100, "+  /cib:  @have-quorum=0")
        ev.done("node2", "cib_modify", "local/attrd/4", "0.1.1", 100)
        ev.driver("fault", 200, id="crash-reboot", node="node2")
        ev.driver("heal", 1000, id="crash-reboot", node="node2")
        ev.done("node2", "cib_modify", "local/attrd/9", "0.1.1", 1000)
        ev.forward("node2", "cib_commit_transact", "attrd/9", 1001)
        ev.done("node2", "cib_commit_transact", "node2/attrd/9", "0.1.1", 1001)
        self.assertEqual(ev.trace()["requests"], [{"op": "transaction", "requests": [[]]}])

    def test_lines_in_the_moment_of_a_crash_keep_their_state(self) -> None:
        # node2 completes a transaction a moment after the driver began its crash
        ev = Events().nodes("node1", "node2").started("node1", "node2")
        ev.forward("node1", "cib_commit_transact", "attrd/9", 95)
        for h in ("node1", "node2"):
            ev.patch(h, 96 if h == "node1" else 99, "+  /cib:  @have-quorum=1")
            ev.done(h, "cib_modify", "local/attrd/9", "0.1.1", 96 if h == "node1" else 99)
        ev.driver("fault", 100, id="crash-reboot", begun=100 * MS, node="node2", disk="keep")
        for h in ("node1", "node2"):
            ev.done(h, "cib_commit_transact", "node1/attrd/9", "0.1.2", 102)
        ev.group("node1", 300, ["node1"], left={"node2": " via cluster exit"})
        tr = ev.trace()
        self.assertEqual([len(r["requests"]) for r in tr["requests"]], [1])

    def test_lines_after_the_cut(self) -> None:
        # a line before the cut that the log has after one past it is left out, its
        # forwarding included
        ev = Events().nodes("node1", "node2").started("node1", "node2")
        ev.driver("activity-end", 200)
        ev.forward("node1", "cib_modify", "c/1", 201).forward("node1", "cib_modify", "c/2", 199)
        tr = ev.trace()
        self.assertEqual(tr["requests"], [])
        self.assertNotIn("forwarded", kinds(tr, 0))

    def test_the_end_of_the_trace(self) -> None:
        # at the end of the activity, or without one where every fault is healed
        for ends in (("activity-end",), ("heal-all",), ("activity-end", "heal-all")):
            ev = Events().nodes("node1", "node2").started("node1", "node2")
            for t in (199, 200, 201):
                ev.forward("node1", "cib_commit_transact", f"c/{t}", t)
            for i, end in enumerate(ends):
                ev.driver(end, 200 + 100 * i)
            with self.subTest(ends=ends):
                self.assertEqual(ev.trace()["requests"], [{"op": "transaction", "requests": []}])


class Primary(unittest.TestCase):
    """A CIB manager that is no longer the primary, and a DC that could not sync."""

    def test_no_longer_the_primary(self) -> None:
        ev = Events().nodes("node1", "node2").started("node1", "node2")
        ev.log("node1", "We are now in R/O mode", 60).log("node2", "We are now in R/O mode", 61)
        tr = ev.log("node1", "We are now in R/O mode", 62).trace()
        self.assertEqual([o for o in tr["sequences"][0] if o["kind"] == "demoted"], [{"t": 60, "kind": "demoted"}])
        self.assertNotIn("demoted", kinds(tr, 1))  # never the primary for the model
        # nor is a node that started again
        ev = Events().nodes("node1").started("node1")
        ev.driver("fault", 80, node="node1", id="crash-reboot", disk="keep")
        ev.driver("heal", 90, node="node1", id="crash-reboot").log("node1", "We are now in R/O mode", 95)
        self.assertNotIn("demoted", kinds(ev.trace(), 0))

    def refused(self) -> Events:
        ev = Events().nodes("node1", "node2").started("node1", "node2")
        return ev.log("node1", "Replacement 0.1.0 from node2 not applied to 0.2.0:"
                      " current epoch is greater than the replacement", 60)

    def failed(self, ev: Events, why: str = reduce_cib.OLDER, host: str = "node2") -> Events:
        return ev.ctl("node1", f"Could not sync CIB from {host} in join-1: {why}", 70, "warning")

    def test_a_failed_sync(self) -> None:
        """It goes right after the refusal, before what came in between."""
        ev = self.refused().forward("node1", "cib_modify", "crmd/9", 65)
        self.assertEqual(self.failed(ev).trace()["sequences"][0][-3:-1], [
            {"t": 60, "kind": "not-applied", "from": 1, "new": "0.1.0", "old": "0.2.0"},
            {"t": 60, "kind": "sync-failed", "host": 1}])
        self.assertNotIn("sync-failed", kinds(self.failed(self.refused(), "Timer expired").trace(), 0))

    def test_a_failed_sync_that_nothing_explains(self) -> None:
        for ev in (self.failed(self.refused(), host="node1"), self.failed(self.failed(self.refused()))):
            with self.assertRaisesRegex(UnsupportedError, "node1 could not sync from node[12], with no refusal"):
                ev.trace()


class Join(unittest.TestCase):
    def test_offers_of_an_unfinalized_round_are_left_out(self) -> None:
        ev = Events().nodes("node1", "node2").started("node1", "node2")
        ev.ctl("node1", "Starting new join round join-2", 60)
        first = " (with first CIB generation)"
        ev.answer("node2", "node1", 2, 61).accept("node1", "node2", 2, 61, first)
        ev.ctl("node1", "Starting new join round join-3", 62)
        ev.answer("node2", "node1", 3, 63).accept("node1", "node2", 3, 63, first)
        ev.answer("node1", "node1", 3, 63)
        ev.accept("node1", "node1", 3, 64, " (with better CIB generation than current best from node2)")
        ev.ctl("node1", "Finalizing join-3 for 2 nodes (sync'ing CIB from node2)", 65, "notice")
        ev.answer("node2", "node1", 3, 66).accept("node1", "node2", 3, 66)
        ev.ctl("node2", "Set DC to node1 (3.19.6)", 67, "info")
        tr = ev.trace()
        self.assertEqual([o for o in tr["sequences"][0] if o["t"] >= 60], [
            {"t": 63, "kind": "offered", "dc": 0, "member": 1},
            {"t": 63, "kind": "answered", "dc": 0},
            {"t": 64, "kind": "offered", "dc": 0, "member": 0},
            {"t": 65, "kind": "finalized", "dc": 0, "host": 1}])
        self.assertEqual(tr["sequences"][1], [{"t": 51, "kind": "answered", "dc": 0},
                                              {"t": 63, "kind": "answered", "dc": 0}])

    def answered(self, *answers: int, accepted: tuple[tuple[int, int], ...] = ((2300, 2),),
                 generation: str = "", dc: str = "node1", join: int = 2) -> list[int]:
        """When node2 answered, by the trace, the offers of a join of node1 that has accepted some:
        `answers` are the times of its answers, and `accepted` those of the acceptances with the
        second of their references. node2's CIB has version 0.1.<n> from <n> s on."""
        ev = Events().nodes("node1", "node2").started("node1", "node2")
        steps: list[tuple[int, int]] = [(t, 1) for t in answers] + [(1000 * n, 0) for n in (1, 2, 3)]
        for t, is_answer in sorted(steps):
            if is_answer:
                ev.answer("node2", dc, join, t)
            else:
                ev.forward("node2", "cib_modify", f"c/{t}", t)
                ev.patch("node2", t, f"+  /cib/status/node_state[@id='2']:  @a={t}")
                ev.done("node2", "cib_modify", f"node2/c/{t}", f"0.1.{t // 1000}", t)
        ev.ctl("node1", "Starting new join round join-2", 900)
        for i, (t, second) in enumerate(accepted):
            ev.accept("node1", "node2", 2, t, "" if i else " (with first CIB generation)", second)
        ev.ctl("node1", "Finalizing join-2 for 2 nodes (sync'ing CIB from node2)", 5000, "notice")
        if generation:
            a, e, n = generation.split(".")
            ev.log("node1", f'Requested CIB version   <generation_tuple admin_epoch="{a}" epoch="{e}" '
                   f'num_updates="{n}"/>', 5000, CONTROLD, "notice", "do_dc_join_finalize")
        return [o["t"] for o in ev.trace()["sequences"][1] if o["kind"] == "answered"][1:]

    def test_the_answer_an_acceptance_took(self) -> None:
        for what, got, want in (
                ("the one of that second", self.answered(1500, 2200), [2200]),
                ("the latest", self.answered(2100, 2200), [2200]),
                ("not a later one", self.answered(2100, 2400), [2100]),
                ("the line may be a little before the second", self.answered(1950), [1950]),
                ("one each", self.answered(2100, 2200, accepted=((2300, 2), (2400, 2))), [2100, 2200]),
                ("the last acceptance first",
                 self.answered(2100, 2200, 2350, accepted=((2300, 2), (2400, 2))), [2200, 2350]),
                ("with the version the DC says", self.answered(2200, generation="0.1.2"), [2200])):
            with self.subTest(what):
                self.assertEqual(got, want)

    def test_an_acceptance_that_is_left_out_takes_its_answer(self) -> None:
        # The DC accepts a second answer after it finalized, and then starts another round.
        for again, want in ((True, [51, 2100]), (False, [51, 2200])):
            ev = Events().nodes("node1", "node2").started("node1", "node2")
            ev.ctl("node1", "Starting new join round join-2", 900)
            ev.answer("node2", "node1", 2, 2100).answer("node2", "node1", 2, 2200)
            ev.accept("node1", "node2", 2, 2300, " (with first CIB generation)", 2)
            ev.ctl("node1", "Finalizing join-2 for 2 nodes (sync'ing CIB from node2)", 2350, "notice")
            if again:
                ev.accept("node1", "node2", 2, 2400, second=2)
            ev.ctl("node1", "Starting new join round join-3", 2500)
            with self.subTest(again=again):
                self.assertEqual([o["t"] for o in ev.trace()["sequences"][1]], want)

    def test_an_acceptance_without_an_answer(self) -> None:
        missing = "no answer of that node explains"
        cases: list[tuple[str, dict[str, Any], tuple[int, ...]]] = [
            (missing, {}, ()), (missing, {}, (1500,)), (missing, {}, (2400,)),
            (missing, {"dc": "node2"}, (2200,)), (missing, {"join": 3}, (2200,)),
            (missing, {"accepted": ((2300, 2), (2400, 2))}, (2200,)),
            ("offered node1 version 0.1.1, but its log shows 0.1.2", {"generation": "0.1.1"}, (2200,))]
        for error, how, answers in cases:
            with self.subTest(error=error, how=how, answers=answers), \
                    self.assertRaisesRegex(UnsupportedError, error):
                self.answered(*answers, **how)
        ev = Events().nodes("node1").started("node1").answer("node1", "node1", 1, 54)
        ev.ctl("node1", "Accepting join-1 request from node1 | ref=x", 55)
        ev.ctl("node1", "Finalizing join-1 for 1 node (sync'ing from local CIB)", 56)
        with self.assertRaisesRegex(UnsupportedError, "with the reference 'x'"):
            ev.trace()


    def test_the_version_of_the_best_offer(self) -> None:
        # The DC says the version of its best offer only: here node2's, whichever it accepts first.
        better = " (with better CIB generation than current best from node1)"
        for order in ((("node1", " (with first CIB generation)"), ("node2", better)),
                      (("node2", " (with first CIB generation)"), ("node1", ""))):
            ev = Events().nodes("node1", "node2").started("node1", "node2")
            ev.log("node1", "Replaced 0.0.0 with 0.1.1 from node1", 60)
            ev.log("node2", "Replaced 0.0.0 with 0.1.2 from node1", 60)
            ev.ctl("node1", "Starting new join round join-2", 70)
            for h, form in order:
                ev.answer(h, "node1", 2, 71).accept("node1", h, 2, 72, form)
            with self.subTest(first=order[0][0]):
                self.generation(ev, "0.1.2", 73).trace()
                with self.assertRaisesRegex(UnsupportedError, "node2 offered node1 version 0.1.3"):
                    ev.events.pop()
                    self.generation(ev, "0.1.3", 73).trace()

    def generation(self, ev: Events, version: str, t: int) -> Events:
        """node1 says the version of its best offer as it finalizes join-2."""
        if not any("Finalizing join-2" in str(e.get("msg")) for e in ev.events):
            ev.ctl("node1", "Finalizing join-2 for 2 nodes (sync'ing CIB from node2)", t, "notice")
        a, e, n = version.split(".")
        return ev.log("node1", f'Requested CIB version   <generation_tuple admin_epoch="{a}" epoch="{e}" '
                      f'num_updates="{n}"/>', t, CONTROLD, "notice", "do_dc_join_finalize")

    def test_a_version_the_log_does_not_show(self) -> None:
        # node2's log shows no version of its CIB before its answer: since it started, or since it
        # started again
        for reboot in (False, True):
            ev = Events().nodes("node1", "node2").started("node1", "node2")
            if reboot:
                ev.log("node2", "Replaced 0.0.0 with 0.1.1 from node1", 60)
                ev.driver("fault", 100, id="crash-reboot", node="node2")
                ev.driver("heal", 200, id="crash-reboot", node="node2")
            ev.ctl("node1", "Starting new join round join-2", 300)
            ev.answer("node2", "node1", 2, 301)
            ev.accept("node1", "node2", 2, 302, " (with first CIB generation)")
            with self.subTest(reboot=reboot):
                self.generation(ev, "0.1.5", 303)
                self.assertEqual(kinds(ev.trace(), 1)[-1], "answered")

    def test_a_version_without_an_offer(self) -> None:
        for again in (False, True):
            ev = Events().nodes("node1", "node2")
            if again:
                ev.started("node1", "node2").ctl("node1", "Starting new join round join-2", 60)
            self.generation(ev, "0.1.0", 70)
            with self.subTest(again=again):
                self.assertEqual(kinds(ev.trace(), 0)[-1], "finalized")


class Faults(unittest.TestCase):
    def long_run(self) -> Events:
        """Three nodes with every kind of fault."""
        ev = Events().nodes("node1", "node2", "node3")
        # the CIB managers join in another order than the nodes started: the boots are in the
        # order of their joining
        ev.group("node1", 10, ["node1"], joined={"node1": " via cpg_join"})
        ev.group("node1", 20, ["node1", "node3"], joined={"node3": " via cpg_join"})
        ev.group("node3", 20, ["node1", "node3"], joined={"node3": " via cpg_join"})
        for h in ("node1", "node3", "node2"):
            ev.group(h, 30, ["node1", "node2", "node3"], joined={"node2": " via cpg_join"})
        ev.ctl("node1", "Starting new join round join-1", 40)
        ev.driver("fault", 100, id="partition", begun=99 * MS, groups=[["node1"], ["node2", "node3"]])
        ev.group("node1", 3000, ["node1"], left={"node2": " via cluster exit", "node3": " via cluster exit"})
        for h in ("node2", "node3"):
            ev.group(h, 3001, ["node2", "node3"], left={"node1": " via cluster exit"})
        ev.driver("heal", 5000, id="partition", begun=5000 * MS)
        for h in ("node1", "node2", "node3"):
            back = "node2" if h == "node1" else "node1"
            ev.group(h, 5100, ["node1", "node2", "node3"], joined={back: " via cluster join"})
        ev.driver("fault", 6000, id="crash-reboot", begun=6000 * MS, node="node2", disk="keep")
        for h in ("node1", "node3"):
            ev.group(h, 6500, ["node1", "node3"], left={"node2": " via cluster exit"})
        ev.driver("heal", 7000, id="crash-reboot", begun=7000 * MS, node="node2")
        for h in ("node1", "node3", "node2"):
            ev.group(h, 7400, ["node1", "node2", "node3"], joined={"node2": " via cpg_join"})
        ev.driver("fault", 8000, id="hang", begun=8000 * MS, node="node3")
        ev.group("node1", 9000, ["node1", "node2"], left={"node3": " via cluster exit"})
        ev.group("node2", 9000, ["node1", "node2"], left={"node3": " via cluster exit"})
        ev.driver("power", 9500, node="node3", state="off", reason="fencing")
        ev.driver("power", 9600, node="node3", state="on", reason="fencing reboot")
        ev.driver("fault", 9700, id="daemon-crash", daemon="pacemaker-attrd", node="node1")
        for h in ("node1", "node2", "node3"):
            ev.group(h, 9900, ["node1", "node2", "node3"], joined={"node3": " via cpg_join"})
        return ev

    def test_boots_partition_merge_crash(self) -> None:
        self.assertEqual(self.long_run().trace()["sequences"][3], [
            {"t": 0, "kind": "boot", "node": 0, "span": 10},
            {"t": 0, "kind": "boot", "node": 2, "span": 20},
            {"t": 0, "kind": "boot", "node": 1, "span": 30},
            {"t": 99, "kind": "partition", "groups": [[0], [1, 2]], "span": 2902},
            {"t": 5100, "kind": "merge", "part": [0, 1, 2]},
            {"t": 6000, "kind": "crash", "node": 1, "span": 500},
            {"t": 7000, "kind": "boot", "node": 1, "span": 400},
            {"t": 8000, "kind": "partition", "groups": [[0, 1], [2]], "span": 1000},
            {"t": 9500, "kind": "crash", "node": 2},
            {"t": 9600, "kind": "boot", "node": 2, "span": 300}])

    def test_boots_in_the_order_of_joining(self) -> None:
        # node3 powers on last but its CIB manager joins before node2's: its boot comes first,
        # and node2's begins where node3's does
        ev = Events().nodes("node1", "node2")
        ev.driver("power", 100, node="node3", state="on", reason="start")
        ev.events.append({**ev.events[-2], "src": f"node3/{CONTROLD}", "host": "node3"})
        ev.group("node1", 10, ["node1"], joined={"node1": " via cpg_join"})
        for h in ("node1", "node3"):
            ev.group(h, 150, ["node1", "node3"], joined={"node3": " via cpg_join"})
        for h in ("node1", "node3", "node2"):
            ev.group(h, 300, ["node1", "node2", "node3"], joined={"node2": " via cpg_join"})
        self.assertEqual(ev.trace()["sequences"][3], [
            {"t": 0, "kind": "boot", "node": 0, "span": 10},
            {"t": 100, "kind": "boot", "node": 2, "span": 50},
            {"t": 100, "kind": "boot", "node": 1, "span": 200}])

    def test_a_crash_without_lines_ends_before_the_next_boot(self) -> None:
        ev = Events().nodes("node1", "node2").started("node1", "node2")
        ev.driver("fault", 1000, id="partition", begun=1000 * MS, groups=[["node1"], ["node2"]])
        ev.group("node1", 1010, ["node1"], left={"node2": " via cluster exit"})
        ev.group("node2", 1010, ["node2"], left={"node1": " via cluster exit"})
        ev.driver("power", 2000, node="node2", state="off", reason="fencing")
        ev.driver("power", 2100, node="node2", state="on", reason="fencing reboot")
        ev.group("node2", 2200, ["node2"], joined={"node2": " via cpg_join"})
        ev.driver("fault", 5000, id="crash-reboot", begun=5000 * MS, node="node2", disk="keep")
        ev.group("node1", 5500, ["node1"], left={"node2": " via cluster exit"})
        crash = [o for o in ev.trace()["sequences"][2] if o["kind"] == "crash"]
        self.assertEqual(crash[0], {"t": 2000, "kind": "crash", "node": 1})

    def test_a_fast_reboot_seen_late(self) -> None:
        # node2 is fenced and back so fast that node1 sees its old CIB manager leave only after
        # the power-on, and node2's new process has the old pid and event numbers: a crash and a
        # boot, no partition, and node2's view before the crash is kept
        ev = Events().nodes("node1", "node2")
        ev.group("node1", 10, ["node1"], joined={"node1": " via cpg_join"})
        for h in ("node1", "node2"):
            ev.group(h, 20, ["node1", "node2"], joined={"node2": " via cpg_join"})
        ev.events[-1]["pid"] = ev.events[-2]["pid"] = ev.events[-3]["pid"] = 24
        ev.driver("power", 1000, node="node2", state="off", reason="fencing")
        ev.driver("power", 1100, node="node2", state="on", reason="fencing reboot")
        ev.group("node1", 1150, ["node1"], left={"node2": " via cluster exit"})
        ev.group("node2", 1200, ["node1", "node2"], joined={"node2": " via cpg_join"})
        for e in ev.events[-3:]:
            e["pid"] = 24
        ev.cpg["node2"] = 0
        ev.group("node1", 1200, ["node1", "node2"], joined={"node2": " via cpg_join"})
        self.assertEqual(ev.trace()["sequences"][2], [
            {"t": 0, "kind": "boot", "node": 0, "span": 10},
            {"t": 0, "kind": "boot", "node": 1, "span": 20},
            {"t": 1000, "kind": "crash", "node": 1, "span": 150},
            {"t": 1100, "kind": "boot", "node": 1, "span": 100}])

    def test_a_delay_is_not_the_cause_of_a_partition_begun_before_it(self) -> None:
        ev = Events().nodes("node1", "node2").started("node1", "node2")
        ev.driver("fault", 1000, id="partition", begun=1000 * MS, groups=[["node1"], ["node2"]])
        ev.driver("fault", 1500, id="delay", begun=1500 * MS, node="node1")
        ev.group("node1", 3000, ["node1"], left={"node2": " via cluster exit"})
        ev.group("node2", 3000, ["node2"], left={"node1": " via cluster exit"})
        self.assertEqual(ev.trace()["sequences"][2][-1],
                         {"t": 1000, "kind": "partition", "groups": [[0], [1]], "span": 2000})

    def test_a_fault_begins_one_partition_only(self) -> None:
        ev = Events().nodes("node1", "node2").started("node1", "node2")
        ev.driver("fault", 1000, id="partition", begun=1000 * MS, groups=[["node1"], ["node2"]])
        ev.group("node1", 2000, ["node1"], left={"node2": " via cluster exit"})
        ev.group("node2", 2000, ["node2"], left={"node1": " via cluster exit"})
        for h in ("node1", "node2"):
            ev.group(h, 5000, ["node1", "node2"], joined={("node2" if h == "node1" else "node1"): " via cluster join"})
        ev.driver("fault", 9000, id="delay", begun=9000 * MS, node="node1")
        ev.group("node1", 10000, ["node1"], left={"node2": " via cluster exit"})
        ev.group("node2", 10000, ["node2"], left={"node1": " via cluster exit"})
        parts = [o for o in ev.trace()["sequences"][2] if o["kind"] == "partition"]
        self.assertEqual([o["t"] for o in parts], [1000, 9000])

    def test_three_way_split_and_merge(self) -> None:
        ev = Events().nodes("node1", "node2", "node3").started("node1", "node2", "node3")
        for h in ("node1", "node2", "node3"):
            ev.group(h, 1000, [h], left={o: " via cluster exit" for o in ("node1", "node2", "node3") if o != h})
        for h in ("node1", "node2", "node3"):
            ev.group(h, 2000, ["node1", "node2", "node3"],
                     joined={o: " via cluster join" for o in ("node1", "node2", "node3") if o != h})
        out = ev.trace()["sequences"][3][3:]
        self.assertEqual(out, [
            {"t": 1000, "kind": "partition", "groups": [[0], [1, 2]]},
            {"t": 1000, "kind": "partition", "groups": [[1], [2]]},
            {"t": 2000, "kind": "merge", "part": [0, 1]},
            {"t": 2000, "kind": "merge", "part": [0, 1, 2]}])

    def test_unsupported(self) -> None:
        def base() -> Events:
            return Events().nodes("node1", "node2").started("node1", "node2")
        cases: list[tuple[Events, str]] = [
            (base().driver("fault", 100, id="crash-reboot", node="node1", disk="old"),
             "a crash-reboot with the disk old"),
            (base().driver("fault", 100, id="daemon-crash", daemon="pacemaker-based", node="node1"),
             "a kill of pacemaker-based"),
            (base().driver("fault", 100, id="daemon-crash", daemon="pacemaker-execd", node="node1"),
             "a kill of pacemaker-execd"),
            (base().driver("fault", 100, id="partition", groups=[["node1"], ["node2"]], asymmetric=True),
             "an asymmetric partition"),
            (base().log("node1", "Reporting our current digest to node2: abc for 0.1.0", 100, pid=7)
             .log("node1", "Reporting our current digest to node2: abc for 0.1.0", 200, pid=8),
             "pacemaker-based of node1 started again (pid 7 to 8) while the node ran"),
            (base().group("node1", 100, ["node1"], left={"node2": " for unknown reason"}),
             "node2 left the CIB managers' group for unknown reason on node1"),
            (base().group("node1", 100, ["node1"], left={"node3": " via cluster exit"}),
             "['node3'] left a part they were not in"),
            (base().group("node1", 100, ["node1", "node2"], left={"node2": " via cluster exit"}),
             "do not split the part"),
            (base().group("node1", 100, ["node1", "node2", "node3"], joined={"node3": " via cluster join"}),
             "merged, not whole parts"),
        ]
        ev = Events().nodes("node1", "node2")
        ev.group("node1", 10, ["node1"], joined={"node1": " via cpg_join"})
        ev.group("node2", 20, ["node2", "node3"], joined={"node2": " via cpg_join"})
        cases.append((ev, "node2 joined the CIB managers ['node3'], not a part"))
        for ev, message in cases:
            with self.subTest(message=message):
                with self.assertRaises(UnsupportedError) as e:
                    ev.trace()
                self.assertIn(message, str(e.exception))

    def three(self) -> Events:
        return Events().nodes("node1", "node2", "node3").started("node1", "node2", "node3")

    def faults(self, ev: Events) -> list[dict[str, Any]]:
        """The driver's sequence without the first boots."""
        nodes = len({e["node"] for e in ev.events if e["type"] == "power"})
        out: list[dict[str, Any]] = ev.trace()["sequences"][-1][nodes:]
        return out

    def test_parts_that_split_and_merge_in_turn(self) -> None:
        ev, down, up = self.three(), " via cluster exit", " via cluster join"
        ev.group("node1", 1000, ["node1"], left={"node2": down, "node3": down})
        ev.group("node2", 1001, ["node2", "node3"], left={"node1": down})
        ev.group("node3", 1002, ["node2", "node3"], left={"node1": down})
        ev.group("node2", 3000, ["node2"], left={"node3": down})
        ev.group("node3", 3000, ["node3"], left={"node2": down})
        ev.group("node1", 5000, ["node1", "node2"], joined={"node2": up})
        ev.group("node2", 5000, ["node1", "node2"], joined={"node1": up})
        ev.group("node1", 7000, ["node1", "node2", "node3"], joined={"node3": up})
        ev.group("node2", 7001, ["node1", "node2", "node3"], joined={"node3": up})
        ev.group("node3", 7002, ["node1", "node2", "node3"], joined={"node1": up, "node2": up})
        self.assertEqual(self.faults(ev), [
            {"t": 1000, "kind": "partition", "groups": [[0], [1, 2]], "span": 2},
            {"t": 3000, "kind": "partition", "groups": [[1], [2]]},
            {"t": 5000, "kind": "merge", "part": [0, 1]},
            {"t": 7000, "kind": "merge", "part": [0, 1, 2], "span": 2}])

    def test_the_trace_ends_before_later_changes(self) -> None:
        ev, down, up = self.three(), " via cluster exit", " via cluster join"
        ev.group("node1", 1000, ["node1"], left={"node2": down, "node3": down})
        ev.driver("activity-end", 3000)
        ev.group("node1", 3000, ["node1", "node2", "node3"], joined={"node2": up, "node3": up})
        ev.driver("power", 3001, node="node2", state="off", reason="x")
        ev.group("node1", 5000, ["node1"], left={"node3": down})
        self.assertEqual([o["kind"] for o in self.faults(ev)], ["partition"])

    def test_nodes_that_crash_again(self) -> None:
        def run(*steps: tuple[int, str, dict[str, Any]]) -> list[tuple[int, str]]:
            ev = Events().nodes("node1", "node2").started("node1", "node2")
            for t, typ, fields in steps:
                ev.driver(typ, t, node="node2", **fields)
            return [(o["t"], o["kind"]) for o in self.faults(ev)]

        off, on = {"state": "off", "reason": "x"}, {"state": "on", "reason": "x"}
        reboot = {"id": "crash-reboot"}  # keeps the disk, if it does not say
        twice = [(1000, "crash"), (2000, "boot"), (3000, "crash"), (4000, "boot")]
        self.assertEqual(run((1000, "fault", reboot), (2000, "heal", reboot),
                             (3000, "fault", reboot), (4000, "heal", reboot)), twice)
        self.assertEqual(run((1000, "power", off), (2000, "power", on),
                             (3000, "fault", reboot), (4000, "heal", reboot)), twice)
        # powered off while it was down: the heal does not start it
        self.assertEqual(run((1000, "fault", reboot), (1500, "power", off), (1800, "heal", reboot),
                             (2000, "power", on)), twice[:2])
        # a fault of a node that is off
        self.assertEqual(run((1000, "power", off), (1500, "fault", reboot), (1800, "heal", reboot),
                             (2000, "power", on)), twice[:2])
        self.assertEqual(run((1000, "power", on)), [])

    def test_parts_split_in_the_order_of_their_nodes(self) -> None:
        nodes = [f"node{i}" for i in range(1, 7)]
        faults = reduce_group.Faults(nodes, [], [], "CIB managers", reduce_cib.KILLED)
        faults.parts = [set(nodes)]
        faults.partition(5, [reduce_group.GroupChange(
            5, i, n, {m: reduce_group.NODE_DOWN for m in nodes if m != n}, {}, frozenset({n}))
            for i, n in enumerate(nodes)])
        self.assertEqual([o["groups"] for o in faults.out],
                         [[[i], list(range(i + 1, 6))] for i in range(5)])

    def test_parts_merge_by_their_least_nodes(self) -> None:
        nodes = ["node1", "node2", "node3"]
        faults = reduce_group.Faults(nodes, [], [], "CIB managers", reduce_cib.KILLED)
        faults.parts = [{"node3"}, {"node1"}, {"node2"}]
        faults.merge(5, [reduce_group.GroupChange(5, 0, "node1", {}, {}, frozenset(nodes))])
        self.assertEqual([o["part"] for o in faults.out], [[0, 1], [0, 1, 2]])

    def test_a_crash_before_the_manager_joined(self) -> None:
        # node2 starts again but crashes before its CIB manager joins: the reducer gives a line
        # after a crash to that crash, although the manager that left ended in the one before (so
        # the first crash gets no span)
        ev = Events().nodes("node1", "node2").started("node1", "node2")
        ev.driver("power", 2000, node="node2", state="off", reason="x")
        ev.driver("power", 2100, node="node2", state="on", reason="x")
        ev.driver("power", 5000, node="node2", state="off", reason="x")
        ev.group("node1", 5500, ["node1"], left={"node2": " via cluster exit"})
        ev.driver("power", 6000, node="node2", state="on", reason="x")
        for h in ("node1", "node2"):
            ev.group(h, 6100, ["node1", "node2"], joined={"node2": " via cpg_join"})
        self.assertEqual(self.faults(ev), [
            {"t": 2000, "kind": "crash", "node": 1}, {"t": 2100, "kind": "boot", "node": 1},
            {"t": 5000, "kind": "crash", "node": 1, "span": 500},
            {"t": 6000, "kind": "boot", "node": 1, "span": 100}])

    def test_a_crash_seen_after_the_boot(self) -> None:
        # node1 sees node2's CIB manager leave only after node2 is on again, and the new one joins
        # late, not before the next crash, or never
        off, on = {"node": "node2", "state": "off"}, {"node": "node2", "state": "on"}
        crash = {"t": 2000, "kind": "crash", "node": 1, "span": 500}
        for later, joined, want in (
                ((), 6100, [{"t": 2100, "kind": "boot", "node": 1, "span": 4000}]),
                (((5000, off), (6000, on)), 6100, [
                    {"t": 2100, "kind": "boot", "node": 1}, {"t": 5000, "kind": "crash", "node": 1},
                    {"t": 6000, "kind": "boot", "node": 1, "span": 100}]),
                ((), None, [{"t": 2100, "kind": "boot", "node": 1}])):
            ev = Events().nodes("node1", "node2").started("node1", "node2")
            for t, power in ((2000, off), (2100, on)):
                ev.driver("power", t, reason="x", **power)
            ev.group("node1", 2500, ["node1"], left={"node2": " via cluster exit"})
            for t, power in later:
                ev.driver("power", t, reason="x", **power)
            if joined is not None:
                for h in ("node1", "node2"):
                    ev.group(h, joined, ["node1", "node2"], joined={"node2": " via cpg_join"})
            with self.subTest(later=later, joined=joined):
                self.assertEqual(self.faults(ev), [crash, *want])

    def test_a_partition_after_a_reboot(self) -> None:
        # once node2's CIB manager joined again, its leaving is no longer the crash's: the
        # partition begins when node1 logs it, before node2 does
        ev = Events().nodes("node1", "node2").started("node1", "node2")
        ev.driver("power", 2000, node="node2", state="off", reason="x")
        ev.driver("power", 2100, node="node2", state="on", reason="x")
        ev.group("node1", 2500, ["node1"], left={"node2": " via cluster exit"})
        for h in ("node1", "node2"):
            ev.group(h, 3000, ["node1", "node2"], joined={"node2": " via cpg_join"})
        ev.group("node1", 9000, ["node1"], left={"node2": " via cluster exit"})
        ev.group("node2", 9500, ["node2"], left={"node1": " via cluster exit"})
        self.assertEqual(self.faults(ev), [
            {"t": 2000, "kind": "crash", "node": 1, "span": 500},
            {"t": 2100, "kind": "boot", "node": 1, "span": 900},
            {"t": 9000, "kind": "partition", "groups": [[0], [1]], "span": 500}])

    def test_when_a_crash_was_seen(self) -> None:
        # The lines about it are those within 1000 ms of the first, whenever that comes.
        for lines, want in (((1000, 1000), None), ((1100, 2100), 1100), ((1100, 2101), 100),
                            ((2500, 3300), 2300)):
            ev = self.three().driver("fault", 1000, id="crash-reboot", node="node2")
            for h, t in zip(("node1", "node3"), lines, strict=True):
                # a node that crashed may leave in any way
                ev.group(h, t, ["node1", "node3"], left={"node2": " for unknown reason"})
            with self.subTest(lines=lines):
                self.assertEqual(self.faults(ev), [
                    {"t": 1000, "kind": "crash", "node": 1, **({"span": want} if want else {})}])
        self.assertEqual([t for t in range(20) if reduce_group.crashed({"n": [(5, 7), (9, 9)]}, "n", t)],
                         [5, 6, 7, 9])

    def test_the_fault_that_began_a_partition(self) -> None:
        def begun(*driver: tuple[int, str, dict[str, Any]], seen: int = 3000) -> int:
            ev = Events().nodes("node1", "node2").started("node1", "node2")
            for t, typ, fields in driver:
                ev.driver(typ, t, **fields)
            ev.group("node1", seen, ["node1"], left={"node2": " via cluster exit"})
            ev.group("node2", seen, ["node2"], left={"node1": " via cluster exit"})
            [one] = self.faults(ev)
            self.assertEqual((one["kind"], one["t"] + one.get("span", 0)), ("partition", seen))
            return int(one["t"])

        parted: dict[str, Any] = {"id": "partition", "groups": [["node1"], ["node2"]]}
        self.assertEqual(begun((1000, "fault", parted), (2000, "heal", parted)), 1000)
        self.assertEqual(begun((1000, "fault", parted), (2000, "fault", {
            "id": "daemon-crash", "daemon": "pacemaker-attrd", "node": "node1"})), 1000)
        self.assertEqual(begun((1000, "fault", parted), seen=31000), 1000)
        self.assertEqual(begun((1000, "fault", parted), seen=31001), 31001)

    def test_daemons_that_start_again(self) -> None:
        """A daemon has another process ID only after a reboot of its node."""
        def run(*driver: dict[str, Any], daemon: str = BASED) -> None:
            reduce_cib.restarts("node1", [
                {"src": f"node1/{BASED}", "t": 1}, {"src": f"node1/{BASED}", "pid": 7, "t": 5},
                {"src": f"node1/{daemon}", "pid": 8, "t": 9}], list(driver))

        run(daemon=CONTROLD)
        for t in (5, 7, 9):
            run({"type": "power", "node": "node1", "state": "off", "t": t})
            run({"type": "heal", "id": "crash-reboot", "node": "node1", "t": t})
        for other in ({"type": "power", "node": "node2", "t": 7}, {"type": "power", "node": "node1", "t": 4},
                      {"type": "power", "node": "node1", "t": 10},
                      {"type": "fault", "id": "hang", "node": "node1", "t": 7}):
            with self.subTest(other=other), self.assertRaisesRegex(
                    UnsupportedError, r"pacemaker-based of node1 started again \(pid 7 to 8\)"):
                run(other)

    def test_nodes_are_numbered_by_their_ids(self) -> None:
        ev = Events().nodes("node10", "node2", "node100").started("node10")
        self.assertEqual(ev.trace()["node_names"], ["node2", "node10", "node100"])
        self.assertEqual(sorted(["other", "node100", "node3"], key=reduce_group.node_order),
                         ["node3", "node100", "other"])

    def test_lines_of_one_change(self) -> None:
        changes = [reduce_group.GroupChange(t, 0, "n", {}, {}, frozenset()) for t in (5, 1005, 1006, 1007)]
        self.assertEqual([(t, len(group)) for t, group in reduce_group.clusters(changes)], [(5, 2), (1006, 2)])

    def test_lines_of_the_group(self) -> None:
        """Lines are of one change by the process and the event, and of the managers' group only."""
        ev = Events()
        for msg, pid in (("Group cib event 0: node2 (node 2 pid 9) left via cluster exit", 7),
                         ("Something", 7),
                         ("Group cib event 1: node3 (node 3 pid 9) left via cluster exit", 7),
                         ("Group cib event 1: node4 (node 4 pid 9) left via cluster exit", 8),
                         ("Group other event 1: node5 (node 5 pid 9) is member", 8),
                         ("Group cib event 1: node1 (node 1 pid 9) is member", 8)):
            ev.log("node1", msg, 5, pid=pid, func="other" if msg == "Something" else None)
        self.assertEqual([(sorted(c.left), sorted(c.members), c.seq)
                          for c in reduce_group.group_changes({"node1": ev.events}, "cib")],
                         [(["node2"], [], 0), (["node3"], [], 2), (["node4"], ["node1"], 5)])

    def test_merge_within_a_part_changes_nothing(self) -> None:
        ev = Events().nodes("node1", "node2").started("node1", "node2")
        ev.group("node1", 100, ["node1", "node2"], joined={"node2": " via cluster join"})
        self.assertEqual(kinds(ev.trace(), 2), ["boot", "boot"])


class Main(unittest.TestCase):
    def test_main(self) -> None:
        ev = Events().nodes("node1").started("node1")
        with tempfile.TemporaryDirectory() as d:
            run = Path(d)
            (run / "events.jsonl").write_text("".join(json.dumps(e) + "\n" for e in ev.events))
            out = io.StringIO()
            with contextlib.redirect_stdout(out):
                self.assertEqual(reduce_cib.main([str(run)]), 0)
            self.assertEqual(json.loads(out.getvalue())["nodes"], 1)
            (run / "events.jsonl").write_text("")
            err = io.StringIO()
            with contextlib.redirect_stderr(err):
                self.assertEqual(reduce_cib.main([str(run)]), 2)
            self.assertIn("reduce_cib: unsupported: no nodes", err.getvalue())


class Writes(unittest.TestCase):
    """The writes of the CIB to disk."""

    def base(self) -> Events:
        """node1 starts, writes the empty CIB, and changes the configuration twice."""
        ev = Events().nodes("node1", "node2").started("node1", "node2").wrote("node1", "0.0.0", 60)
        for i, version in enumerate(("0.1.0", "0.2.0")):
            t = 100 * (i + 1)
            ev.forward("node1", "cib_modify", f"cibadmin/{i}", t)
            for h in ("node1", "node2"):
                ev.patch(h, t + 1, f"+  /cib/configuration/x[@id='a']:  @v={i}")
                ev.done(h, "cib_modify", f"node1/cibadmin/{i}", version, t + 1)
        return ev

    def node1(self, ev: Events) -> list[tuple[int, str, str]]:
        return [(o["t"], o["kind"], o["version"]) for o in ev.trace()["sequences"][0]
                if o["kind"] in ("applied", "wrote")]

    def test_after_the_version_it_holds(self) -> None:
        # The line of the first change's write comes after the second change; writing a version
        # again, as the start's of the empty CIB, shows nothing.
        ev = (self.base().wrote("node1", "0.1.0", 210).wrote("node1", "0.2.0", 220)
              .wrote("node1", "0.2.0", 230))
        self.assertEqual(ev.trace()["rewrites"], [[60, 230], []])
        self.assertEqual(self.node1(ev), [
            (101, "applied", "0.1.0"), (101, "wrote", "0.1.0"),
            (201, "applied", "0.2.0"), (201, "wrote", "0.2.0")])

    def test_after_the_last_observation_of_the_version(self) -> None:
        ev = self.base()
        ev.log("node1", "Replacement 0.1.9 from node2 not applied to 0.2.0: current epoch is"
               " greater than the replacement", 205)
        ev.log("node1", "Replaced 0.2.0 with 0.2.3 from node2", 206)
        ev.wrote("node1", "0.2.0", 210)
        self.assertEqual([o["kind"] for o in ev.trace()["sequences"][0]][-3:],
                         ["not-applied", "replaced", "wrote"])

    def test_with_offers_left_out(self) -> None:
        ev = self.base().accept("node1", "node2", 2, 202)
        ev.wrote("node1", "0.2.0", 210)
        self.assertEqual([o["kind"] for o in ev.trace()["sequences"][0]][-2:], ["applied", "wrote"])

    def reboot(self, ev: Events) -> Events:
        """node1 crashes and starts again."""
        ev.driver("fault", 1000, id="crash-reboot", begun=1000 * MS, node="node1", disk="keep")
        ev.group("node2", 1100, ["node2"], left={"node1": " via cluster exit"})
        ev.driver("heal", 2000, id="crash-reboot", begun=2000 * MS, node="node1")
        for h in ("node1", "node2"):
            ev.group(h, 2100, ["node1", "node2"], joined={"node1": " via cpg_join"})
        return ev

    def test_a_start_writes_the_version_on_disk_again(self) -> None:
        ev = self.reboot(self.base().wrote("node1", "0.2.0", 210)).wrote("node1", "0.2.0", 2200)
        self.assertEqual([k for _, k, _ in self.node1(ev)], ["applied", "applied", "wrote"])

    def test_one_write_before_each_crash(self) -> None:
        # a copy of the same version that came after the write before the first crash, whether it
        # was applied or not, does not matter at the second
        for applied in (True, False):
            ev = Events().nodes("node1", "node2").started("node1", "node2").wrote("node1", "0.0.0", 60)
            ev.log("node1", "Replaced 0.0.0 with 0.0.0 from node2", 70)
            if applied:
                ev.patch("node1", 71, "+  /cib/configuration/x[@id='a']:  @v=9")
                ev.done("node1", "cib_replace", "node2/crmd/9", "0.0.0", 71)
            self.reboot(ev).wrote("node1", "0.0.0", 2200)
            ev.driver("fault", 3000, id="crash-reboot", node="node1")
            ev.driver("heal", 4000, id="crash-reboot", node="node1").wrote("node1", "0.0.0", 4100)
            with self.subTest(applied=applied):
                self.assertEqual(kinds(ev.trace(), 2)[-4:], ["crash", "boot", "crash", "boot"])

    def test_after_a_copy_that_was_not_applied(self) -> None:
        ev = self.base().log("node1", "Replacement 0.1.9 from node2 not applied to 0.2.0: current epoch is"
                             " greater than the replacement", 205).wrote("node1", "0.2.0", 210)
        self.assertEqual(kinds(ev.trace(), 0)[-3:], ["applied", "not-applied", "wrote"])

    def test_a_write_line_while_a_copy_of_another_version_replaces_the_cib(self) -> None:
        ev = self.base().log("node1", "Replaced 0.2.0 with 0.3.0 from node2", 205)
        ev.wrote("node1", "0.3.0", 206).patch("node1", 207, "+  /cib/configuration/x[@id='a']:  @v=9")
        ev.done("node1", "cib_replace", "node2/crmd/9", "0.3.0", 207)
        self.assertEqual(kinds(self.reboot(ev).trace(), 0)[-2:], ["replaced", "wrote"])

    def test_a_write_the_crash_cut_short(self) -> None:
        # The line of 0.2.0 came before its file was put in place: the node started from 0.1.0.
        ev = self.base().wrote("node1", "0.1.0", 150).wrote("node1", "0.2.0", 210)
        self.reboot(ev).wrote("node1", "0.1.0", 2200)
        with self.assertRaisesRegex(UnsupportedError, r"node1 wrote version 0\.1\.0 to disk"):
            ev.trace()

    def test_a_copy_of_the_same_version_near_the_last_write(self) -> None:
        # The copy changes the configuration but not the epoch; the line after it may be of a
        # write begun before it. The next line settles it, and so does a copy that changes only
        # the status section.
        for path, again, supported in (("configuration", False, False), ("configuration", True, True),
                                       ("status", False, True)):
            ev = self.base().log("node1", "Replaced 0.2.0 with 0.2.3 from node2", 205)
            ev.patch("node1", 206, f"+  /cib/{path}/x[@id='a']:  @v=9")
            ev.done("node1", "cib_replace", "node2/crmd/9", "0.2.3", 206)
            ev.wrote("node1", "0.2.0", 210)
            if again:
                ev.wrote("node1", "0.2.0", 220)
            self.reboot(ev)
            with self.subTest(path=path, again=again):
                if supported:
                    ev.trace()
                else:
                    with self.assertRaisesRegex(UnsupportedError, "node1 crashed after a write"):
                        ev.trace()

    def test_a_write_line_while_a_copy_of_the_same_version_replaces_the_cib(self) -> None:
        # The write began before the copy, whose lines its own comes between; one more settles it.
        attr = "+  /cib/configuration/x[@id='a']:  @v=9"
        cases: list[tuple[list[str], str, bool]] = [
            (["wrote", "patch", "done"], attr, False), (["patch", "wrote", "done"], attr, False),
            (["wrote"], attr, False), (["wrote", "patch", "done", "wrote"], attr, True),
            (["wrote", "patch", "done"], "+  /cib:  @num_updates=3, @have-quorum=0", False),
            (["wrote", "patch", "done"], "+  /cib:  @num_updates=3", True),
            (["wrote", "patch", "done"], "-- /cib/status/x[@id='a']", True)]
        for steps, line, supported in cases:
            ev = self.base().log("node1", "Replaced 0.2.0 with 0.2.3 from node2", 205)
            for t, step in enumerate(steps, 206):
                if step == "wrote":
                    ev.wrote("node1", "0.2.0", t)
                elif step == "patch":
                    ev.patch("node1", t, line)
                else:
                    ev.done("node1", "cib_replace", "node2/crmd/9", "0.2.3", t)
            self.reboot(ev)
            with self.subTest(steps=steps, line=line):
                if supported:
                    ev.trace()
                else:
                    with self.assertRaisesRegex(UnsupportedError, "node1 crashed after a write"):
                        ev.trace()

    def test_unsupported(self) -> None:
        unusable = "Primary configuration corrupt or unusable, trying backups in /var/lib/pacemaker/cib"
        for msg, reason in (
                ("Disabling CIB disk writes after failure: process 7 exited 73", "failed on node1"),
                ("Could not write CIB to disk: process 7 terminated with signal 9 (Killed)",
                 "failed on node1"),
                ("Disabling disk writes after fork failure: Out of memory", "failed on node1"),
                (unusable, "could not use the CIB")):
            with self.subTest(msg=msg), self.assertRaisesRegex(UnsupportedError, reason):
                self.base().log("node1", msg, 300).trace()
        # a node that has no CIB on disk yet
        ev = self.base()
        ev.events = [e for e in ev.events if not str(e.get("msg")).startswith("Wrote ")]
        ev.log("node1", unusable, 300).trace()


if __name__ == "__main__":
    unittest.main()
