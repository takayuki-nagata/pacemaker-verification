# SPDX-License-Identifier: GPL-2.0-or-later
"""Tests of the parts of the test bed that need no container: scenarios, plans, the trace
and the checks.

Run with the other tests (see AGENTS.md, "Checks").
"""

from __future__ import annotations

import contextlib
import copy
import datetime
import io
import itertools
import json
import tempfile
import threading
import unittest
from pathlib import Path
from subprocess import TimeoutExpired
from types import SimpleNamespace
from typing import Any, NoReturn, cast
from unittest import mock

from testbed import checks, faults, lab, trace, workload
from testbed import run as tbrun

ROOT = Path(__file__).resolve().parents[2]

SCENARIOS = sorted(p.stem for p in (ROOT / "testbed" / "scenarios").glob("*.json"))


class ScenarioTest(unittest.TestCase):
    def test_every_scenario_loads(self) -> None:
        self.assertTrue(SCENARIOS)
        known = faults.fault_ids()
        for name in SCENARIOS:
            s = workload.load(name)
            for f in s.get("faults", []):
                self.assertIn(f["id"], known, name)

    def test_targets_exist_in_coverage(self) -> None:
        for name in SCENARIOS:
            s = workload.load(name)
            if s.get("expect_failure"):
                self.assertNotIn("target", s, f"{name}: a self-test counts for no target")
                continue
            area, _ = s["target"].split("/")
            data = json.loads((ROOT / "coverage" / f"{area}.json").read_text())
            kinds = {t["id"]: t["kind"] for t in data["targets"]}
            self.assertEqual(kinds.get(s["target"]), "testbed", name)
            for f in s.get("faults", []):
                self.assertIn(f["id"], data["fault_model"], name)

    def test_unknown_key_is_refused(self) -> None:
        with self.assertRaises(workload.ScenarioError):
            workload.check({"name": "x", "duration": 1, "bogus": 1}, "x")

    def test_properties_map_names_to_strings(self) -> None:
        workload.check({"name": "x", "duration": 1, "properties": {"stonith-enabled": "false"}}, "x")
        for bad in ({"stonith-enabled": False}, ["stonith-enabled"], {"stonith-enabled": None}):
            with self.subTest(properties=bad), self.assertRaises(workload.ScenarioError):
                workload.check({"name": "x", "duration": 1, "properties": bad}, "x")

    def test_plan_is_deterministic(self) -> None:
        s = workload.load("attrd-faults")
        self.assertEqual(workload.plan(s, 7), workload.plan(s, 7))
        self.assertNotEqual(workload.plan(s, 7), workload.plan(s, 8))

    def test_plan_faults_do_not_overlap(self) -> None:
        s = workload.load("attrd-faults")
        for seed in range(20):
            p = workload.plan(s, seed)
            fs = sorted(p["faults"], key=lambda f: f["at"])
            self.assertEqual(len(fs), sum(f.get("count", 1) for f in s["faults"]))
            for a, b in itertools.pairwise(fs):
                self.assertLessEqual(a["at"] + a["duration"], b["at"], (seed, a, b))
            self.assertTrue(all(o["at"] < s["duration"] for o in p["ops"]))

    def test_commands(self) -> None:
        import random
        rng = random.Random(1)
        nodes = ["node1", "node2", "node3"]
        for op in workload.OPS:
            argv = workload.command(op, "node1", rng, ["a1"], nodes, 5)
            self.assertIn(argv[0], ("attrd_updater", "crm_attribute", "crm_resource"))
        argv = workload.command("attrd-update", "node1", rng, ["a1"], nodes, 5)
        self.assertEqual(argv[:5], ["attrd_updater", "-n", "a1", "-U", "v5"])


class LabConfigTest(unittest.TestCase):
    def test_corosync_conf(self) -> None:
        conf = lab.corosync_conf(3)
        for i in (1, 2, 3):
            self.assertIn(f"ring0_addr: 198.18.0.{i}", conf)
            self.assertIn(f"name: node{i}", conf)
        self.assertIn("transport: udpu", conf)
        self.assertIn("move_to_root_cgroup: no", conf)

    def test_quote(self) -> None:
        self.assertEqual(lab._quote("a1"), "a1")
        self.assertEqual(lab._quote("<a x='1'/>"), "'<a x='\\''1'\\''/>'")


class TraceTest(unittest.TestCase):
    PCMK = ("Dec 05 09:15:02.123 node2 pacemaker-attrd     [4711] (attrd_peer_update@attrd_corosync.c:282)"
            " \tnotice: Setting a1[node1] in instance_attributes: v1 -> v2 | from node3")

    def test_pacemaker_line(self) -> None:
        ev = trace.parse_pacemaker_line(self.PCMK, 2026)
        assert ev is not None
        self.assertEqual(ev["prog"], "pacemaker-attrd")
        self.assertEqual(ev["pid"], 4711)
        self.assertEqual(ev["func"], "attrd_peer_update")
        self.assertEqual(ev["loc"], "attrd_corosync.c:282")
        self.assertEqual(ev["sev"], "notice")
        self.assertTrue(ev["msg"].startswith("Setting a1[node1]"))
        self.assertEqual(ev["t"], 1796462102123000000)

    def test_pacemaker_line_with_tag_and_without_location(self) -> None:
        line = "Dec  5 09:15:02.5 node1 pacemakerd          [1] (main) mytag\twarning: hello"
        ev = trace.parse_pacemaker_line(line, 2026)
        assert ev is not None
        self.assertEqual((ev["func"], ev["sev"], ev["msg"]), ("main", "warning", "hello"))
        self.assertNotIn("loc", ev)

    # lines of a test-bed run's corosync.log (corosync 3.1.7)
    COROSYNC = ("Dec 04 16:07:27.148 [14] node1 corosync notice  [TOTEM ] A new membership (1.5) was formed. "
                "Members joined: 1")

    def test_corosync_line(self) -> None:
        ev = trace.parse_corosync_line(self.COROSYNC, 2026)
        assert ev is not None
        self.assertEqual((ev["sev"], ev["subsys"], ev["host"], ev["pid"]), ("notice", "TOTEM", "node1", 14))
        self.assertEqual(ev["msg"], "A new membership (1.5) was formed. Members joined: 1")
        self.assertEqual(ev["t"], 1796400447148000000)
        ev = trace.parse_corosync_line("Dec 04 16:07:27.138 [14] node1 corosync warning [WD    ] Watchdog not "
                                       "enabled by configuration", 2026)
        assert ev is not None
        self.assertEqual((ev["sev"], ev["subsys"]), ("warning", "WD"))
        # without the process and the node, as other versions write it
        ev = trace.parse_corosync_line("Dec 05 09:15:02.250 notice  [TOTEM ] A new membership", 2026)
        assert ev is not None
        self.assertEqual((ev["sev"], ev["subsys"], ev["msg"]), ("notice", "TOTEM", "A new membership"))
        self.assertNotIn("host", ev)

    def test_continuations_keep_the_program_and_the_order(self) -> None:
        with tempfile.TemporaryDirectory() as d:
            run = Path(d)
            logdir = run / "node2" / "var-log" / "pacemaker"
            logdir.mkdir(parents=True)
            same_ms = self.PCMK.replace("[4711]", "[4712]").replace("v1 -> v2", "v2 -> v3")
            (logdir / "pacemaker.log").write_text(f"  orphan\n{self.PCMK}\n  continued\n{same_ms}\n")
            cdir = run / "node1" / "var-log" / "corosync"
            cdir.mkdir(parents=True)
            line = self.COROSYNC.replace("Dec 04 16:07:27.148", "Dec 05 09:15:02.123")
            (cdir / "corosync.log").write_text(line + "\n")
            started = datetime.datetime(2026, 12, 5, 9, 0, tzinfo=datetime.UTC)
            events = trace.collect(run, ["node1", "node2"], started)
            self.assertEqual([(e["src"], e["seq"], e["t"] > 0) for e in events],
                             [("node2/pacemaker", 0, False), ("node1/corosync", 0, True),
                              ("node2/pacemaker-attrd", 1, True), ("node2/pacemaker-attrd", 2, True),
                              ("node2/pacemaker-attrd", 3, True)])
            self.assertEqual(events[3]["raw"], "  continued")
            self.assertEqual(events[3]["t"], events[2]["t"])
            self.assertEqual(events[4]["pid"], 4712)

    def test_one_file_keeps_its_order_within_a_millisecond(self) -> None:
        with tempfile.TemporaryDirectory() as d:
            run = Path(d)
            logdir = run / "node1" / "var-log" / "pacemaker"
            logdir.mkdir(parents=True)
            based = self.PCMK.replace("pacemaker-attrd    ", "pacemaker-based    ")
            (logdir / "pacemaker.log").write_text(f"{based}\n{self.PCMK}\n")
            (run / "driver.jsonl").write_text("not json\n")
            events = trace.collect(run, ["node1"], datetime.datetime(2026, 12, 5, tzinfo=datetime.UTC))
            self.assertEqual([(e.get("src"), e["seq"]) for e in events],
                             [(None, 0), ("node1/pacemaker-based", 0), ("node1/pacemaker-attrd", 1)])
            self.assertEqual(events[0], {"type": "unparsed", "raw": "not json", "seq": 0})

    def test_the_year_of_a_log_line(self) -> None:
        with tempfile.TemporaryDirectory() as d:
            run = Path(d)
            logdir = run / "node1" / "var-log" / "pacemaker"
            logdir.mkdir(parents=True)
            line = self.PCMK.replace("Dec 05 09:15:02.123", "{}")
            (logdir / "pacemaker.log").write_text(
                line.format("Dec 31 23:59:59.900") + "\n" + line.format("Jan  1 00:00:00.100") + "\n")
            started = datetime.datetime(2026, 12, 31, 23, 50, tzinfo=datetime.UTC)
            events = trace.collect(run, ["node1"], started)
            self.assertEqual([e["t"] for e in events],
                             [trace.log_time("Dec 31 23:59:59.900", 2026), trace.log_time("Jan 1 00:00:00.100", 2027)])

    def test_collect_orders_and_keeps_continuations(self) -> None:
        with tempfile.TemporaryDirectory() as d:
            run = Path(d)
            (run / "ctl").mkdir()
            (run / "driver.jsonl").write_text(json.dumps({"t": 1796462102200000000, "src": "driver",
                                                          "type": "fault", "id": "hang"}) + "\n")
            (run / "ctl" / "ledger.jsonl").write_text(json.dumps(
                {"t": 1796462102100000000, "node": "node1", "rsc": "p1", "op": "start",
                 "phase": "begin", "rc": None}) + "\n")
            logdir = run / "node2" / "var-log" / "pacemaker"
            logdir.mkdir(parents=True)
            (logdir / "pacemaker.log").write_text(self.PCMK + "\n  continued\n")
            events = trace.collect(run, ["node1", "node2"], datetime.datetime(2026, 12, 5, tzinfo=datetime.UTC))
            self.assertEqual([e["type"] for e in events], ["ledger", "log", "log", "fault"])
            self.assertEqual(events[2]["raw"], "  continued")
            self.assertEqual(len((run / "events.jsonl").read_text().splitlines()), 4)


def ledger(t: int, node: str, rsc: str, op: str, phase: str, rc: int | None = None) -> dict[str, Any]:
    return {"t": t, "src": "ledger", "type": "ledger", "node": node, "rsc": rsc, "op": op,
            "phase": phase, "rc": rc}


class ChecksTest(unittest.TestCase):
    def test_exclusive_handover(self) -> None:
        ev = [ledger(1, "node1", "p1", "start", "begin"), ledger(2, "node1", "p1", "start", "end", 0),
              ledger(3, "node1", "p1", "stop", "begin"), ledger(4, "node1", "p1", "stop", "end", 0),
              ledger(5, "node2", "p1", "start", "begin")]
        self.assertEqual(checks.exclusive(ev), (True, []))

    def test_exclusive_overlap(self) -> None:
        ev = [ledger(1, "node1", "p1", "start", "begin"), ledger(5, "node2", "p1", "start", "begin")]
        ok, d = checks.exclusive(ev)
        self.assertFalse(ok)
        self.assertIn("p1: start on node2", d[0])

    def test_exclusive_failed_stop_keeps_it_active(self) -> None:
        ev = [ledger(1, "node1", "p1", "start", "begin"), ledger(3, "node1", "p1", "stop", "begin"),
              ledger(4, "node3", "p1", "start", "begin")]
        self.assertFalse(checks.exclusive(ev)[0])

    def test_exclusive_power_off_ends_activity(self) -> None:
        ev = [ledger(1, "node1", "p1", "start", "begin"),
              {"t": 2, "src": "driver", "type": "power", "node": "node1", "state": "off"},
              ledger(3, "node2", "p1", "start", "begin")]
        self.assertTrue(checks.exclusive(ev)[0])
        ev[1] = {"t": 2, "src": "driver", "type": "fault", "id": "crash-reboot", "node": "node1"}
        self.assertTrue(checks.exclusive(ev)[0])

    def test_exclusive_ignores_clones(self) -> None:
        ev = [ledger(1, "node1", "pc", "start", "begin"), ledger(2, "node2", "pc", "start", "begin")]
        self.assertTrue(checks.exclusive(ev)[0])

    def test_crash_counts_injected_kills(self) -> None:
        resp = {"t": 10, "src": "node1/pacemakerd", "type": "log", "sev": "error",
                "msg": "Respawning pacemaker-attrd subdaemon after unexpected exit"}
        snap = {"node1": {"daemons": list(checks.DAEMONS)}}
        ok, details = checks.crash(["node1"], [resp], snap)
        self.assertFalse(ok)
        kill = {"t": 0, "src": "driver", "type": "fault", "id": "daemon-crash", "node": "node1",
                "daemon": "pacemaker-attrd"}
        self.assertEqual(checks.crash(["node1"], [kill, resp], snap), (True, []))
        late = dict(resp, t=checks.CASCADE_NS + 1)
        self.assertFalse(checks.crash(["node1"], [kill, resp, late], snap)[0])
        other = dict(resp, src="node2/pacemakerd")
        self.assertFalse(checks.crash(["node1", "node2"], [kill, other],
                                      {**snap, "node2": snap["node1"]})[0])
        snap["node1"]["daemons"].remove("pacemaker-execd")
        self.assertFalse(checks.crash(["node1"], [kill, resp], snap)[0])

    def test_crash_budget_of_a_window(self) -> None:
        snap = {"node1": {"daemons": list(checks.DAEMONS)}}

        def respawn(t: int, d: str) -> dict[str, Any]:
            return {"t": t, "src": "node1/pacemakerd", "type": "log", "sev": "error",
                    "msg": f"Respawning {d} subdaemon after unexpected exit"}

        def kill(t: int, d: str) -> dict[str, Any]:
            return {"t": t, "src": "driver", "type": "fault", "id": "daemon-crash",
                    "node": "node1", "daemon": d}

        based = kill(0, "pacemaker-based")
        cascade = [respawn(10, d) for d in ("pacemaker-based", "pacemaker-attrd",
                                            "pacemaker-controld", "pacemaker-fenced")]
        self.assertEqual(checks.crash(["node1"], [based, *cascade], snap), (True, []))
        # a loop of the killed daemon in the window: the second respawn counts
        attrd = kill(0, "pacemaker-attrd")
        ok, details = checks.crash(["node1"], [attrd, respawn(10, "pacemaker-attrd"),
                                               respawn(20, "pacemaker-attrd")], snap)
        self.assertFalse(ok)
        self.assertIn("pacemaker-attrd exited unexpectedly 1 time(s)", details[0])
        # a daemon that does not depend on the killed one
        self.assertFalse(checks.crash(["node1"], [attrd, respawn(10, "pacemaker-execd")], snap)[0])
        # two kills: one respawn each
        again = kill(30 * 10**9, "pacemaker-attrd")
        self.assertTrue(checks.crash(["node1"], [attrd, respawn(10, "pacemaker-attrd"), again,
                                                 respawn(31 * 10**9, "pacemaker-attrd")], snap)[0])

    def test_cascade_window(self) -> None:
        s = 1_000_000_000

        def ev(t: int, typ: str, fid: str | None = None, **kw: Any) -> dict[str, Any]:
            e: dict[str, Any] = {"t": t * s, "src": "driver", "type": typ, **kw}
            if fid:
                e["id"] = fid
            return e

        kill = ev(10, "fault", "daemon-crash", node="node2", daemon="pacemaker-based")
        part = ev(40, "fault", "partition", groups=[["node1"], ["node2", "node3"]])
        delay = ev(15, "fault", "delay", node="node1")
        hang = ev(20, "fault", "hang", node="node1")
        agent = ev(25, "fault", "agent-failure", nodes=["node1", "node2", "node3"])

        def window(*events: dict[str, Any]) -> list[tuple[str, int, int]]:
            return [(w.node, w.lo, w.hi) for w in checks.cascades([kill, *events])]

        self.assertEqual(window(), [("node2", 9 * s, 130 * s)])
        # a delay on another node leaves the window open; a hang anywhere closes it
        self.assertEqual(window(delay, part), [("node2", 9 * s, 39 * s)])
        self.assertEqual(window(delay, hang, part), [("node2", 9 * s, 19 * s)])
        self.assertEqual(window(agent), [("node2", 9 * s, 24 * s)])
        # the end of a fault that began before the kill closes it, as do heal-all and power
        self.assertEqual(window(ev(15, "heal", "partition", groups=[["node1"], ["node2", "node3"]])),
                         [("node2", 9 * s, 14 * s)])
        self.assertEqual(window(ev(15, "heal", "delay", node="node1")), [("node2", 9 * s, 130 * s)])
        self.assertEqual(window(ev(30, "heal-all")), [("node2", 9 * s, 29 * s)])
        self.assertEqual(window(ev(30, "power", node="node3", state="off")),
                         [("node2", 9 * s, 29 * s)])
        # an event right after the kill: the window lasts until it, or 1 s after the kill
        power = ev(30, "power", node="node3", state="off")
        for after, end in ((0.5, 10.5), (1.0, 11.0), (1.5, 11.0), (2.0, 11.0), (2.5, 11.5)):
            with self.subTest(after=after):
                self.assertEqual(window(dict(power, t=int((10 + after) * s))), [("node2", 9 * s, int(end * s))])
        # the end of the kill itself, and a kill on another node, leave it open
        self.assertEqual(window(ev(18, "heal", "daemon-crash", node="node2"),
                                ev(19, "fault", "daemon-crash", node="node1", daemon="pacemaker-attrd"))[0],
                         ("node2", 9 * s, 130 * s))
        lost = {"t": 50 * s, "src": "node2/pacemaker-attrd", "type": "log", "sev": "crit",
                "msg": "Lost connection to Corosync process group, shutting down"}
        self.assertFalse(checks.bad_news([kill, part, lost])[0])
        self.assertTrue(checks.bad_news([kill, dict(lost, t=int(9.5 * s))])[0])

    def test_bad_news_after_an_injected_kill(self) -> None:
        kill = {"t": 0, "src": "driver", "type": "fault", "id": "daemon-crash", "node": "node3",
                "daemon": "pacemaker-based"}
        lost = {"t": 5, "src": "node3/pacemaker-attrd", "type": "log", "sev": "crit",
                "msg": "Lost connection to the CIB manager, shutting down"}
        self.assertTrue(checks.bad_news([kill, lost])[0])
        self.assertFalse(checks.bad_news([kill, dict(lost, src="node1/pacemaker-attrd")])[0])
        self.assertFalse(checks.bad_news([lost])[0])
        err = {"t": 6, "src": "node3/pacemaker-controld", "type": "log", "sev": "error",
               "msg": "Input I_ERROR received in state S_IDLE from handle_cib_disconnect"}
        self.assertTrue(checks.bad_news([kill, err])[0])
        self.assertFalse(checks.bad_news([err])[0])
        trans = dict(err, sev="warning", msg="State transition S_IDLE -> S_RECOVERY | input=I_ERROR "
                     "cause=C_FSA_INTERNAL origin=handle_cib_disconnect")
        self.assertTrue(checks.bad_news([kill, trans])[0])
        self.assertFalse(checks.bad_news([trans])[0])
        # only the I_ERROR of losing the daemon that was killed
        attrd = dict(kill, daemon="pacemaker-attrd")
        self.assertFalse(checks.bad_news([attrd, err])[0])
        other = dict(err, msg="Input I_ERROR received in state S_IDLE from do_lrm_control")
        self.assertFalse(checks.bad_news([kill, other])[0])
        # storms, loops and assertions are never expected, even worded like a lost connection
        fatal = dict(lost, msg="Triggered fatal assertion at x.c:1 : y, shutting down")
        self.assertFalse(checks.bad_news([kill, fatal])[0])

    def test_sanitizer(self) -> None:
        with tempfile.TemporaryDirectory() as d:
            s = Path(d) / "node1" / "var-log" / "sanitizer"
            s.mkdir(parents=True)
            (s / "asan.12").write_text("")
            self.assertTrue(checks.sanitizer(Path(d), ["node1"])[0])
            (s / "ubsan.13").write_text("scores.c:172:12: runtime error: signed integer overflow\n")
            ok, details = checks.sanitizer(Path(d), ["node1"])
            self.assertFalse(ok)
            self.assertIn("signed integer overflow", details[0])

    def test_bad_news(self) -> None:
        ev = [{"src": "node1/pacemaker-controld", "type": "log", "sev": "error", "msg": "x"},
              {"src": "node1/pacemaker-controld", "type": "log", "sev": "warning",
               "msg": "DC election storm detected: 5 wins in 2 seconds"}]
        ok, details, errors, resyncs = checks.bad_news(ev)
        self.assertFalse(ok)
        self.assertEqual(errors, 1)
        self.assertEqual(len(details), 1)
        resync = {"src": "node2/pacemaker-based", "type": "log", "sev": "notice",
                  "msg": "Local CIB 0.12.803.c2 differs from node1: 0.12.801.d7 0x50c0"}
        self.assertEqual(checks.bad_news([resync]), (True, [], 0, 1))

    CRM_MON = ('<pacemaker-result><summary><current_dc present="true" name="{dc}"/></summary>'
               '<nodes><node name="node1" online="true"/><node name="node2" online="{o2}"/></nodes>'
               '</pacemaker-result>')

    def test_single_dc(self) -> None:
        snap = {n: {"crm_mon": self.CRM_MON.format(dc="node1", o2="true")} for n in ("node1", "node2")}
        self.assertEqual(checks.single_dc(["node1", "node2"], snap), (True, []))
        snap["node2"]["crm_mon"] = self.CRM_MON.format(dc="node2", o2="true")
        self.assertFalse(checks.single_dc(["node1", "node2"], snap)[0])
        snap["node2"]["crm_mon"] = self.CRM_MON.format(dc="node1", o2="false")
        self.assertFalse(checks.single_dc(["node1", "node2"], snap)[0])

    def test_cib_agree_ignores_volatile_attributes(self) -> None:
        a = '<cib admin_epoch="0" epoch="5" num_updates="3" cib-last-written="x"><configuration/></cib>'
        b = '<cib admin_epoch="0" epoch="5" num_updates="3" cib-last-written="y"><configuration/></cib>'
        self.assertTrue(checks.cib_agree(["n1", "n2"], {"n1": {"cib": a}, "n2": {"cib": b}})[0])
        c = b.replace('epoch="5"', 'epoch="6"')
        self.assertFalse(checks.cib_agree(["n1", "n2"], {"n1": {"cib": a}, "n2": {"cib": c}})[0])

    def test_attrd_converge(self) -> None:
        snap = {"n1": {"attrs": {"a1": [["n1", "v1"]]}}, "n2": {"attrs": {"a1": [["n1", "v1"]]}}}
        self.assertTrue(checks.attrd_converge(["n1", "n2"], snap)[0])
        snap["n2"]["attrs"]["a1"] = [["n1", "v2"]]
        self.assertFalse(checks.attrd_converge(["n1", "n2"], snap)[0])


class FakeNode:
    def __init__(self, name: str) -> None:
        self.name, self.running = name, False


class FakeLab:
    """Records boots and kills; a boot fails while `fail_boot` is set."""

    def __init__(self, ctl: Path) -> None:
        self.ctl, self.fail_boot = ctl, False
        self.calls: list[tuple[str, str]] = []
        self.nodes = [FakeNode(f"node{i}") for i in (1, 2, 3)]

    def node(self, name: str) -> FakeNode:
        return next(n for n in self.nodes if n.name == name)

    def boot(self, n: FakeNode) -> None:
        if self.fail_boot:
            raise lab.LabError(f"{n.name} did not start")
        self.calls.append(("boot", n.name))
        n.running = True

    def kill(self, n: FakeNode) -> None:
        self.calls.append(("kill", n.name))
        n.running = False

    def exec(self, _n: FakeNode, argv: list[str], timeout: float = 60) -> NoReturn:
        raise TimeoutExpired(argv, timeout)


class AnsweringLab(FakeLab):
    """Answers every command with success and records it; a node may be made unreachable."""

    def __init__(self, ctl: Path) -> None:
        super().__init__(ctl)
        self.argvs: list[list[str]] = []
        self.down: set[str] = set()

    def exec(self, n: FakeNode, argv: list[str], timeout: float = 60) -> Any:  # noqa: ARG002
        if n.name in self.down:
            raise lab.LabError(f"{n.name} is not running")
        self.argvs.append(argv)
        return SimpleNamespace(returncode=0, stdout="", stderr="")


class FakeRecorder:
    def __init__(self) -> None:
        self.events: list[dict[str, Any]] = []

    def event(self, src: str, typ: str, **kw: Any) -> None:
        self.events.append({"src": src, "type": typ, **kw})


class DriverTest(unittest.TestCase):
    def setUp(self) -> None:
        d = tempfile.TemporaryDirectory()
        self.addCleanup(d.cleanup)
        self.lab, self.rec = FakeLab(Path(d.name)), FakeRecorder()
        # the fakes stand in for the lab and the recorder (duck typing)
        self.fence = faults.FenceService(cast(lab.Lab, self.lab), cast(trace.Recorder, self.rec))

    def test_failed_fencing_reboot_is_recorded_and_retried(self) -> None:
        self.fence._power_off("node2")
        self.lab.fail_boot = True
        self.fence._power_on("node2")  # what the Timer runs: it must not raise
        self.assertIn("node2", self.fence.off)
        self.assertEqual(self.rec.events[-1]["type"], "fault-error")
        self.assertEqual(self.rec.events[-1]["id"], "fence-power-on")
        self.lab.fail_boot = False
        self.fence.power_on_all()
        self.assertNotIn("node2", self.fence.off)
        self.assertTrue(self.lab.node("node2").running)

    def test_crash_reboot_heal_leaves_a_fenced_node_to_the_fence_service(self) -> None:
        # the rule the shared lock makes atomic; the race itself needs threads and is not tested
        inj = faults.Injector(cast(lab.Lab, self.lab), cast(trace.Recorder, self.rec), self.fence, netem=False)
        fault = {"id": "crash-reboot", "node": "node2"}
        self.fence._power_off("node2")
        inj.heal(fault)
        self.assertNotIn(("boot", "node2"), self.lab.calls)
        self.fence._power_on("node2")
        self.assertEqual(self.lab.calls.count(("boot", "node2")), 1)

    def test_configure_reports_a_timeout_as_a_setup_error(self) -> None:
        with self.assertRaises(lab.LabError):
            tbrun.configure(cast(lab.Lab, self.lab))

    def test_configure_overrides_properties(self) -> None:
        fl = AnsweringLab(self.lab.ctl)
        tbrun.configure(cast(lab.Lab, fl), {"stonith-enabled": "false"})
        props = {a[4]: a[6] for a in fl.argvs if a[:3] == ["crm_attribute", "-t", "crm_config"]}
        self.assertEqual(props, {**tbrun.PROPERTIES, "stonith-enabled": "false"})
        self.assertEqual(tbrun.PROPERTIES["stonith-enabled"], "true")

    def test_snapshot_keeps_a_node_that_went_down(self) -> None:
        fl = AnsweringLab(self.lab.ctl)
        for n in fl.nodes:
            n.running = True
        fl.down = {"node2"}
        snap = tbrun.take_snapshot(cast(lab.Lab, fl), ["a1"])
        self.assertIn("node2 is not running", snap["node2"]["error"])
        self.assertNotIn("error", snap["node1"])

    def request(self, action: str = "reboot") -> Path:
        (self.lab.ctl / "fence").mkdir(exist_ok=True)
        req = self.lab.ctl / "fence" / "r1.req"
        req.write_text(json.dumps({"id": "r1", "action": action, "target": "node2", "from": "node1"}))
        return req

    def test_a_late_answer_is_dropped_when_the_service_closes(self) -> None:
        self.fence.mode, self.fence.late_by = "late", 3600.0
        req = self.request()
        worker = threading.Thread(target=self.fence._handle, args=(req,))
        self.fence.workers.append(worker)
        worker.start()
        while worker.is_alive() and not any(e["type"] == "power" for e in self.rec.events):
            worker.join(timeout=0.01)  # until it has powered the node off and waits
        self.assertTrue(worker.is_alive())
        self.fence.close()
        self.assertFalse(worker.is_alive())
        self.assertNotIn("fence-resp", [e["type"] for e in self.rec.events])
        self.assertFalse((self.lab.ctl / "fence" / "r1.resp").exists())
        self.assertEqual(self.fence.timers, [])

    def test_a_closed_service_answers_nothing(self) -> None:
        req = self.request()
        self.fence.close()
        self.fence._handle(req)
        self.assertEqual(self.rec.events, [])
        self.assertEqual(self.lab.calls, [])

    def test_close_cancels_a_pending_reboot(self) -> None:
        self.fence.reboot_after = 3600.0
        self.fence._handle(self.request())
        self.assertEqual(len(self.fence.timers), 1)
        self.fence.close()
        self.fence.timers[0].join(timeout=5)
        self.assertFalse(self.fence.timers[0].is_alive())
        self.assertEqual(self.lab.calls, [("kill", "node2")])

    def test_fence_failure_changes_nothing_when_its_node_is_unknown(self) -> None:
        inj = faults.Injector(cast(lab.Lab, self.lab), cast(trace.Recorder, self.rec), self.fence, netem=False)
        fault = {"id": "fence-failure", "mode": "late", "late_by": 5, "node": "@p1"}
        with self.assertRaises(lab.LabError):  # no node runs: nobody can tell where p1 is
            inj.inject(fault)
        self.assertEqual((self.fence.mode, self.fence.late_by, fault["node"]), ("pass", 20.0, "@p1"))

    def test_fence_failure_heal_restores_the_defaults(self) -> None:
        inj = faults.Injector(cast(lab.Lab, self.lab), cast(trace.Recorder, self.rec), self.fence, netem=False)
        fault = {"id": "fence-failure", "mode": "late", "late_by": 5}
        inj.inject(fault)
        self.assertEqual((self.fence.mode, self.fence.late_by), ("late", 5))
        inj.heal(fault)
        self.assertEqual((self.fence.mode, self.fence.late_by), ("pass", faults.FenceService.LATE_BY))


class RunsTest(unittest.TestCase):
    """`run` without a container: carry_out stands in for the cluster."""

    def setUp(self) -> None:
        d = tempfile.TemporaryDirectory()
        self.addCleanup(d.cleanup)
        self.out = Path(d.name)
        self.calls: list[int] = []

    def carry_out(self, _s: dict[str, Any], seed: int, run_dir: Path,
                  summary: dict[str, Any]) -> tuple[dict[str, Any], bool]:
        self.calls.append(seed)
        summary["nodes"] = ["node1"]
        (run_dir / "driver.jsonl").write_text(json.dumps({"t": 1, "src": "driver", "type": "stopped"}) + "\n")
        if seed == 1:
            raise lab.LabError("the cluster did not settle after start")
        summary["faults"] = []
        return {}, True

    def main(self, *args: str) -> int:
        with mock.patch.object(tbrun, "carry_out", self.carry_out), \
                mock.patch.object(checks, "run_all", lambda *_: {"c": {"ok": True}}), \
                contextlib.redirect_stdout(io.StringIO()), contextlib.redirect_stderr(io.StringIO()):
            return tbrun.main(["run", "attrd-basic", "--runs", "3", "--out", str(self.out), *args])

    def summary(self, seed: int) -> dict[str, Any]:
        out: dict[str, Any] = json.loads((self.out / f"attrd-basic-{seed}" / "summary.json").read_text())
        return out

    def test_a_run_that_cannot_be_carried_out_fails_and_the_others_go_on(self) -> None:
        self.assertEqual(self.main(), 2)
        self.assertEqual(self.calls, [0, 1, 2])
        self.assertEqual([self.summary(i)["passed"] for i in range(3)], [True, False, True])
        self.assertEqual(self.summary(1)["error"], "the cluster did not settle after start")
        self.assertEqual(self.summary(1)["events"], 1)  # its trace is kept
        self.assertNotIn("checks", self.summary(1))
        self.assertNotIn("error", self.summary(0))

    def test_resume_takes_the_recorded_runs(self) -> None:
        self.main("--seed", "0")
        self.calls.clear()
        (self.out / "attrd-basic-2" / "summary.json").unlink()  # cut short before its summary
        self.assertEqual(self.main("--resume", "--seed", "1"), 2)  # seed 1 keeps its error
        self.assertEqual(self.calls, [2, 3])
        self.assertTrue(self.summary(2)["passed"])
        self.assertEqual(self.main(), 2)  # without --resume, a run's directory is not reused
        self.assertEqual(self.calls, [2, 3])

    def test_resume_refuses_runs_of_another_image(self) -> None:
        self.assertEqual(self.main("--image", "a"), 2)
        self.assertEqual(self.summary(0)["image"], "a")
        self.calls.clear()
        self.assertEqual(self.main("--resume", "--image", "b"), 2)
        self.assertEqual(self.calls, [])
        self.assertEqual(self.main("--resume", "--image", "a"), 2)  # only seed 1's error remains
        self.assertEqual(self.calls, [])

    def test_campaign_counts_errors_among_the_failed_runs(self) -> None:
        s = workload.load("attrd-basic")
        rec = tbrun.campaign(s, [{"seed": 0, "passed": True}, {"seed": 1, "passed": False, "error": "x"},
                                 {"seed": 2, "passed": False}], "0" * 40, None)
        self.assertEqual(rec["result"], {"events": 0, "passed": 1, "failed": 2, "errors": 1})
        rec = tbrun.campaign(s, [{"seed": 0, "passed": True}], "0" * 40, None)
        self.assertNotIn("errors", rec["result"])


class CampaignTest(unittest.TestCase):
    def test_record_is_a_valid_campaign(self) -> None:
        from scripts import inventory
        from tests.scripts.test_inventory import SHA, Fixture
        s = workload.load("attrd-faults")
        summaries = [{"seed": 0, "passed": True, "events": 10, "faults": ["hang", "partition"]},
                     {"seed": 1, "passed": False, "events": 12, "faults": ["crash-reboot"]}]
        rec = tbrun.campaign(s, summaries, SHA, "abc")
        self.assertEqual(rec["result"], {"events": 22, "passed": 1, "failed": 1})
        self.assertEqual(rec["params"]["faults"], ["crash-reboot", "hang", "partition"])
        with tempfile.TemporaryDirectory() as d:
            fx = Fixture(Path(d))
            area = json.loads((ROOT / "coverage" / "cluster.json").read_text())
            for t in area["targets"]:  # the fixture has no upstream source of the daemons
                t["upstream"] = []
            fx.areas["cluster"] = area
            rec = copy.deepcopy(rec)
            rec["id"] = "C-0004"
            rec["triage"] = [{"finding": "F-0001"}]
            fx.campaigns["C-0004"] = rec
            self.assertEqual(fx.errors(), [])
            self.assertIn("cluster/faults", inventory.report(fx.check()))
