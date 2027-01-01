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
import os
import random
import subprocess
import tempfile
import threading
import unittest
import xml.etree.ElementTree as ET
from pathlib import Path
from subprocess import TimeoutExpired
from types import SimpleNamespace
from typing import Any, NoReturn, cast
from unittest import mock

from testbed import checks, faults, lab, logcat, probe, trace, workload
from testbed import run as tbrun
from tests.scripts import logsite

ROOT = Path(__file__).resolve().parents[2]

SCENARIOS = sorted(p.stem for p in (ROOT / "testbed" / "scenarios").glob("*.json"))


class ScenarioTest(unittest.TestCase):
    def test_every_scenario_loads(self) -> None:
        self.assertTrue(SCENARIOS)
        known = faults.fault_ids()
        for name in SCENARIOS:
            s = workload.load(name)
            for f in s.get("faults", []) + [st["fault"] for st in s.get("steps", []) if "fault" in st]:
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
            for f in s.get("faults", []) + [st["fault"] for st in s.get("steps", []) if "fault" in st]:
                self.assertIn(f["id"], data["fault_model"], name)

    def test_unknown_key_is_refused(self) -> None:
        with self.assertRaises(workload.ScenarioError):
            workload.check({"name": "x", "duration": 1, "bogus": 1}, "x")

    def test_two_node_is_for_two_nodes(self) -> None:
        workload.check({"name": "x", "two_node": True, "nodes": 2}, "x")
        for s in ({"two_node": True}, {"two_node": True, "nodes": 3}, {"two_node": 1, "nodes": 2},
                  {"two_node": False, "nodes": 2}):
            with self.assertRaisesRegex(workload.ScenarioError, "two_node"):
                workload.check({"name": "x", **s}, "x")

    def test_properties_map_names_to_strings(self) -> None:
        workload.check({"name": "x", "duration": 1, "properties": {"stonith-enabled": "false"}}, "x")
        for bad in ({"stonith-enabled": False}, ["stonith-enabled"], {"stonith-enabled": None}):
            with self.subTest(properties=bad), self.assertRaises(workload.ScenarioError):
                workload.check({"name": "x", "duration": 1, "properties": bad}, "x")

    STEPS: list[dict[str, Any]] = [
        {"fault": {"id": "crash-reboot", "node": "node1", "disk": "keep"}},
        {"wait": "node-offline", "node": "node1", "timeout": 60},
        {"command": ["crm_attribute", "-N", "node1", "-n", "r-a1", "-l", "reboot", "-v", "v1"],
         "node": "node2"},
        {"wait": "attribute", "node": "node3", "name": "r-a1", "host": "node1", "value": "v1",
         "timeout": 30},
        {"heal": "crash-reboot"},
        {"wait": "settled", "timeout": 120},
    ]

    def steps_scenario(self, steps: list[dict[str, Any]] | None = None, **kw: Any) -> dict[str, Any]:
        return {"name": "x", "steps": copy.deepcopy(self.STEPS if steps is None else steps), **kw}

    POINT: dict[str, Any] = {"id": "delay", "daemon": "pacemaker-based", "name": "sync",
                             "point": {"function": "cib_process_sync"}, "nodes": ["node2", "node3"]}

    def test_stops_at_a_point_are_checked(self) -> None:
        stop: list[dict[str, Any]] = [{"fault": self.POINT},
                                      {"wait": "stopped", "stop": "sync", "timeout": 60},
                                      {"heal": "sync"}]
        workload.check(self.steps_scenario(stop), "x")
        workload.check(self.steps_scenario(stop[:2]), "x")  # heal_all ends it
        self.assertEqual(workload.fault_fields(self.POINT), workload.POINT_FIELDS)
        lib = {**self.POINT, "point": {"function": "cib_process_replace", "return": True,
                                       "object": "libcib"}}
        workload.check(self.steps_scenario([{"fault": lib}, *stop[1:]]), "x")
        pause = {"fault": {**self.PAUSE, "node": "node3", "daemon": "pacemaker-based"}}
        bad: dict[str, list[dict[str, Any]]] = {
            "no nodes": [{"fault": {k: v for k, v in self.POINT.items() if k != "nodes"}}, *stop[1:]],
            "an unknown node": [{"fault": {**self.POINT, "nodes": ["node2", "node4"]}}, *stop[1:]],
            "a node besides the nodes": [{"fault": {**self.POINT, "node": "node2"}}, *stop[1:]],
            "a bad function": [{"fault": {**self.POINT, "point": {"function": "a;b"}}}, *stop[1:]],
            "an unknown object": [{"fault": {**self.POINT, "point": {"function": "f", "object": "libc"}}},
                                  *stop[1:]],
            "no wait": [stop[0]],
            "healed before the wait": [stop[0], stop[2], stop[1]],
            "a wait for a pause": [{"fault": {**self.PAUSE, "name": "sync"}}, stop[1]],
            "waited for twice": [*stop[:2], stop[1]],
            "a wait longer than the helper's": [stop[0], {**stop[1], "timeout": probe.STOP_WAIT + 1}],
            "a pause on a candidate node": [pause, stop[0], *stop[1:]],
        }
        for why, steps in bad.items():
            with self.subTest(why), self.assertRaises(workload.ScenarioError):
                workload.check(self.steps_scenario(steps), "x")

    def test_steps_are_checked(self) -> None:
        workload.check(self.steps_scenario(), "x")
        workload.check(self.steps_scenario([{"fault": {"id": "fence-failure", "mode": "lie", "node": "@p1"}}]), "x")
        self.assertEqual(set(workload.FAULT_FIELDS), faults.fault_ids())
        for fid, fields in workload.FAULT_FIELDS.items():  # what fault_instance fills in suffices
            f = workload.fault_instance({"id": fid}, random.Random(0), ["node1", "node2", "node3"], 10)
            self.assertLessEqual(fields, set(f), fid)
        cmd = self.STEPS[2]
        hang = {"id": "hang", "node": "node1"}
        bad: dict[str, Any] = {
            "with ops": self.steps_scenario(ops={"attrd-update": 1}),
            "with faults": self.steps_scenario(faults=[{"id": "hang"}]),
            "empty": self.steps_scenario([]),
            "not an object": self.steps_scenario(["wait"]),  # type: ignore[list-item]
            "two kinds": self.steps_scenario([{**cmd, "heal": "hang"}]),
            "no kind": self.steps_scenario([{"node": "node1"}]),
            "unknown key": self.steps_scenario([{**cmd, "at": 1}]),
            "unknown node": self.steps_scenario([{**cmd, "node": "node4"}]),
            "empty command": self.steps_scenario([{**cmd, "command": []}]),
            "rc not an integer": self.steps_scenario([{**cmd, "rc": "0"}]),
            "no rc allowed": self.steps_scenario([{**cmd, "rc": []}]),
            "one of the rc not an integer": self.steps_scenario([{**cmd, "rc": [0, "1"]}]),
            "fault without id": self.steps_scenario([{"fault": {"node": "node1"}}]),
            "unknown fault": self.steps_scenario([{"fault": {"id": "meteor", "node": "node1"}}]),
            "fault without its fields": self.steps_scenario([{"fault": {"id": "daemon-crash", "node": "node1"}}]),
            "fault on an unknown node": self.steps_scenario([{"fault": {"id": "hang", "node": "n9"}}]),
            "@ for another fault": self.steps_scenario([{"fault": {"id": "hang", "node": "@p1"}}]),
            "fault twice": self.steps_scenario([{"fault": hang}, {"fault": hang}]),
            "heal without fault": self.steps_scenario([{"heal": "hang"}]),
            "heal twice": self.steps_scenario([{"fault": hang}, {"heal": "hang"}, {"heal": "hang"}]),
            "unknown wait": self.steps_scenario([{"wait": "forever", "timeout": 1}]),
            "wait without node": self.steps_scenario([{"wait": "node-online", "timeout": 1}]),
            "wait without timeout": self.steps_scenario([{"wait": "settled"}]),
            "zero timeout": self.steps_scenario([{"wait": "settled", "timeout": 0}]),
            "boolean timeout": self.steps_scenario([{"wait": "settled", "timeout": True}]),
            "attribute of an unknown host": self.steps_scenario([{**self.STEPS[3], "host": "n9"}]),
            "attribute value not a string": self.steps_scenario([{**self.STEPS[3], "value": 1}]),
            "pause without node": self.steps_scenario([{"fault": {"id": "delay", "daemon": "pacemaker-attrd"}}]),
            "name not a string": self.steps_scenario([{"fault": {**hang, "name": 1}}]),
            "same name twice": self.steps_scenario([{"fault": {**hang, "name": "x"}},
                                                    {"fault": {**self.PAUSE, "name": "x"}}]),
            "heal by id of a named fault": self.steps_scenario([{"fault": {**hang, "name": "x"}},
                                                                {"heal": "hang"}]),
            "background not a boolean": self.steps_scenario([{**cmd, "background": 1}]),
            "background never waited for": self.steps_scenario([{**cmd, "background": True}]),
            "wait for a foreground command": self.steps_scenario(
                [cmd, {"wait": "command", "of": 0, "timeout": 1}]),
            "wait for a command twice": self.steps_scenario(
                [{**cmd, "background": True}, {"wait": "command", "of": 0, "timeout": 1},
                 {"wait": "command", "of": 0, "timeout": 1}]),
            "wait for a later command": self.steps_scenario(
                [{"wait": "command", "of": 1, "timeout": 1}, {**cmd, "background": True}]),
            "log without text": self.steps_scenario([{**self.LOG, "text": ""}]),
            "log daemon not a string": self.steps_scenario([{**self.LOG, "daemon": None}]),
            "log of an unknown daemon": self.steps_scenario([{**self.LOG, "daemon": "attrd"}]),
            "pause of an unknown daemon": self.steps_scenario([{"fault": {**self.PAUSE, "daemon": "sshd"}}]),
            "the same pause twice": self.steps_scenario([{"fault": {**self.PAUSE, "name": "a"}},
                                                         {"fault": {**self.PAUSE, "name": "b"}}]),
            "two netem delays on a node": self.steps_scenario(
                [{"fault": {"id": "delay", "node": "node1", "ms": 5, "name": "a"}},
                 {"fault": {"id": "delay", "node": "node1", "ms": 9, "name": "b"}}]),
            "log without daemon": self.steps_scenario(
                [{k: v for k, v in self.LOG.items() if k != "daemon"}]),
        }
        for why, s in bad.items():
            with self.subTest(why), self.assertRaises(workload.ScenarioError):
                workload.check(s, "x")

    PAUSE: dict[str, Any] = {"id": "delay", "node": "node1", "daemon": "pacemaker-attrd"}
    LOG: dict[str, Any] = {"wait": "log", "node": "node1", "daemon": "pacemaker-attrd",
                           "text": "Started attrd round", "timeout": 5}

    def test_pauses_background_commands_and_log_waits_are_accepted(self) -> None:
        cmd = self.STEPS[2]
        workload.check(self.steps_scenario([
            {"fault": {**self.PAUSE, "name": "a"}},
            {"fault": {**self.PAUSE, "node": "node2", "name": "b"}},
            {**cmd, "background": True},
            {"heal": "b"},
            self.LOG,
            {"wait": "command", "of": 2, "timeout": 30},
            {"heal": "a"},
            {"fault": {**self.PAUSE, "name": "a"}},
            {"heal": "a"},
            {**cmd, "background": False},
            {**cmd, "rc": [0, 105]},
            {"fault": {**self.PAUSE, "name": "c"}},
            {"fault": {"id": "delay", "node": "node1", "ms": 5}},  # netem and a pause on one node
            {"wait": "log", "node": "node2", "daemon": "pacemakerd", "text": "x", "timeout": 1},
        ]), "x")
        self.assertEqual(workload.fault_fields(self.PAUSE), {"node", "daemon"})
        self.assertEqual(workload.fault_fields({"id": "delay"}), {"node", "ms"})

    def test_plan_of_steps(self) -> None:
        s = self.steps_scenario()
        p = workload.plan(s, 3)
        self.assertEqual((p["steps"], p["ops"], p["faults"]), (self.STEPS, [], []))
        self.assertEqual(p, workload.plan(s, 3))
        p["steps"][0]["fault"]["node"] = "node2"  # a run's changes to its plan stay there
        self.assertEqual(s["steps"][0]["fault"]["node"], "node1")
        self.assertEqual(workload.workload_names(s), ["crm_attribute"])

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
        self.assertNotIn("two_node", conf)
        two = lab.corosync_conf(2, two_node=True)
        self.assertIn("quorum {\n    provider: corosync_votequorum\n    two_node: 1\n}\n", two)
        self.assertEqual(two.replace("    two_node: 1\n", ""), lab.corosync_conf(2))

    def test_sanitizer_environment(self) -> None:
        """Both sanitizers get AddressSanitizer's log_path; the preloaded library gives UBSan its
        own (testbed/lab.py says why)."""
        cluster = lab.Lab(ROOT / "nowhere")
        env = cluster.node_env(cluster.nodes[0])
        for options in (env["ASAN_OPTIONS"], env["UBSAN_OPTIONS"]):
            self.assertIn("log_path=/var/log/sanitizer/asan:", options)
        self.assertIn(":verify_asan_link_order=0", env["ASAN_OPTIONS"])
        self.assertIn(f":suppressions={lab.SUPPRESSIONS}", env["UBSAN_OPTIONS"])
        self.assertEqual(env["LD_PRELOAD"], str(lab.REPORT_PATH_LIB))

    def test_every_suppression_names_a_finding(self) -> None:
        finding = None
        for line in (ROOT / "testbed" / "sanitizer" / "ubsan.supp").read_text().splitlines():
            if line.startswith("#"):
                finding = next((w.rstrip(":") for w in line.split() if w.startswith("findings/")), None)
            elif line:
                self.assertRegex(line, r"^[a-z-]+:\w+$")  # one check in one function
                assert finding is not None, line
                self.assertTrue((ROOT / finding).is_file(), finding)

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

    def test_wait_local(self) -> None:
        def log(node: str, seq: int, msg: str) -> dict[str, Any]:
            return {"t": seq, "seq": seq, "src": f"{node}/pacemaker-attrd", "type": "log",
                    "sev": "notice", "msg": msg, **logsite.stamp(msg)}
        ack = "Alerting client c1 for reached local sync point"
        unchanged_peer = "a1[node2] from node1 is unchanged (v1)"
        unchanged_own = "a1[node2] from node2 is unchanged (v1)"
        done = "Processed update request from peer node1: complete"
        # An unchanged value from a peer, then the answer: the peer's update answered it.
        ok, d = checks.wait_local([log("node2", 1, unchanged_peer), log("node2", 2, ack)])
        self.assertFalse(ok)
        self.assertEqual(d, ["node2: client c1 answered while applying an update from node1"])
        # Its own value among them, or none since the last request, or another node's log.
        self.assertTrue(checks.wait_local([log("node2", 1, unchanged_peer),
                                           log("node2", 2, unchanged_own),
                                           log("node2", 3, ack)])[0])
        self.assertTrue(checks.wait_local([log("node2", 1, unchanged_peer), log("node2", 2, done),
                                           log("node2", 3, ack)])[0])
        # A respawned attribute manager starts afresh.
        self.assertTrue(checks.wait_local([log("node2", 1, unchanged_peer),
                                           dict(log("node2", 2, ack), pid=7)])[0])
        # Any operation ends the request: a peer's update-both, then an update of the delay
        # only that answers the client.
        both = "Processed update-both request from peer node1: complete"
        self.assertTrue(checks.wait_local([log("node2", 1, unchanged_peer), log("node2", 2, both),
                                           log("node2", 3, ack)])[0])
        self.assertTrue(checks.wait_local([log("node2", 1, unchanged_peer),
                                           log("node3", 2, ack)])[0])
        # The order of the node's file (seq), not the order of the list.
        self.assertTrue(checks.wait_local([log("node2", 2, unchanged_peer),
                                           log("node2", 1, ack)])[0])
        # A cluster sync point and other programs are not judged.
        self.assertTrue(checks.wait_local([
            log("node2", 1, unchanged_peer),
            log("node2", 2, "Alerting client c1 for reached cluster sync point"),
            dict(log("node2", 3, ack), src="node2/pacemaker-controld")])[0])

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
        debug = dict(err, sev="debug", msg="Processing I_ERROR: [ state=S_NOT_DC "
                     "cause=C_FSA_INTERNAL origin=handle_cib_disconnect ]")
        self.assertTrue(checks.bad_news([kill, debug])[0])
        self.assertFalse(checks.bad_news([debug])[0])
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

    def test_cib_agree_tells_versions_from_contents(self) -> None:
        def cib(version: tuple[int, int, int], inner: str = "") -> dict[str, str]:
            a, e, u = version
            return {"cib": f'<cib admin_epoch="{a}" epoch="{e}" num_updates="{u}"><c>{inner}</c></cib>'}
        same = '<x id="1"/><x id="2"/>'
        base = cib((0, 5, 3), same)
        for other in ((1, 5, 3), (0, 6, 3), (0, 5, 4)):
            with self.subTest(version=other):
                ok, d = checks.cib_agree(["n1", "n2"], {"n1": base, "n2": cib(other, same)})
                versions = {"n1": ("0", "5", "3"), "n2": tuple(map(str, other))}
                self.assertEqual((ok, d), (False, [f"versions differ: {versions}"]))
        # the order of elements with ids does not matter, their content does
        self.assertEqual(checks.cib_agree(["n1", "n2"], {"n1": base, "n2": cib((0, 5, 3), '<x id="2"/><x id="1"/>')}),
                         (True, []))
        snap = {"n2": base, "n3": cib((0, 5, 3), '<x id="1"/>')}
        self.assertEqual(checks.cib_agree(["n1", "n2", "n3"], snap),
                         (False, ["n1: no CIB", "contents differ between n2, n3"]))

    @staticmethod
    def cib_line(node: str, msg: str, seq: int, daemon: str = "pacemaker-based") -> dict[str, Any]:
        return {"src": f"{node}/{daemon}", "type": "log", "seq": seq, "msg": msg,
                **logsite.stamp(msg)}

    REPLACED = "Replaced 0.12.{old} with 0.12.{new} from {peer}"
    REJECTED = ("Replacement 0.12.{new} from {peer} not applied to 0.12.{cur}: current {why} is "
                "greater than the replacement")

    def test_cib_replace_split(self) -> None:
        line = self.cib_line
        applied = line("n1", self.REPLACED.format(old=68, new=75, peer="n2"), 2)
        rejected = line("n2", self.REJECTED.format(new=75, peer="n2", cur=77, why="num_updates"), 2)
        dc = line("n1", "Set DC to n1 (2.1.11)", 1, "pacemaker-controld")
        self.assertEqual(checks.cib_replace_split([dc, applied, rejected]), (False, [
            "replacement 0.12.75 from n2: applied by n1 (DC n1), rejected by n2 (num_updates greater)"]))
        # the DC each node's controller knew when its CIB manager replaced its CIB, in the
        # order of the node's file
        unset = line("n1", "Unset DC (was n1)", 3, "pacemaker-controld")
        ok, d = checks.cib_replace_split([applied, unset, dc, rejected])
        self.assertEqual(d, ["replacement 0.12.75 from n2: applied by n1 (DC n1), rejected by n2 "
                             "(num_updates greater)"])
        self.assertEqual(checks.cib_replace_split([unset, applied, rejected])[1][0].split(":")[1],
                         " applied by n1 (DC none), rejected by n2 (num_updates greater)")
        # applied by every node, or rejected by every node: not judged
        self.assertEqual(checks.cib_replace_split([applied, line("n2", self.REPLACED.format(
            old=75, new=75, peer="n2"), 2)]), (True, []))
        self.assertEqual(checks.cib_replace_split([rejected, line("n1", self.REJECTED.format(
            new=75, peer="n2", cur=76, why="epoch"), 2)]), (True, []))
        # another sender or version is another replacement
        for other in (self.REJECTED.format(new=75, peer="n3", cur=77, why="num_updates"),
                      self.REJECTED.format(new=74, peer="n2", cur=77, why="num_updates")):
            with self.subTest(other=other):
                self.assertEqual(checks.cib_replace_split([applied, line("n2", other, 2)]), (True, []))
        # the k-th replacement of a sender and version on a node is the k-th on another
        # (n1 and n2 each apply the first and reject the second)
        later = self.REJECTED.format(new=75, peer="n2", cur=80, why="num_updates")
        early = line("n2", self.REPLACED.format(old=75, new=75, peer="n2"), 1)
        self.assertEqual(checks.cib_replace_split(
            [applied, line("n1", later, 5), early, line("n2", later, 5)]), (True, []))
        self.assertFalse(checks.cib_replace_split(
            [applied, line("n1", later, 5), line("n2", later, 0), early])[0])
        # the counting decides: n1 applies the first and rejects the second, n2 rejects the first
        self.assertFalse(checks.cib_replace_split([applied, line("n1", later, 5), rejected])[0])
        # judged only when the sender logged it too: the DC's ping sends to one peer at a time
        to_n1 = line("n1", self.REPLACED.format(old=70, new=75, peer="n3"), 2)
        to_n2 = line("n2", self.REJECTED.format(new=75, peer="n3", cur=80, why="num_updates"), 2)
        self.assertEqual(checks.cib_replace_split([to_n1, to_n2]), (True, []))
        # a rejection for a digest that does not match is not one for a newer CIB
        digest = line("n3", self.REJECTED.format(new=75, peer="n2", cur=75, why="digest mismatch"), 2)
        self.assertEqual(checks.cib_replace_split([applied, digest, line("n2", self.REPLACED.format(
            old=75, new=75, peer="n2"), 2)]), (True, []))
        # a new process of the controller knows no DC until it logs one
        restarted = {"src": "n1/pacemaker-controld", "type": "log", "seq": 1, "pid": 7,
                     "msg": "Starting", "func": "f", "loc": "f.c:1"}
        self.assertIn("applied by n1 (DC none)", checks.cib_replace_split(
            [{**dc, "pid": 6, "seq": 0}, restarted, applied, rejected])[1][0])
        self.assertIn("applied by n1 (DC n1)", checks.cib_replace_split(
            [{**dc, "pid": 7, "seq": 0}, restarted, applied, rejected])[1][0])
        # the DC unset before the replacement
        set_then_unset = [dc, {**unset, "seq": 2}, {**applied, "seq": 3}, rejected]
        self.assertIn("applied by n1 (DC none)", checks.cib_replace_split(set_then_unset)[1][0])
        # a third replacement is counted as the third, not the second: n1 applies the first two,
        # n2 rejects the second
        third = [applied, {**applied, "seq": 3}, line("n1", later, 4),
                 {**applied, "src": "n2/pacemaker-based"}, line("n2", later, 3), line("n2", later, 4)]
        self.assertFalse(checks.cib_replace_split(third)[0])
        # a replacement its sender did not log does not stop the judging of the others
        self.assertFalse(checks.cib_replace_split([to_n1, to_n2, applied, rejected])[0])
        # every node that applied it and every node that rejected it
        many = [applied, rejected, {**applied, "src": "n3/pacemaker-based"},
                {**rejected, "src": "n4/pacemaker-based"}]
        self.assertEqual(checks.cib_replace_split(many)[1], [
            "replacement 0.12.75 from n2: applied by n1 (DC none), n3 (DC none), rejected by n2 "
            "(num_updates greater), n4 (num_updates greater)"])
        # at most 50 problems
        splits = [ev for v in range(60) for ev in (
            line("n1", self.REPLACED.format(old=v, new=100 + v, peer="n2"), v),
            line("n2", self.REJECTED.format(new=100 + v, peer="n2", cur=200, why="num_updates"), v))]
        ok, d = checks.cib_replace_split(splits)
        self.assertEqual((ok, len(d)), (False, 50))
        # lines of other daemons are not read; lines of these that name no call are a problem
        attrd = {**applied, "src": "n3/pacemaker-attrd"}
        self.assertEqual(checks.cib_replace_split([attrd, rejected]), (True, []))
        unnamed = {"src": "n3/pacemaker-based", "type": "log", "msg": "x"}
        self.assertEqual(checks.cib_replace_split([unnamed]),
                         (False, ["n3: 1 lines of pacemaker-based name no call, the first: 'x'"]))
        raw = {"src": "n3/pacemaker-controld", "type": "log", "raw": "y" * 300}
        self.assertEqual(checks.cib_replace_split([raw, {**raw, "raw": "z"}]), (False, [
            f"n3: 2 lines of pacemaker-controld name no call, the first: {'y' * 200!r}"]))
        self.assertEqual(checks.cib_replace_split([{"src": "n3/pacemaker-based", "type": "log"}]),
                         (False, ["n3: 1 lines of pacemaker-based name no call, the first: ''"]))

    QUERY = ("cibadmin", "-Q", "-l", "-A", "//x")
    CREATE = ("cibadmin", "--create", "--scope", "status", "--xml-text", "<x/>")

    @staticmethod
    def commands(*cmds: tuple[Any, ...]) -> list[dict[str, Any]]:
        """The driver's events of commands (node, argv, rc, stdout[, start, end]); by default the
        k-th runs from 10k to 10k + 5."""
        evs: list[dict[str, Any]] = []
        for k, (node, argv, rc, out, *when) in enumerate(cmds):
            start, end = when or (10 * k, 10 * k + 5)
            common = {"src": "driver", "op_id": k, "node": node}
            evs.append({**common, "type": "op-start", "t": start, "argv": list(argv)})
            evs.append({**common, "type": "op-end", "t": end, "rc": rc, "stdout": out})
        return evs

    def failed_create(self, *cmds: tuple[Any, ...]) -> tuple[bool, list[str]]:
        return checks.cib_failed_create(self.commands(*cmds))

    def test_cib_failed_create(self) -> None:
        q, c = self.QUERY, self.CREATE
        none, found = ("n2", q, 105, ""), ("n2", q, 0, "<x/>\n")
        create = ("n1", c, 108, "")
        problem = ("n2: cibadmin --create --scope status --xml-text <x/> on n1 failed with 108, but "
                   "cibadmin -Q -l -A //x changed: exit 105 '' before, exit 0 '<x/>' after")
        self.assertEqual(self.failed_create(none, create, found), (False, [problem]))
        self.assertEqual(self.failed_create(none, create, none), (True, []))
        self.assertEqual(self.failed_create(found, create, found), (True, []))
        # what was there may also go or change; long outputs are cut
        self.assertFalse(self.failed_create(found, create, none)[0])
        long = self.failed_create(("n2", q, 0, "a" * 300), create, ("n2", q, 0, "b" * 300))[1]
        self.assertEqual(long, [problem.split("exit 105")[0]
                                + f"exit 0 '{'a' * 200}' before, exit 0 '{'b' * 200}' after"])
        # the long and the short spelling
        self.assertFalse(self.failed_create(
            ("n2", ("cibadmin", "--query", "--xpath", "//x"), 105, ""), ("n1", ("cibadmin", "-C"), 108, ""),
            ("n2", ("cibadmin", "--query", "--xpath", "//x"), 0, "<x/>"))[0])
        # other events do not count, nor does the order of the list
        evs = self.commands(none, create, found)
        noise: list[dict[str, Any]] = [{"src": "n1/pacemaker-based", "type": "op-start"},
                                       {"src": "driver", "type": "power", "t": 1}]
        self.assertFalse(checks.cib_failed_create([*noise, *reversed(evs)])[0])

    def test_cib_failed_create_judges_only_what_it_can(self) -> None:
        q, c = self.QUERY, self.CREATE
        none, found = ("n2", q, 105, ""), ("n2", q, 0, "<x/>")
        create, other = ("n1", c, 108, ""), ("n1", ("crm_attribute", "-n", "a"), 0, "")
        shallow = ("n1", ("cibadmin", "-Q", "-l", "-n"), 0, "<cib/>")
        not_judged: dict[str, list[tuple[Any, ...]]] = {
            "a create that succeeded": [none, ("n1", c, 0, ""), found],
            "a create without an end": [none, ("n1", c, None, ""), found],
            "a create whose daemon went": [none, ("n1", c, 71, ""), found],
            "a create that lost its connection": [none, ("n1", c, 102, ""), found],
            "a create that gave up waiting": [none, ("n1", c, 124, ""), found],
            "a command that gave up waiting before": [("n1", other[1], 124, ""), none, create, found],
            "another failed change": [none, ("n1", ("cibadmin", "--modify"), 108, ""), found],
            "another program": [none, ("n1", ("x", "--create"), 108, ""), found],
            "no query before": [create, found],
            "no query after": [none, create],
            "a query on another node": [none, create, ("n3", q, 0, "<x/>")],
            "another query": [none, create, ("n2", (*q[:-1], "//y"), 0, "<x/>")],
            "a query not by XPath": [("n1", shallow[1], 0, "<cib a='1'/>"), create, shallow],
            "a query that failed before": [("n2", q, 1, ""), create, found],
            "a query that failed after": [none, create, ("n2", q, 1, "")],
            "a query without an end": [none, create, ("n2", q, None, "")],
            "a command after the query before": [none, other, create, found],
            "a command before the query after": [none, create, other, found],
            "a command that ran during the query before":
                [("n1", other[1], 0, "", 0, 12), ("n2", q, 105, "", 11, 13),
                 (*create, 20, 25), (*found, 30, 35)],
            "a command without an end before": [("n1", other[1], None, ""), none, create, found],
            "a command that began during the query after":
                [(*none, 0, 5), (*create, 10, 15), (*found, 20, 30), (*other, 25, 35)],
            "a query that ran into the create": [(*none, 0, 11), (*create, 10, 15), (*found, 20, 25)],
            "a query that began during the create": [(*none, 0, 5), (*create, 10, 15), (*found, 12, 20)],
            "an earlier command that outlasts the create":
                [("n1", other[1], 0, "", 0, 40), (*none, 5, 8), (*create, 10, 15), (*found, 20, 25)],
        }
        for why, cmds in not_judged.items():
            with self.subTest(why):
                self.assertEqual(self.failed_create(*cmds), (True, []))
        # the commands around do not stop the judging; other queries in between do not either
        self.assertFalse(self.failed_create(other, none, shallow, create, shallow, found, other)[0])
        # the last query before and the last one after are compared
        self.assertTrue(self.failed_create(none, found, create, found)[0])
        self.assertTrue(self.failed_create(none, create, found, none)[0])
        # every create is judged by the queries around it, and one query may serve two
        ok, d = self.failed_create(none, create, found, create, none, create, none)
        self.assertEqual((ok, len(d)), (False, 2))
        # an earlier command that ended is no obstacle, even if a shorter one came after it
        self.assertFalse(self.failed_create(
            ("n1", other[1], 0, "", 0, 9), ("n1", other[1], 0, "", 2, 4), (*none, 10, 12),
            (*create, 20, 25), (*found, 30, 35))[0])
        self.assertTrue(self.failed_create(
            ("n1", other[1], 0, "", 0, 11), ("n1", other[1], 0, "", 2, 4), (*none, 10, 12),
            (*create, 20, 25), (*found, 30, 35))[0])
        # at most 50 problems
        ok, d = self.failed_create(none, *(create, found, create, none) * 30)
        self.assertEqual((ok, len(d)), (False, 50))

    def test_the_scenario_cib_failed_create_is_judged(self) -> None:
        """Every create of the scenario is judged on every node: what it could leave behind is
        found by the queries the steps make."""
        steps = [s for s in workload.load("cib-failed-create")["steps"] if "command" in s]
        creates = [i for i, s in enumerate(steps) if "--create" in s["command"]]
        self.assertEqual(len(creates), 3)
        first = ("tb-twice", "tb-first", "tb-location")  # the first object of each create
        for left in ((), first[:2], first):
            cmds: list[tuple[Any, ...]] = []
            for i, s in enumerate(steps):
                xpath = s["command"][-1] if "-A" in s["command"] else ""
                there = any(f"'{o}'" in xpath and i > at for o, at in zip(first, creates, strict=True)
                            if o in left)
                allowed = workload.allowed_statuses(s)
                rc = 0 if there else allowed[-1]
                self.assertIn(rc, allowed)
                cmds.append((s["node"], s["command"], rc, "<x/>" if there else ""))
            ok, d = self.failed_create(*cmds)
            self.assertEqual((ok, len(d)), (not left, 3 * len(left)))

    def test_dc_missing(self) -> None:
        """Two answers without a DC, 150 s apart, with nothing between them that says or does otherwise."""
        ask = ("crmadmin", "-D")
        none, one = "Designated Controller is: not yet elected\n", "Designated Controller is: n1\n"
        s = 10**9

        def at(t: int, out: str = none, node: str = "n1", rc: int = 0) -> tuple[Any, ...]:
            return node, ask, rc, out, t * s, t * s + 1

        def judge(*cmds: tuple[Any, ...], more: tuple[dict[str, Any], ...] = ()) -> tuple[bool, list[str]]:
            return checks.dc_missing([*more, *self.commands(*cmds)])

        problem = (False, ["n1 named no DC in its answers over 150 s"])
        self.assertEqual(judge(at(0), at(151)), problem)
        self.assertEqual(judge(at(0), at(60), at(151)), problem)
        self.assertEqual(judge(at(0), at(60, one, "n2"), at(151)), problem)
        self.assertEqual(judge(at(0), at(60, "", rc=1), at(151)), problem)
        self.assertEqual(judge(at(0), at(60, ""), at(151)), problem)
        self.assertEqual(judge(at(0), at(150)), (True, []))  # the first ended a moment after 0
        self.assertEqual(judge(at(0), at(60, one), at(151)), (True, []))
        self.assertEqual(judge(at(0), at(151, node="n2")), (True, []))
        self.assertEqual(judge(at(0), at(151, one)), (True, []))
        for typ in ("fault", "heal", "heal-all", "power"):
            ev = {"src": "driver", "type": typ, "t": 60 * s}
            self.assertEqual(judge(at(0), at(151), more=(ev,)), (True, []))
            self.assertEqual(judge(at(0), at(151), at(302), more=(ev,)), problem)
            # a fault counts from when it began until it was recorded
            for begun, t, ok in ((5, 9, False), (5, 12, True), (100, 101, True), (161, 170, True), (162, 170, False)):
                got = judge(at(10), at(161), more=({**ev, "begun": begun * s, "t": t * s},))
                self.assertEqual(got, (True, []) if ok else problem, (typ, begun, t))

    def test_lost_noticed(self) -> None:
        """A node that is off for 60 s is still a member in the CIB."""
        s = 10**9
        ask = ("cibadmin", "-Q", "-l", "-n", "-A", "//node_state[@uname='n2']")

        def at(t: int, member: str | None = "17", argv: tuple[str, ...] = ask, rc: int = 0) -> tuple[Any, ...]:
            out = f'<node_state uname="n2" in_ccm="{member}"/>' if member is not None else '<node_state uname="n2"/>'
            return "n1", argv, rc, out, t * s, t * s + 1

        def driver(typ: str, t: int, **rest: Any) -> dict[str, Any]:
            return {"src": "driver", "type": typ, "t": t * s, "node": "n2", **rest}

        def judge(*cmds: tuple[Any, ...], more: tuple[dict[str, Any], ...]) -> tuple[bool, list[str]]:
            return checks.lost_noticed([*more, *self.commands(*cmds)])

        problem = (False, ["n2 is a member in the CIB of n1 60 s after it went down"])
        for down, up in ((driver("power", 10, state="off"), driver("power", 90, state="on")),
                         (driver("fault", 10, id="crash-reboot"), driver("heal", 90, id="crash-reboot"))):
            self.assertEqual(judge(at(70), more=(down,)), problem)
            self.assertEqual(judge(at(70), at(80), more=(down, up)), problem)
            for cmd in (at(69), at(70, "0"), at(70, "false"), at(70, None), at(70, rc=105), at(91), at(5),
                        at(70, argv=(*ask[:-1], "//node_state[@uname='n3']")),
                        at(70, argv=("cibadmin", "-D", *ask[2:]))):
                self.assertEqual(judge(cmd, more=(down, up)), (True, []), cmd)
            # a boot counts from when it began; one before the node went down again is another
            self.assertEqual(judge(at(70), more=(down, {**up, "begun": 65 * s})), (True, []))
            self.assertEqual(judge(at(160), more=(down, up, {**down, "t": 100 * s}))[0], False)
            self.assertEqual(judge(at(159), more=(down, up, {**down, "t": 100 * s})), (True, []))
        cut = ("n1", ask, 0, 'in_ccm="17"/></node_state>', 70 * s, 70 * s + 1)
        self.assertEqual(judge(cut, more=(driver("power", 10, state="off"),)), (True, []))

    REMOVE = ("crm_node", "--remove", "x", "--force")
    ASK = ("cibadmin", "-Q", "-l", "-A", "//nodes/node[@uname='x']")
    LIST = ("crm_node", "-l")

    def removed(self, *cmds: tuple[Any, ...], more: tuple[dict[str, Any], ...] = ()) -> tuple[bool, list[str]]:
        return checks.removed_gone([*more, *self.commands(*cmds)])

    def test_removed_gone(self) -> None:
        r, there, gone = ("n1", self.REMOVE, 0, ""), ("n2", self.ASK, 0, "<node/>"), ("n2", self.ASK, 105, "")
        self.assertEqual(self.removed(there, r, gone, gone), (True, []))
        self.assertEqual(self.removed(r, there, there, gone),
                         (False, ["x, removed on n1, is still among the nodes of the CIB on n2"]))
        self.assertEqual(self.removed(r, gone, there, there),
                         (False, ["x, removed on n1, is again among the nodes of the CIB on n2"]))
        # a query that failed does not tell that the node was gone
        self.assertEqual(self.removed(r, ("n2", self.ASK, 1, ""), there)[1],
                         ["x, removed on n1, is still among the nodes of the CIB on n2"])
        # what one node answers says nothing of another
        self.assertEqual(self.removed(r, ("n3", *gone[1:]), there)[1],
                         ["x, removed on n1, is still among the nodes of the CIB on n2"])
        # the list of what the controller knows; a name is a whole word of it
        listed = self.removed(r, ("n2", self.LIST, 0, "1 n1 member\n3 x lost\n"))
        self.assertEqual(listed, (False, ["x, removed on n1, is still among the nodes that the controller knows "
                                          "on n2"]))
        self.assertTrue(self.removed(r, ("n2", self.LIST, 0, "1 xx member\n\n2 n2 x\n"))[0])
        # other spellings, and another program that runs the command
        for argv in (("crm_node", "-R", "x"), ("crm_node", "--force", "--remove=x"), ("sh", "as.sh", *self.REMOVE)):
            with self.subTest(argv=argv):
                self.assertFalse(self.removed(("n1", argv, 0, ""), there)[0])
        long = ("n2", ("cibadmin", "--query", "--xpath", self.ASK[-1]), 0, "")
        self.assertFalse(self.removed(r, long)[0])
        self.assertFalse(self.removed(r, ("n2", ("crm_node", "--list"), 0, "3 x lost"))[0])
        # at most 50 problems
        ok, d = self.removed(r, *((f"m{i}", self.ASK, 0, "") for i in range(60)))
        self.assertEqual((ok, len(d)), (False, 50))

    def test_removed_gone_judges_only_what_it_can(self) -> None:
        r, there = ("n1", self.REMOVE, 0, ""), ("n2", self.ASK, 0, "<node/>")
        not_judged: dict[str, list[tuple[Any, ...]]] = {
            "a removal that failed": [("n1", self.REMOVE, 1, ""), there],
            "a removal without an end": [("n1", self.REMOVE, None, ""), there],
            "a query before the removal": [there, r],
            "a query during the removal": [("n1", self.REMOVE, 0, "", 0, 20), ("n2", self.ASK, 0, "", 10, 15)],
            "a query as another removal runs": [r, ("n1", self.REMOVE, 1, "", 10, 30), ("n2", self.ASK, 0, "", 20, 25)],
            "a query without an end": [r, ("n2", self.ASK, None, "")],
            "a query for another node": [r, ("n2", (*self.ASK[:-1], "//nodes/node[@uname='y']"), 0, "")],
            "a query that failed": [r, ("n2", self.ASK, 1, "")],
            "a list that failed": [r, ("n2", self.LIST, 1, "3 x lost")],
            "another question to the controller": [r, ("n2", ("crm_node", "-p"), 0, "3 x")],
            "a command that removes nothing": [("n1", ("crm_node", "-l"), 0, ""), there],
            "a removal without a node": [("n1", ("crm_node", "--remove"), 0, ""), there],
        }
        for what, cmds in not_judged.items():
            with self.subTest(what):
                self.assertEqual(self.removed(*cmds), (True, []))
        # the removal of another node ends nothing
        self.assertFalse(self.removed(r, ("n1", ("crm_node", "-R", "y"), 0, ""), there)[0])

    def test_removed_gone_until_the_node_boots(self) -> None:
        r, there = ("n1", self.REMOVE, 0, ""), ("n2", self.ASK, 0, "<node/>")  # 0 to 5, 10 to 15
        on = {"src": "driver", "type": "power", "state": "on", "node": "x", "t": 7}
        heal = {"src": "driver", "type": "heal", "id": "crash-reboot", "node": "x", "begun": 7, "t": 12}
        for ends in (on, heal, {**on, "t": 12}):  # the last as the query runs
            self.assertTrue(self.removed(r, there, more=(ends,))[0])
        for other in ({**on, "node": "n2"}, {**on, "state": "off"}, {**on, "t": 1}, {**on, "t": 16}, {**on, "src": "x"},
                      {**heal, "type": "fault"}, {**heal, "id": "partition"}, {**heal, "begun": 16}):
            with self.subTest(other=other):
                self.assertFalse(self.removed(r, there, more=(other,))[0])

    def test_the_scenarios_of_removals_are_judged(self) -> None:
        """The queries of controld-remove-* find the node wherever it could be left or come back."""
        for name, marks in (("controld-remove-refused", ("still",)), ("controld-remove-returns", ("again", "still"))):
            steps = [s for s in workload.load(name)["steps"] if "command" in s]
            at = next(i for i, s in enumerate(steps) if "--remove" in s["command"])
            xpath = "//nodes/node[@uname='node3']"
            asked = [i for i, s in enumerate(steps) if xpath in s["command"] and i > at]
            back = asked[-2:] if name.endswith("returns") else asked[:2]
            lists = [i for i, s in enumerate(steps) if s["command"] == ["crm_node", "-l"]]
            known = "1 node1 member\n2 node2 member\n"
            cmds = [(s["node"], s["command"], (0 if i in back else 105) if xpath in s["command"] else 0,
                     known if i in lists else "") for i, s in enumerate(steps)]
            ok, d = checks.removed_gone(self.commands(*cmds))
            self.assertEqual((ok, len(d)), (False, 2), name)
            for mark in marks:
                self.assertTrue(any(f"is {mark} among" in x for x in d), (name, d))
            clean = [(n, c, 105 if xpath in c else rc, o) for n, c, rc, o in cmds]
            self.assertEqual(checks.removed_gone(self.commands(*clean)), (True, []))
            for i in lists:  # each list is judged, too
                n, c, rc, _ = clean[i]
                one = [*clean[:i], (n, c, rc, known + "3 node3 lost\n"), *clean[i + 1:]]
                self.assertFalse(checks.removed_gone(self.commands(*one))[0])

    def test_the_nodelist_helper(self) -> None:
        """corosync-nodelist.sh takes a node out of the file that the test bed writes, and puts it back."""
        with tempfile.TemporaryDirectory() as d:
            conf = Path(d) / "corosync.conf"
            conf.write_text(lab.corosync_conf(3))

            def helper(*args: str) -> int:
                return subprocess.run(["sh", str(ROOT / "testbed" / "clients" / "corosync-nodelist.sh"), *args],
                                      env={**os.environ, "COROSYNC_CONF": str(conf)}, capture_output=True,
                                      check=False).returncode
            self.assertEqual(helper("remove", "node3"), 0)
            self.assertEqual(conf.read_text(), lab.corosync_conf(2))
            self.assertEqual(helper("restore"), 0)
            self.assertEqual(conf.read_text(), lab.corosync_conf(3))
            self.assertEqual(helper("remove", "node9"), 1)
            self.assertEqual([p.name for p in Path(d).iterdir()], ["corosync.conf"])
            self.assertEqual(conf.read_text(), lab.corosync_conf(3))
            self.assertEqual((helper("remove", "node3"), helper("remove", "node2")), (0, 1))
            self.assertEqual((helper("restore"), conf.read_text()), (0, lab.corosync_conf(3)))
            self.assertEqual((helper("restore"), conf.read_text()), (1, lab.corosync_conf(3)))
            self.assertEqual(helper("other"), 2)

    def test_attrd_converge(self) -> None:
        snap = {"n1": {"attrs": {"a1": [["n1", "v1"]]}}, "n2": {"attrs": {"a1": [["n1", "v1"]]}}}
        self.assertTrue(checks.attrd_converge(["n1", "n2"], snap)[0])
        snap["n2"]["attrs"]["a1"] = [["n1", "v2"]]
        self.assertFalse(checks.attrd_converge(["n1", "n2"], snap)[0])


class CheckDetailsTest(unittest.TestCase):
    """What the checks report, whole: the nodes, daemons and counts a failure names, and the
    edges of the rules (the fixtures of test_testbed_fixtures.py cover the verdicts)."""

    KILL: dict[str, Any] = {"t": 10 * 10**9, "src": "driver", "type": "fault", "id": "daemon-crash",
                            "node": "node1", "daemon": "pacemaker-based"}

    @staticmethod
    def respawn(t: int, daemon: str, node: str = "node1") -> dict[str, Any]:
        return {"t": t, "src": f"{node}/pacemakerd", "type": "log", "sev": "error",
                "msg": f"Respawning {daemon} subdaemon after unexpected exit"}

    def test_crash_names_every_daemon_and_counts_its_exits(self) -> None:
        snap = {"node1": {"daemons": [d for d in checks.DAEMONS
                                      if d not in ("pacemaker-execd", "pacemaker-fenced")]},
                "node2": {"daemons": list(checks.DAEMONS)}, "node4": {}}
        events = [self.respawn(1, "pacemaker-attrd", "node2"),
                  {"t": 2, "src": "node2/pacemakerd", "type": "log", "sev": "info", "msg": "other"},
                  {"t": 3, "src": "node2/pacemaker-attrd", "type": "log", "sev": "info",
                   "msg": "Respawning x subdaemon after unexpected exit"},  # not pacemakerd's
                  self.respawn(4, "pacemaker-attrd", "node2"), self.respawn(5, "pacemaker-execd", "node2")]
        everything = ", ".join(checks.DAEMONS)
        self.assertEqual(checks.crash(["node1", "node2", "node3", "node4"], events, snap), (False, [
            "node2: pacemaker-attrd exited unexpectedly 2 time(s) that no daemon kill explains",
            "node2: pacemaker-execd exited unexpectedly 1 time(s) that no daemon kill explains",
            "node1: not running at the end: pacemaker-execd, pacemaker-fenced",
            f"node3: not running at the end: {everything}",
            f"node4: not running at the end: {everything}"]))

    def test_a_dependent_of_the_killed_daemon_has_one_respawn(self) -> None:
        snap = {"node1": {"daemons": list(checks.DAEMONS)}}
        t = self.KILL["t"]
        once = self.respawn(t + 1, "pacemaker-attrd")
        self.assertEqual(checks.crash(["node1"], [self.KILL, once], snap), (True, []))
        self.assertEqual(checks.crash(["node1"], [self.KILL, once, self.respawn(t + 2, "pacemaker-attrd")], snap),
                         (False, ["node1: pacemaker-attrd exited unexpectedly 1 time(s) that no daemon kill explains"]))

    def test_both_ends_of_a_window_belong_to_it(self) -> None:
        snap = {"node1": {"daemons": list(checks.DAEMONS)}}
        lost = {"src": "node1/pacemaker-attrd", "type": "log", "sev": "crit",
                "msg": "Lost connection to the CIB manager"}
        t = self.KILL["t"]
        lo, hi = t - checks.CASCADE_EARLY_NS, t + checks.CASCADE_NS
        for at, inside in ((lo - 1, False), (lo, True), (hi, True), (hi + 1, False)):
            with self.subTest(at=at):
                self.assertEqual(checks.crash(["node1"], [self.KILL, self.respawn(at, "pacemaker-based")], snap)[0],
                                 inside)
                self.assertEqual(checks.bad_news([self.KILL, dict(lost, t=at)])[0], inside)

    def test_a_later_event_past_the_window_leaves_it_whole(self) -> None:
        heal = {"t": self.KILL["t"] + 2 * checks.CASCADE_NS, "src": "driver", "type": "heal-all"}
        whole = checks.cascades([self.KILL])
        self.assertEqual(checks.cascades([self.KILL, heal]), whole)
        self.assertEqual(whole[0].hi, self.KILL["t"] + checks.CASCADE_NS)

    def test_the_end_of_a_kill_on_the_node_leaves_its_window_open(self) -> None:
        heal = dict(self.KILL, t=self.KILL["t"] + 20 * 10**9, type="heal")
        self.assertEqual(checks.cascades([self.KILL, heal]), checks.cascades([self.KILL]))
        again = dict(heal, type="fault")
        self.assertEqual(checks.cascades([self.KILL, again])[0].hi, again["t"] - checks.CASCADE_EARLY_NS)

    def test_bad_news_of_every_kind(self) -> None:
        """Within a longer line, whatever its severity."""
        src = "node1/pacemaker-controld"
        for text in ("DC election storm detected: 5 wins", "We appear to be in an election loop with 2 nodes",
                     "Nodes 1 and 2 share the same cluster nodeid 1", "assert.c:1: Assertion `x' failed.",
                     "f: Triggered fatal assertion at f.c:1", "Input I_ERROR received in state S_IDLE"):
            with self.subTest(text=text):
                self.assertEqual(checks.bad_news([{"src": src, "type": "log", "sev": "info", "msg": text}]),
                                 (False, [f"{src}: info: {text}"], 0, 0))
        self.assertEqual(checks.bad_news([{"src": src, "type": "log", "sev": "info", "msg": "Assertion of x"}]),
                         (True, [], 0, 0))

    def test_bad_news_reports_the_line(self) -> None:
        src = "node1/pacemaker-controld"
        long = "I_ERROR " + "x" * 300
        for sev in ("crit", "alert", "emerg"):
            with self.subTest(sev=sev):
                self.assertEqual(checks.bad_news([{"src": src, "type": "log", "sev": sev, "msg": "y" * 300}]),
                                 (False, [f"{src}: {sev}: {'y' * 200}"], 0, 0))
        self.assertEqual(checks.bad_news([{"src": src, "type": "log", "sev": "warning", "msg": long}]),
                         (False, [f"{src}: warning: {long[:200]}"], 0, 0))
        # a line that could not be parsed has its text in `raw` and no severity
        self.assertEqual(checks.bad_news([{"src": src, "type": "log", "raw": "Assertion `x' failed"}]),
                         (False, [f"{src}: ?: Assertion `x' failed"], 0, 0))
        self.assertEqual(checks.bad_news([{"src": src, "type": "log"}]), (True, [], 0, 0))

    def test_bad_news_counts_every_line_and_shows_fifty(self) -> None:
        error = {"src": "node1/pacemaker-attrd", "type": "log", "sev": "error", "msg": "x"}
        resync = {"src": "node1/pacemaker-based", "type": "log", "sev": "notice",
                  "msg": "Local CIB 0.1.2 differs from node2: 0.1.1"}
        self.assertEqual(checks.bad_news([error, resync, error, resync, resync]), (True, [], 2, 3))
        ok, details, _, _ = checks.bad_news([dict(error, sev="crit")] * 60)
        self.assertEqual((ok, len(details)), (False, 50))

    def test_wait_local_names_every_sender(self) -> None:
        def log(seq: int, msg: str) -> dict[str, Any]:
            return {"seq": seq, "src": "node3/pacemaker-attrd", "type": "log", "msg": msg,
                    **logsite.stamp(msg)}
        events = [log(1, "Setting a1[node1] in x: v0 -> v1 | from node2 with no write delay and node XML ID 1"),
                  log(2, "a1[node1] from node1 is unchanged (v1)"),
                  log(3, "Alerting client c9 for reached local sync point")]
        self.assertEqual(checks.wait_local(events),
                         (False, ["node3: client c9 answered while applying an update from node1, node2"]))
        # read by the call that logged it: not a line of another call, nor one that does not fit
        for msg, lost, loc in (("Cluster node node1[1] is now lost (was member)", "node1", "attrd_corosync.c:190"),
                               ("Cluster node node1[1] is now member (was lost)", None, "attrd_corosync.c:190"),
                               ("Remote node r1[5] is now lost (was member)", None, "attrd_corosync.c:190"),
                               ("Cluster node node1[1] is now in unknown state", "node1", "attrd_corosync.c:174"),
                               ("Cluster node node1[1] is now member", None, "attrd_corosync.c:174")):
            with self.subTest(msg=msg):
                stamped = {"msg": msg, **logsite.stamp(msg)}
                self.assertEqual(stamped["loc"], loc)
                self.assertEqual(checks._node_lost(logcat.parse(stamped)), lost)
        other = dict(events[0], func="attrd_peer_update", loc="attrd_corosync.c:290")
        unfit = dict(events[0], msg="Setting a1[node1]")
        self.assertEqual(checks.wait_local([other, unfit, events[2]]), (True, []))

    def test_sanitizer_quotes_the_first_lines(self) -> None:
        with tempfile.TemporaryDirectory() as d:
            s = Path(d) / "node2" / "var-log" / "sanitizer"
            s.mkdir(parents=True)
            (s / "asan.1").write_bytes(b"one \xff\ntwo\nthree\nfour\n")
            self.assertEqual(checks.sanitizer(Path(d), ["node1", "node2"]),
                             (False, ["node2: asan.1: one \ufffd | two | three"]))

    def test_single_dc_names_the_nodes(self) -> None:
        def mon(dc: str, *online: str) -> dict[str, str]:
            nodes = "".join(f'<node name="{n}" online="{str(n in online).lower()}"/>' for n in ("n1", "n2", "n3"))
            # crm_mon also lists the nodes a resource runs on, without `online`
            return {"crm_mon": f'<r><summary><current_dc present="true" name="{dc}"/></summary><nodes>{nodes}'
                               f'</nodes><resource><node name="n1"/></resource></r>'}
        snap = {"n2": mon("n2", "n1"), "n3": mon("n3", "n1", "n2", "n3")}
        self.assertEqual(checks.single_dc(["n1", "n2", "n3"], snap), (False, [
            "n1: no crm_mon output", "n2: sees offline: n2, n3", "DCs seen: ['n2', 'n3']"]))

    def test_attrd_converge_shows_every_view(self) -> None:
        snap = {"n1": {"attrs": {"a1": [["n2", "v"], ["n1", "v"]], "a2": []}},
                "n2": {"attrs": {"a1": [["n1", "v"], ["n2", "v"]]}}, "n3": {}}
        self.assertEqual(checks.attrd_converge(["n1", "n2", "n3", "n4"], snap), (False, [
            "a1: n1=[('n1', 'v'), ('n2', 'v')]; n2=[('n1', 'v'), ('n2', 'v')]; n3=[]; n4=[]"]))

    def test_exclusive_names_every_other_node(self) -> None:
        ev = [ledger(1, "n1", "p1", "start", "begin"), ledger(2, "n2", "p1", "start", "begin"),
              ledger(3, "n2", "p1", "start", "end", 0), ledger(4, "n3", "p1", "start", "begin")]
        self.assertEqual(checks.exclusive(ev), (False, [
            "p1: start on n2 at 2 while active on n1", "p1: start on n3 at 4 while active on n1, n2"]))
        # the node that comes back on does not end what runs there; a stop that was not
        # preceded by a start, and a power-off of an idle node, are harmless
        on = {"t": 2, "src": "driver", "type": "power", "node": "n1", "state": "on"}
        self.assertFalse(checks.exclusive([ev[0], on, ledger(3, "n2", "p1", "start", "begin")])[0])
        off = {"t": 2, "src": "driver", "type": "power", "node": "n3", "state": "off"}
        self.assertEqual(checks.exclusive([ledger(0, "n2", "p1", "stop", "end", 0), ev[0], off]), (True, []))

    def test_cluster_update_keeps_an_equals_sign_in_the_value(self) -> None:
        self.assertEqual(checks.cluster_update(["attrd_updater", "--name=a1", "--update=x=y", "--wait=cluster"],
                                               "n"), ("a1", "n", "x=y"))

    def test_cluster_update_reads_the_options(self) -> None:
        cu = checks.cluster_update
        self.assertEqual(cu(["attrd_updater", "-n", "a1", "-U", "v", "-W", "cluster"], "node2"), ("a1", "node2", "v"))
        self.assertEqual(cu(["attrd_updater", "--name=a1", "--node=node3", "--update-both=v", "-d", "2s",
                             "--wait=cluster"], "node2"), ("a1", "node3", "v"))
        self.assertEqual(cu(["attrd_updater", "--name", "a1", "-B", "v", "--wait", "cluster"], "n"), ("a1", "n", "v"))
        for argv in (["attrd_updater", "-n", "a1", "-U", "v", "-W", "local"],
                     ["attrd_updater", "-n", "a1", "-U", "v"],
                     ["attrd_updater", "-n", "a1", "-D", "-W", "cluster"],
                     ["attrd_updater", "-U", "v", "-W", "cluster"],
                     ["attrd_updater", "-n", "a1", "-U", "v", "-W"],
                     ["crm_attribute", "-n", "a1", "-U", "v", "-W", "cluster"], []):
            with self.subTest(argv=argv):
                self.assertIsNone(cu(argv, "node1"))

    def test_run_all_says_when_it_did_not_settle(self) -> None:
        with tempfile.TemporaryDirectory() as d:
            self.assertEqual(checks.run_all(Path(d), [], [], {}, False)["quiesce"],
                             {"ok": False, "details": ["did not settle"]})


class WaitClusterTest(unittest.TestCase):
    """wait_cluster on small traces: node2 asks, node1 and node3 are its peers."""

    MS = 1_000_000

    def log(self, ms: float, node: str, msg: str, prog: str = "pacemaker-attrd", pid: int = 7) -> dict[str, Any]:
        return {"t": int(ms * self.MS), "src": f"{node}/{prog}", "type": "log", "pid": pid, "msg": msg,
                **logsite.stamp(msg)}

    def setting(self, ms: float, node: str, value: str = "v2", prog: str = "pacemaker-attrd") -> dict[str, Any]:
        return self.log(ms, node, f"Setting a1[node2] in instance_attributes: v1 -> {value} | from node2 with "
                        "no write delay and node XML ID 2", prog=prog)

    def op(self, i: int, lo_ns: int, hi_ns: int, node: str = "node2", value: str = "v2",
           **end: Any) -> list[dict[str, Any]]:
        return [{"t": lo_ns, "src": "driver", "type": "op-start", "op_id": i, "node": node,
                 "argv": ["attrd_updater", "-n", "a1", "-U", value, "-W", "cluster"]},
                {"t": hi_ns, "src": "driver", "type": "op-end", "op_id": i, "node": node, "rc": 0, **end}]

    def peers(self) -> list[dict[str, Any]]:
        return [self.log(1, "node2", f"Node {n}[{n[-1]}] is now a peer") for n in ("node1", "node3")]

    def judge(self, *evs: dict[str, Any]) -> tuple[bool, list[str]]:
        return checks.wait_cluster(sorted([*self.peers(), *evs], key=lambda e: e["t"]))

    def test_the_bounds_are_whole_milliseconds_and_included(self) -> None:
        lo, hi = 100 * self.MS + 999_999, 200 * self.MS + 999_999  # within milliseconds 100 and 200
        for ms in (100, 200, 100.5, 200.9):
            with self.subTest(at=ms):
                self.assertEqual(self.judge(*self.op(1, lo, hi), self.setting(ms, "node2"), self.setting(ms, "node1"),
                                            self.setting(ms, "node3")), (True, []))
        for ms in (99.9, 201):
            with self.subTest(at=ms):
                self.assertFalse(self.judge(*self.op(1, lo, hi), self.setting(150, "node2"),
                                            self.setting(150, "node1"), self.setting(ms, "node3"))[0])

    def test_the_details_name_the_request_and_the_late_peers(self) -> None:
        ok, details = self.judge(*self.op(4, 100 * self.MS, 200 * self.MS), self.setting(150, "node2"))
        self.assertFalse(ok)
        self.assertEqual(details, ["node2: attrd_updater -n a1 -U v2 -W cluster answered (op 4) before "
                                   "node1, node3 applied a1[node2]=v2"])

    def test_at_most_fifty_details(self) -> None:
        evs = [e for i in range(51) for e in self.op(i, (100 + i) * self.MS, (100 + i) * self.MS)]
        ok, details = self.judge(*evs)
        self.assertEqual((ok, len(details)), (False, 50))

    def test_requests_after_one_that_is_not_judged_are_judged(self) -> None:
        for skipped in ([self.log(150, "node2", "Node node3[3] is no longer a peer")],     # peers changed
                        [self.log(150, "node2", "Starting Pacemaker node attribute manager", pid=8)],  # restart
                        [self.log(150, "node2", "Timed out waiting for confirmations for client c")]):
            with self.subTest(skipped=skipped[0]["msg"]):
                ok, details = self.judge(*self.op(1, 100 * self.MS, 200 * self.MS), *skipped,
                                         *self.op(2, 300 * self.MS, 400 * self.MS, value="v3"))
                self.assertFalse(ok)
                self.assertEqual(len(details), 1)
                self.assertIn("(op 2)", details[0])
        start, end = self.op(1, 100 * self.MS, 200 * self.MS)
        local = {**start, "argv": ["attrd_updater", "-n", "a1", "-U", "v2", "-W", "local"]}
        ok, details = self.judge(local, end, *self.op(2, 300 * self.MS, 400 * self.MS, value="v3"))
        self.assertFalse(ok)
        self.assertEqual(len(details), 1)
        self.assertIn("(op 2)", details[0])

    def test_what_happens_in_the_first_or_last_millisecond_is_during_the_request(self) -> None:
        lo, hi = 100 * self.MS + 500_000, 200 * self.MS + 500_000
        for ms in (100, 200):
            for line in (self.log(ms, "node2", "Starting Pacemaker node attribute manager", pid=8),
                         self.log(ms, "node2", "Node node3[3] is no longer a peer"),
                         self.log(ms, "node2", "Cluster node node3[3] is now lost (was member)"),
                         self.log(ms, "node2", "Timed out waiting for confirmations for client c")):
                with self.subTest(at=ms, line=line["msg"]):  # nobody applies, but it is not judged
                    self.assertEqual(self.judge(*self.op(1, lo, hi), line), (True, []))

    def test_the_peers_are_those_of_the_current_process(self) -> None:
        restarted = [self.log(50, "node2", "Starting Pacemaker node attribute manager", pid=8),
                     self.log(60, "node2", "Node node1[1] is now a peer", pid=8)]
        apply = [self.setting(150, "node1"), {**self.setting(150, "node2"), "pid": 8}]
        self.assertEqual(self.judge(*restarted, *self.op(1, 100 * self.MS, 200 * self.MS), *apply), (True, []))

    def test_a_restart_after_the_request_leaves_it_judged(self) -> None:
        ok, details = self.judge(*self.op(1, 100 * self.MS, 200 * self.MS),
                                 self.log(250, "node2", "Starting Pacemaker node attribute manager", pid=8))
        self.assertEqual((ok, details), (False, ["node2: attrd_updater -n a1 -U v2 -W cluster answered (op 1) "
                                                 "before node1, node2, node3 applied a1[node2]=v2"]))

    def test_lines_that_name_no_call_fail_both_checks(self) -> None:
        """A line of an attribute manager without its call may be one the checks read: it fails
        wait-cluster and wait-local, with the count per node and the first such line."""
        good = [*self.op(1, 100 * self.MS, 200 * self.MS),
                *(self.setting(150, n) for n in ("node1", "node2", "node3"))]
        self.assertEqual(self.judge(*good), (True, []))
        bare = {"t": 150 * self.MS, "src": "node3/pacemaker-attrd", "type": "log", "pid": 7,
                "msg": "Setting a1[node2] in instance_attributes: v1 -> v2", "func": "update_attr_on_host",
                "loc": "attrd_corosync.c:282"}
        unnamed = [dict(bare, loc=""), {k: v for k, v in bare.items() if k != "func"},
                   {"t": 160 * self.MS, "src": "node3/pacemaker-attrd", "type": "log", "raw": "no msg"}]
        want = ["node3: 3 lines of pacemaker-attrd name no call, the first: "
                "'Setting a1[node2] in instance_attributes: v1 -> v2'"]
        self.assertEqual(self.judge(*good, *unnamed), (False, want))
        self.assertEqual(checks.wait_local(sorted([*self.peers(), *good, *unnamed], key=lambda e: e["t"])),
                         (False, want))
        # those of other programs are not the managers'
        other = [dict(e, src="node3/pacemaker-controld") for e in unnamed]
        self.assertEqual(self.judge(*good, *other), (True, []))
        self.assertEqual(checks.wait_local(other), (True, []))

    def test_a_node_without_a_manager_is_not_judged_and_others_are(self) -> None:
        evs = [*self.op(1, 100 * self.MS, 200 * self.MS, node="node4"),
               *self.op(2, 300 * self.MS, 400 * self.MS)]
        self.assertEqual([d[:7] for d in self.judge(*evs)[1]], ["node2: "])

    def test_a_peer_no_longer_a_peer_before_is_not_waited_for(self) -> None:
        self.assertEqual(self.judge(self.log(50, "node2", "Node node3[3] is no longer a peer"),
                                    *self.op(1, 100 * self.MS, 200 * self.MS), self.setting(150, "node2"),
                                    self.setting(150, "node1")), (True, []))

    def test_only_lines_of_the_attribute_manager_count(self) -> None:
        ok, details = self.judge(*self.op(1, 100 * self.MS, 200 * self.MS), self.setting(150, "node2"),
                                 self.setting(150, "node1"),
                                 self.setting(150, "node3", prog="pacemaker-controld"),  # not attrd's
                                 self.log(150, "node3", "Setting a1[node2] for all hosts to v2"),  # no match
                                 self.setting(150, "node3", value="v9"),  # another value
                                 {"t": 150 * self.MS, "type": "log", "raw": "a continuation without a program"})
        self.assertEqual(details, ["node2: attrd_updater -n a1 -U v2 -W cluster answered (op 1) before "
                                   "node3 applied a1[node2]=v2"])
        self.assertFalse(ok)

    def test_only_the_driver_s_successful_ends_are_answers(self) -> None:
        start, end = self.op(1, 100 * self.MS, 200 * self.MS)
        for other in ({**end, "src": "ledger"}, {**end, "type": "op-start"}, {**end, "rc": 1}):
            with self.subTest(other=other):
                self.assertEqual(self.judge(start, other), (True, []))


class ProbeAgentTest(unittest.TestCase):
    """The agent Probe, run with its directory of rules in a temporary place."""

    def setUp(self) -> None:
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.ctl = Path(tmp.name)
        text = (ROOT / "testbed" / "agents" / "ocf" / "Probe").read_text(encoding="utf-8")
        self.assertEqual(text.count("CTL=/testbed-ctl\n"), 1)
        self.assertEqual(text.count("node=$(hostname)\n"), 1)
        self.agent = self.ctl / "Probe"
        self.agent.write_text(text.replace("CTL=/testbed-ctl\n", f"CTL='{self.ctl}'\n")
                              .replace("node=$(hostname)\n", "node=node2\n"), encoding="utf-8")

    def meta_data(self, rsc: str) -> subprocess.CompletedProcess[str]:
        return subprocess.run(["sh", str(self.agent), "meta-data"], capture_output=True, text=True, check=False,
                              env={"PATH": "/usr/bin:/bin", "OCF_RESOURCE_INSTANCE": rsc}, timeout=30)

    def test_a_rule_of_meta_data_is_used_once(self) -> None:
        rule = self.ctl / "agent" / "node2" / "p1" / "meta-data"
        rule.parent.mkdir(parents=True)
        rule.write_text("fail 5\n", encoding="utf-8")
        other = self.meta_data("p2")
        self.assertEqual((other.returncode, rule.exists()), (0, True))
        ruled = self.meta_data("p1")
        self.assertEqual((ruled.returncode, ruled.stdout, rule.exists()), (5, "", False))
        after = self.meta_data("p1")
        self.assertEqual((after.returncode, after.stdout), (0, other.stdout))

    def test_a_delay_leaves_the_metadata_as_it_is(self) -> None:
        rule = self.ctl / "agent" / "node2" / "p1" / "meta-data"
        rule.parent.mkdir(parents=True)
        rule.write_text("delay 0\n", encoding="utf-8")
        p = self.meta_data("p1")
        self.assertEqual((p.returncode, rule.exists()), (0, False))
        self.assertEqual(ET.fromstring(p.stdout).get("name"), "Probe")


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


class SanitizerSelftestTest(unittest.TestCase):
    def test_both_reports_are_needed(self) -> None:
        """The self-test passes only when the check finds the report of each sanitizer, and it
        moves the reports out of the check's sight."""
        reports = {"asan.7": "==7==ERROR: AddressSanitizer: heap-buffer-overflow on\n",
                   "ubsan.7": "o.c:6:9: runtime error: signed integer overflow: 1\n"}
        for left in (("asan.7", "ubsan.7"), ("asan.7",), ("ubsan.7",), ()):
            with self.subTest(left), tempfile.TemporaryDirectory() as d:
                cluster = AnsweringLab(Path(d))
                logs = Path(d) / "node1" / "var-log"
                (logs / "sanitizer").mkdir(parents=True)
                node: Any = cluster.nodes[0]
                node.disk = Path(d) / "node1"
                fake: Any = cluster
                fake.dir = Path(d)
                for name in left:
                    (logs / "sanitizer" / name).write_text(reports[name])
                self.assertEqual(tbrun.selftest_sanitizer(fake), len(left) == 2)
                self.assertEqual(list((logs / "sanitizer").iterdir()), [])
                self.assertEqual({p.name for p in logs.glob("selftest-*")},
                                 {f"selftest-{name}" for name in left})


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

    def test_a_pause_stops_and_continues_the_daemon(self) -> None:
        fl = AnsweringLab(self.lab.ctl)
        inj = faults.Injector(cast(lab.Lab, fl), cast(trace.Recorder, self.rec), self.fence, netem=False)
        pause = {"id": "delay", "node": "node2", "daemon": "pacemaker-attrd"}
        inj.inject(pause)
        inj.heal(pause)
        pattern = "libexec/pacemaker/pacemaker-attrd( |$)"
        self.assertEqual(fl.argvs, [["pkill", "-STOP", "-f", pattern], ["pkill", "-CONT", "-f", pattern]])
        with self.assertRaisesRegex(lab.LabError, "unknown daemon"):
            inj.inject({**pause, "daemon": "sshd"})

    def test_heal_all_lets_every_daemon_go_on(self) -> None:
        fl = AnsweringLab(self.lab.ctl)
        fl.nodes[0].running = fl.nodes[1].running = True
        fl.down = {"node2"}
        fl.thaw = lambda _n: None  # type: ignore[attr-defined]
        for n in fl.nodes:
            n.netns = f"ns-{n.name}"  # type: ignore[attr-defined]
        inj = faults.Injector(cast(lab.Lab, fl), cast(trace.Recorder, self.rec), self.fence, netem=False)
        with mock.patch.object(faults, "in_net"):
            inj.heal_all()
        conts = [a for a in fl.argvs if a[:2] == ["pkill", "-CONT"]]
        self.assertEqual(conts, [["pkill", "-CONT", "-f", faults.daemon_pattern(d)] for d in faults.DAEMONS])
        errors = [e for e in self.rec.events if e["type"] == "fault-error"]
        self.assertEqual(len(errors), len(faults.DAEMONS))  # node2 did not answer; node3 is off
        self.assertEqual(self.rec.events[-1]["type"], "heal-all")

    def test_a_pause_of_a_daemon_that_does_not_run_fails(self) -> None:
        fl = AnsweringLab(self.lab.ctl)
        inj = faults.Injector(cast(lab.Lab, fl), cast(trace.Recorder, self.rec), self.fence, netem=False)
        with mock.patch.object(fl, "exec", return_value=SimpleNamespace(returncode=1, stdout="", stderr="")), \
                self.assertRaisesRegex(lab.LabError, "no pacemaker-attrd to stop on node2"):
            inj.inject({"id": "delay", "node": "node2", "daemon": "pacemaker-attrd"})

    def test_fence_failure_heal_restores_the_defaults(self) -> None:
        inj = faults.Injector(cast(lab.Lab, self.lab), cast(trace.Recorder, self.rec), self.fence, netem=False)
        fault = {"id": "fence-failure", "mode": "late", "late_by": 5}
        inj.inject(fault)
        self.assertEqual((self.fence.mode, self.fence.late_by), ("late", 5))
        inj.heal(fault)
        self.assertEqual((self.fence.mode, self.fence.late_by), ("pass", faults.FenceService.LATE_BY))


class StepNode(FakeNode):
    def __init__(self, name: str, disk: Path) -> None:
        super().__init__(name)
        self.running, self.is_frozen, self.disk = True, False, disk

    def frozen(self) -> bool:
        return self.is_frozen


class StepLab(FakeLab):
    """A lab whose cluster the steps change: what each node sees online, the attribute values
    of each node's attribute manager, and the exit status of the other commands."""

    def __init__(self, ctl: Path) -> None:
        super().__init__(ctl)
        self.nodes = [StepNode(f"node{i}", ctl / f"node{i}") for i in (1, 2, 3)]
        self.gate = threading.Event()  # what a command "block" waits for
        self.online = {n.name: {"node1", "node2", "node3"} for n in self.nodes}
        self.attrs: dict[str, dict[tuple[str, str], str]] = {n.name: {} for n in self.nodes}
        self.rc = 0
        self.argvs: list[tuple[str, list[str]]] = []

    def node(self, name: str) -> StepNode:
        return cast(StepNode, super().node(name))

    def exec(self, n: FakeNode, argv: list[str], timeout: float = 60) -> Any:  # noqa: ARG002
        self.argvs.append((n.name, argv))
        if argv[0] == "block":
            self.gate.wait(timeout=10)
        if argv[0] == "attrd_updater":
            name, host = argv[argv.index("-n") + 1], argv[argv.index("-N") + 1]
            value = self.attrs[n.name].get((name, host))
            xml = f'<pacemaker-result><attribute name="{name}" host="{host}" value="{value}"/></pacemaker-result>'
            return SimpleNamespace(returncode=0, stdout=xml if value is not None else "<x/>", stderr="")
        return SimpleNamespace(returncode=self.rc, stdout="out", stderr="")


class FakeInjector:
    def __init__(self, rec: FakeRecorder) -> None:
        self.rec = rec
        self.done: list[tuple[str, dict[str, Any]]] = []

    def inject(self, f: dict[str, Any]) -> None:
        if str(f.get("node", "")).startswith("@"):  # as Injector resolves "@<rsc>"
            f["node"] = "node3"
        self.done.append(("inject", f))
        self.rec.event("driver", "fault", **f)

    def heal(self, f: dict[str, Any]) -> None:
        self.done.append(("heal", f))
        self.rec.event("driver", "heal", **f)


class FakeProbes:
    """Probes that stop at once, on the first candidate node (or `node`)."""

    def __init__(self, node: str | None = None) -> None:
        self.node, self.ids = node, {"x": "y"}
        self.calls: list[tuple[str, str]] = []

    def arm(self, handle: str, f: dict[str, Any]) -> None:
        self.calls.append(("arm", handle))
        self.chosen = self.node or f["nodes"][0]

    def wait_stopped(self, handle: str, timeout: float) -> tuple[str, int]:  # noqa: ARG002
        self.calls.append(("wait", handle))
        return self.chosen, 1234

    def check_held(self, handle: str) -> None:
        self.calls.append(("held", handle))

    def cancel(self, handle: str) -> None:
        self.calls.append(("cancel", handle))


class StepsTest(unittest.TestCase):
    """run_steps with fakes of the lab and the injector."""

    def setUp(self) -> None:
        d = tempfile.TemporaryDirectory()
        self.addCleanup(d.cleanup)
        self.lab, self.rec = StepLab(Path(d.name)), FakeRecorder()
        self.inj = FakeInjector(self.rec)
        self.settled: list[float] = []
        for name, value in (("cluster_view", self.view), ("wait_settled", self.wait_settled),
                            ("STEP_POLL", 0.0)):
            patcher = mock.patch.object(tbrun, name, value)
            patcher.start()
            self.addCleanup(patcher.stop)

    def view(self, _lab: Any, n: StepNode) -> tuple[str, set[str]] | None:
        return ("node2", self.lab.online[n.name]) if not n.is_frozen else None

    def wait_settled(self, _lab: Any, timeout: float, rounds: int = 2) -> bool:  # noqa: ARG002
        self.settled.append(timeout)
        return True

    def run_steps(self, steps: list[dict[str, Any]], probes: FakeProbes | None = None) -> list[dict[str, Any]]:
        return tbrun.run_steps(cast(lab.Lab, self.lab), cast(trace.Recorder, self.rec),
                               cast(faults.Injector, self.inj), copy.deepcopy(steps),
                               cast(Any, probes))

    def test_a_stop_at_a_point_is_recorded_when_it_happens(self) -> None:
        probes = FakeProbes()
        point = ScenarioTest.POINT
        injected = self.run_steps([{"fault": point}, {"wait": "stopped", "stop": "sync", "timeout": 9},
                                   {"heal": "sync"}], probes)
        stopped = {**point, "node": "node2"}
        self.assertEqual(injected, [stopped])
        self.assertEqual(probes.calls, [("arm", "sync"), ("wait", "sync"), ("held", "sync")])
        self.assertEqual(self.inj.done, [("heal", stopped)])  # the test bed's own SIGCONT
        kinds = [(e["type"], e.get("begun")) for e in self.rec.events
                 if e["type"] in ("probe-armed", "fault", "heal")]
        self.assertEqual(kinds, [("probe-armed", None), ("fault", 1234), ("heal", None)])

    def test_a_stop_left_to_heal_all_is_checked_at_the_end(self) -> None:
        probes = FakeProbes()
        self.run_steps([{"fault": ScenarioTest.POINT},
                        {"wait": "stopped", "stop": "sync", "timeout": 9}], probes)
        self.assertEqual(probes.calls, [("arm", "sync"), ("wait", "sync"), ("held", "sync")])
        self.assertEqual(self.inj.done, [])

    def test_a_stop_on_another_node_is_an_error(self) -> None:
        with self.assertRaisesRegex(lab.LabError, "stopped on node1"):
            self.run_steps([{"fault": ScenarioTest.POINT},
                            {"wait": "stopped", "stop": "sync", "timeout": 9}], FakeProbes("node1"))

    def test_a_stop_not_reached_is_cancelled(self) -> None:
        probes = FakeProbes()
        with self.assertRaises(lab.LabError):
            self.run_steps([{"fault": ScenarioTest.POINT}, {**ScenarioTest.STEPS[2], "rc": 1}], probes)
        self.assertEqual(probes.calls, [("arm", "sync"), ("cancel", "sync")])

    def test_steps_run_in_order(self) -> None:
        for n in ("node2", "node3"):
            self.lab.online[n] = {"node2", "node3"}
            self.lab.attrs[n][("r-a1", "node1")] = "v1"
        injected = self.run_steps(ScenarioTest.STEPS)
        fault = ScenarioTest.STEPS[0]["fault"]
        self.assertEqual(injected, [fault])
        self.assertEqual(self.inj.done, [("inject", fault), ("heal", fault)])
        self.assertEqual(self.settled, [120])
        self.assertIn(("node2", ScenarioTest.STEPS[2]["command"]), self.lab.argvs)
        self.assertIn(("node3", ["attrd_updater", "-n", "r-a1", "-Q", "-N", "node1", "--output-as=xml"]),
                      self.lab.argvs)
        types = [(e["type"], e.get("step")) for e in self.rec.events]
        self.assertEqual(types[:3], [("step-start", 0), ("fault", None), ("step-end", 0)])
        ops = [e for e in self.rec.events if e["type"] in ("op-start", "op-end")]
        self.assertEqual([(e["type"], e["op_id"], e["node"]) for e in ops],
                         [("op-start", 2, "node2"), ("op-end", 2, "node2")])
        self.assertEqual(ops[0]["argv"], ScenarioTest.STEPS[2]["command"])
        self.assertEqual(types[-1], ("step-end", 5))

    def test_node_offline_waits_for_every_running_unfrozen_node(self) -> None:
        offline = {"wait": "node-offline", "node": "node1", "timeout": 0.05}
        self.lab.online["node2"] = {"node2", "node3"}
        with self.assertRaisesRegex(lab.LabError, "step 0: wait node-offline"):
            self.run_steps([offline])  # node3 still sees node1
        self.lab.node("node3").is_frozen = True
        self.run_steps([offline])  # a frozen node cannot tell
        self.lab.node("node2").running = False
        with self.assertRaises(lab.LabError):
            self.run_steps([offline])  # nobody left to tell

    def test_node_online_needs_every_node(self) -> None:
        online = {"wait": "node-online", "node": "node1", "timeout": 0.05}
        self.run_steps([online])
        self.lab.online["node1"] = {"node1"}
        self.run_steps([online])
        self.lab.online["node3"] = {"node2", "node3"}
        with self.assertRaisesRegex(lab.LabError, "wait node-online"):
            self.run_steps([online])

    def test_attribute_needs_the_value(self) -> None:
        wait = {**ScenarioTest.STEPS[3], "timeout": 0.05}
        with self.assertRaisesRegex(lab.LabError, "wait attribute"):
            self.run_steps([wait])
        self.lab.attrs["node3"][("r-a1", "node1")] = "v2"
        with self.assertRaises(lab.LabError):
            self.run_steps([wait])
        self.lab.attrs["node3"][("r-a1", "node1")] = "v1"
        self.run_steps([wait])

    def test_a_command_with_another_status_ends_the_run(self) -> None:
        self.lab.rc = 1
        with self.assertRaisesRegex(lab.LabError, "step 0: crm_attribute .* exited with 1, not 0"):
            self.run_steps([ScenarioTest.STEPS[2]])
        self.run_steps([{**ScenarioTest.STEPS[2], "rc": 1}])
        self.run_steps([{**ScenarioTest.STEPS[2], "rc": [0, 1]}])
        with self.assertRaisesRegex(lab.LabError, "exited with 1, not 0 or 2"):
            self.run_steps([{**ScenarioTest.STEPS[2], "rc": [0, 2]}])

    def test_settled_that_times_out_ends_the_run(self) -> None:
        with mock.patch.object(tbrun, "wait_settled", lambda *_: False), \
                self.assertRaisesRegex(lab.LabError, "did not settle within 9 s"):
            self.run_steps([{"wait": "settled", "timeout": 9}])

    def test_the_resolved_fault_is_healed_and_the_step_kept(self) -> None:
        steps: list[dict[str, Any]] = [{"fault": {"id": "fence-failure", "mode": "hang", "node": "@p1"}},
                                       {"heal": "fence-failure"}]
        tbrun.run_steps(cast(lab.Lab, self.lab), cast(trace.Recorder, self.rec),
                        cast(faults.Injector, self.inj), steps)
        self.assertEqual(steps[0]["fault"]["node"], "@p1")
        self.assertEqual(self.inj.done[1], ("heal", {"id": "fence-failure", "mode": "hang", "node": "node3"}))

    @staticmethod
    def line(daemon: str, msg: str) -> str:
        """A line as Pacemaker writes its log file (the program padded to 20 columns)."""
        return f"Dec 16 10:00:00.123 node1 {daemon:<20}[4711] (election_vote@election.c:325) \tdebug: {msg}"

    def log(self, node: str, text: str) -> None:
        path = tbrun.pacemaker_log(cast(lab.Node, self.lab.node(node)))
        path.parent.mkdir(parents=True, exist_ok=True)
        with open(path, "a") as f:
            f.write(text + "\n")

    def test_a_background_command_runs_while_the_steps_go_on(self) -> None:
        block = {"command": ["block"], "node": "node2", "background": True, "rc": 0}
        steps: list[dict[str, Any]] = [
            block,
            {"command": ["true"], "node": "node1"},
            {"wait": "command", "of": 0, "timeout": 5},
        ]
        self.lab.gate.set()
        self.run_steps(steps)
        self.assertEqual(sorted(a[1][0] for a in self.lab.argvs), ["block", "true"])
        ends = [e for e in self.rec.events if e["type"] == "op-end"]
        self.assertEqual(sorted(e["op_id"] for e in ends), [0, 1])
        self.lab.gate.clear()
        threading.Timer(0.2, self.lab.gate.set).start()
        with self.assertRaisesRegex(lab.LabError, "step 1: the command of step 0 did not end within 0.05 s"):
            self.run_steps([block, {"wait": "command", "of": 0, "timeout": 0.05}])
        self.lab.rc = 3
        with self.assertRaisesRegex(lab.LabError, "step 0: block on node2 exited with 3, not 0"):
            self.run_steps([block, {"wait": "command", "of": 0, "timeout": 5}])

    def test_a_timed_out_wait_still_lets_the_command_end_first(self) -> None:
        block = {"command": ["block"], "node": "node2", "background": True}
        threading.Timer(0.3, self.lab.gate.set).start()
        with self.assertRaisesRegex(lab.LabError, "did not end within 0.05 s"):
            self.run_steps([block, {"wait": "command", "of": 0, "timeout": 0.05}])
        self.assertIn("op-end", [e["type"] for e in self.rec.events])

    def test_a_command_whose_thread_fails_has_no_status(self) -> None:
        with mock.patch.object(tbrun, "issue", side_effect=OSError("no such file")), \
                self.assertRaisesRegex(lab.LabError, "exited with None, not 0"):
            self.run_steps([{"command": ["x"], "node": "node1", "background": True},
                            {"wait": "command", "of": 0, "timeout": 5}])

    def test_a_failed_run_lets_paused_daemons_go_on_before_it_waits(self) -> None:
        pause = {"id": "delay", "node": "node1", "daemon": "pacemaker-attrd"}
        block = {"command": ["block"], "node": "node2", "background": True}

        def heal(f: dict[str, Any]) -> None:
            self.inj.done.append(("heal", f))
            self.lab.gate.set()  # the command waited for the paused daemon
            raise lab.LabError("gone")

        with mock.patch.object(self.inj, "heal", side_effect=heal), \
                mock.patch.object(tbrun, "wait_settled", lambda *_: False), self.assertRaises(lab.LabError):
            self.run_steps([{"fault": {**pause, "name": "p"}}, {"fault": {"id": "hang", "node": "node3"}},
                            block, {"wait": "settled", "timeout": 1},
                            {"wait": "command", "of": 2, "timeout": 5}])
        self.assertEqual([what for what, _ in self.inj.done], ["inject", "inject", "heal"])
        types = [e["type"] for e in self.rec.events]
        self.assertIn("op-end", types)
        self.assertEqual(types.count("fault-error"), 1)  # the pause only, not the hang

    def test_a_failed_run_lets_its_background_commands_end(self) -> None:
        block = {"command": ["block"], "node": "node2", "background": True}
        threading.Timer(0.1, self.lab.gate.set).start()
        with mock.patch.object(tbrun, "wait_settled", lambda *_: False), self.assertRaises(lab.LabError):
            self.run_steps([block, {"wait": "settled", "timeout": 1},
                            {"wait": "command", "of": 0, "timeout": 5}])
        self.assertTrue(self.lab.gate.is_set())
        self.assertIn("op-end", [e["type"] for e in self.rec.events])

    def test_a_log_wait_sees_lines_since_the_step_before(self) -> None:
        wait = {"wait": "log", "node": "node1", "daemon": "pacemaker-attrd", "text": "round 2",
                "timeout": 0.3}
        self.log("node1", self.line("pacemaker-attrd", "Started election-attrd round 2"))
        with self.assertRaisesRegex(lab.LabError, "step 1: wait log"):  # written before the step before
            self.run_steps([{"command": ["true"], "node": "node1"}, wait])
        write = {"command": ["write"], "node": "node1"}
        def write_on_write(_n: Any, argv: list[str], **_k: Any) -> Any:
            if argv == ["write"]:
                self.log("node1", self.line("pacemaker-attrd", "Started election-attrd round 2"))
            return SimpleNamespace(returncode=0, stdout="", stderr="")

        with mock.patch.object(self.lab, "exec", side_effect=write_on_write), \
                self.assertRaisesRegex(lab.LabError, "step 2: wait log"):
            self.run_steps([write, {"command": ["true"], "node": "node1"}, wait])  # two steps before

        def later(text: str) -> None:
            threading.Timer(0.05, self.log, ("node1", text)).start()

        later(self.line("pacemaker-controld", "round 2"))  # another daemon
        with self.assertRaises(lab.LabError):
            self.run_steps([{"command": ["true"], "node": "node1"}, wait])
        def writes(*_: Any, **__: Any) -> Any:
            self.log("node1", self.line("pacemaker-attrd", "Started election-attrd round 2"))
            return SimpleNamespace(returncode=0, stdout="", stderr="")

        with mock.patch.object(self.lab, "exec", side_effect=writes):
            self.run_steps([{"command": ["true"], "node": "node1"}, wait])  # the step before wrote it

    def test_a_log_wait_reads_the_message_of_real_lines(self) -> None:
        self.log("node1", self.line("pacemaker-schedulerd", "round 2"))  # a name of 20 characters
        self.log("node1", "pacemaker-attrd round 2, not a line of Pacemaker's")
        self.log("node1", self.line("pacemaker-execd", "x"))
        self.assertTrue(tbrun.logged(cast(lab.Lab, self.lab), "node1", 0, "pacemaker-schedulerd", "round 2"))
        self.assertFalse(tbrun.logged(cast(lab.Lab, self.lab), "node1", 0, "pacemaker-attrd", "round 2"))
        self.assertTrue(tbrun.logged(cast(lab.Lab, self.lab), "node1", 0, "pacemaker-execd", "x"))
        self.assertFalse(tbrun.logged(cast(lab.Lab, self.lab), "node1", 0, "pacemaker-execd", "election_vote"))

    def test_a_log_wait_on_a_node_without_a_log(self) -> None:
        self.assertFalse(tbrun.logged(cast(lab.Lab, self.lab), "node3", 0, "pacemaker-attrd", "x"))

    def test_named_faults_are_healed_by_name(self) -> None:
        pause = {"id": "delay", "node": "node1", "daemon": "pacemaker-attrd"}
        self.run_steps([{"fault": {**pause, "name": "a"}}, {"fault": {**pause, "node": "node2", "name": "b"}},
                        {"heal": "a"}, {"heal": "b"}])
        self.assertEqual([(what, f.get("name")) for what, f in self.inj.done],
                         [("inject", "a"), ("inject", "b"), ("heal", "a"), ("heal", "b")])

    def test_execute_runs_the_steps_of_a_plan(self) -> None:
        injected = tbrun.execute(cast(lab.Lab, self.lab), cast(trace.Recorder, self.rec),
                                 cast(faults.Injector, self.inj),
                                 {"steps": [{"fault": {"id": "hang", "node": "node1"}}], "ops": [], "faults": []})
        self.assertEqual(injected, [{"id": "hang", "node": "node1"}])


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
        self.assertNotIn("bpftrace", rec["params"])

    def test_campaign_records_the_helpers_bpftrace(self) -> None:
        s = workload.load("attrd-basic")
        rec = tbrun.campaign(s, [{"seed": 0, "passed": True, "bpftrace": "bpftrace v0.26.0"},
                                 {"seed": 1, "passed": True}], "0" * 40, None)
        self.assertEqual(rec["params"]["bpftrace"], ["bpftrace v0.26.0"])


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
