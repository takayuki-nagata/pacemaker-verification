# SPDX-License-Identifier: GPL-2.0-or-later
"""Tests of the stops at a point of code: testbed/probe.py and testbed/host-probe.sh, with a
stand-in for bpftrace (no root, no probes).

Run with the other tests (see AGENTS.md, "Checks").
"""

from __future__ import annotations

import os
import shutil
import signal
import subprocess
import tempfile
import time
import unittest
from pathlib import Path
from typing import Any
from unittest import mock

from testbed import probe
from testbed.lab import LabError

ROOT = Path(__file__).resolve().parents[2]
HELPER = ROOT / "testbed" / "host-probe.sh"

# bpftrace's stand-in: FAKE_MODE says what it does; it keeps the program it got in FAKE_PROG.
FAKE = r"""#!/usr/bin/env bash
if [ "$1" = --version ]; then echo "bpftrace v0.26.0"; exit 0; fi
while [ $# -gt 0 ]; do [ "$1" = -e ] && printf '%s\n' "$2" >"$FAKE_PROG"; shift; done
stopped() { sleep 600 & kill -STOP $!; echo "STOP $1 $!"; echo $! >>"$tmp/pids"; }
tmp=${FAKE_PROG%/*}
# after the helper's first look for a stop (see LATE_GREP); a later request gets no stop
late() { [ -e "$tmp/pids" ] && exec sleep 600; until [ -e "$tmp/looked" ]; do sleep 0.05; done; stopped node2; }
case $FAKE_MODE in
  stop) echo ARMED; sleep 0.2; stopped node2 ;;
  late-ends) echo ARMED; late ;;
  late-stays) echo ARMED; late; exec sleep 600 ;;
  two) echo ARMED; sleep 0.2; stopped node2; stopped node3 ;;
  never) echo ARMED; exec sleep 600 ;;
  quiet) echo ARMED; sleep 0.2 ;;
  fail) echo "ERROR: no BTF" ; exit 1 ;;
esac
"""

# A grep whose first look for a stop returns what it saw only when a process was stopped meanwhile and
# the stand-in has ended (0.3 s are taken to be enough for that) or the request (in the working
# directory) is cancelled; it waits about 20 s at most.
LATE_GREP = r"""#!/usr/bin/env bash
@GREP@ "$@"; r=$?
tmp=${FAKE_PROG%/*}
if [[ $* == *STOP* ]] && [ ! -e "$tmp/looked" ]; then
  touch "$tmp/looked"
  for _ in {1..400}; do
    if [ -s "$tmp/pids" ]; then
      [ "$FAKE_MODE" = late-ends ] && { sleep 0.3; break; }
      compgen -G "*.cancel" >/dev/null && break
    fi
    sleep 0.05
  done
fi
exit $r
"""

REQUEST = {"id": "delay", "daemon": "pacemaker-based", "point": {"function": "cib_process_sync"},
           "nodes": ["node2", "node3"]}


def state(pid: int) -> str:
    return subprocess.run(["ps", "-o", "stat=", "-p", str(pid)], capture_output=True, text=True,
                          check=False).stdout.strip()[:1]


class Base(unittest.TestCase):
    def setUp(self) -> None:
        d = tempfile.TemporaryDirectory()
        self.addCleanup(d.cleanup)
        self.tmp = Path(d.name)
        self.prefix = self.tmp / "pfx"
        (self.prefix / "libexec" / "pacemaker").mkdir(parents=True)
        (self.prefix / "lib").mkdir()
        for daemon in ("pacemaker-based", "pacemaker-controld"):
            (self.prefix / "libexec" / "pacemaker" / daemon).touch()
        (self.prefix / "lib" / "libcib.so.27.0.0").touch()
        (self.prefix / "lib" / "libcib.so.27").symlink_to("libcib.so.27.0.0")
        self.fake = self.tmp / "bpftrace"
        self.fake.write_text(FAKE, encoding="utf-8")
        self.fake.chmod(0o755)

    def env(self, mode: str = "stop") -> dict[str, str]:
        return {**os.environ, "BPFTRACE": str(self.fake), "PROBE_PREFIX": str(self.prefix),
                "FAKE_MODE": mode, "FAKE_PROG": str(self.tmp / "prog")}


class CheckTest(Base):
    """host-probe.sh --check: the rules and the program."""

    def check(self, text: str) -> subprocess.CompletedProcess[str]:
        req = self.tmp / "req"
        req.write_text(text, encoding="utf-8")
        return subprocess.run([str(HELPER), "--check", str(req)], capture_output=True, text=True,
                              env=self.env(), check=False, timeout=30)

    def test_the_test_beds_requests_pass(self) -> None:
        p = self.check(probe.request_text(REQUEST))
        self.assertEqual(p.returncode, 0, p.stderr)
        binary = self.prefix / "libexec" / "pacemaker" / "pacemaker-based"
        self.assertIn(f"uprobe:{binary}:cib_process_sync /comm == \"pacemaker-based\" && @done == 0/",
                      p.stdout)
        self.assertIn('if ($n == "node2" || $n == "node3") { @done = 1; signal("SIGSTOP");', p.stdout)
        self.assertNotIn("system", p.stdout)
        lib = {**REQUEST, "daemon": "pacemaker-controld", "nodes": ["node1"],
               "point": {"function": "cib_process_replace", "return": True, "object": "libcib"}}
        p = self.check(probe.request_text(lib))
        self.assertEqual(p.returncode, 0, p.stderr)
        self.assertIn(f"uretprobe:{self.prefix / 'lib' / 'libcib.so.27.0.0'}:cib_process_replace "
                      '/comm == "pacemaker-contr"', p.stdout)  # comm: 15 characters
        self.assertIn('if ($n == "node1")', p.stdout)

    def test_the_longest_stop_the_test_bed_may_ask_for_passes(self) -> None:
        longest = {**REQUEST, "point": {"function": "f", "max_stop": probe.MAX_STOP_LIMIT}}
        self.assertIsNone(probe.point_problem(longest))
        p = self.check(probe.request_text(longest))
        self.assertEqual(p.returncode, 0, p.stderr)

    def test_anything_else_is_refused(self) -> None:
        good = probe.request_text(REQUEST)
        bad = {
            "unknown key": good + "extra=1\n",
            "not key=value": good + "oops\n",
            "a daemon not in the list": good.replace("pacemaker-based", "sshd"),
            "two daemons": good.replace("daemon=pacemaker-based", "daemon=pacemaker-based pacemaker-attrd"),
            "an object not in the list": good.replace("object=pacemaker-based", "object=libc"),
            "a function with a space": good.replace("cib_process_sync", "cib process"),
            "a function with code": good.replace("cib_process_sync", 'f/ { system("x") } //'),
            "a function starting with a digit": good.replace("cib_process_sync", "9f"),
            "where": good.replace("where=entry", "where=exit"),
            "a node that is not nodeN": good.replace("node2,node3", "node2,host"),
            "a trailing comma": good.replace("node2,node3", "node2,"),
            "no nodes": good.replace("nodes=node2,node3", "nodes="),
            "max_stop 0": good.replace("max_stop=10", "max_stop=0"),
            "max_stop 61": good.replace("max_stop=10", "max_stop=61"),
            "max_stop not a number": good.replace("max_stop=10", "max_stop=1e1"),
            "nothing": "",
            "an object with no file": good.replace("object=pacemaker-based", "object=libcrmcluster"),
        }
        for why, text in bad.items():
            with self.subTest(why):
                p = self.check(text)
                self.assertEqual(p.returncode, 1, p.stdout)
                self.assertIn("refused", p.stderr)
                self.assertEqual(p.stdout, "")

    def test_files_the_container_could_name_are_refused(self) -> None:
        lib = probe.request_text({**REQUEST, "point": {"function": "f", "object": "libcib"}})
        odd = self.prefix / "lib" / 'libcib.so.0:f {}\nBEGIN { system("x"); }\nuprobe:x'
        odd.touch()
        p = self.check(lib)  # the odd name is passed over for the plain one
        self.assertEqual(p.returncode, 0, p.stderr)
        self.assertNotIn("system", p.stdout)
        (self.prefix / "lib" / "libcib.so.27.0.0").unlink()
        self.assertIn("no plain file for libcib", self.check(lib).stderr)
        (self.prefix / "lib" / "real").write_text("", encoding="utf-8")
        (self.prefix / "lib" / "libcib.so.27.0.0").symlink_to("real")
        self.assertIn("no plain file for libcib", self.check(lib).stderr)
        binary = self.prefix / "libexec" / "pacemaker"
        binary.rename(self.prefix / "elsewhere")
        binary.symlink_to(self.prefix / "elsewhere")  # a link above the file
        self.assertIn("no plain file for pacemaker-based", self.check(probe.request_text(REQUEST)).stderr)

    def test_a_path_with_other_characters_is_refused(self) -> None:
        spaced = self.tmp / "p f"
        self.prefix.rename(spaced)
        req = self.tmp / "req"
        req.write_text(probe.request_text(REQUEST), encoding="utf-8")
        p = subprocess.run([str(HELPER), "--check", str(req)], capture_output=True, text=True,
                           env={**self.env(), "PROBE_PREFIX": str(spaced)}, check=False, timeout=30)
        self.assertEqual(p.returncode, 1)
        self.assertIn("other characters", p.stderr)

    def test_a_link_is_refused(self) -> None:
        target = self.tmp / "target"
        target.write_text(probe.request_text(REQUEST), encoding="utf-8")
        (self.tmp / "link").symlink_to(target)
        p = subprocess.run([str(HELPER), "--check", str(self.tmp / "link")], capture_output=True,
                           text=True, env=self.env(), check=False, timeout=30)
        self.assertEqual((p.returncode, p.stderr.strip()), (1, "host-probe: refused: not a regular file"))

    def test_usage(self) -> None:
        (self.tmp / "link").symlink_to(self.tmp)
        for argv in ([], ["--check"], ["-x"], ["a", "b"], ["relative/dir"], [str(self.tmp / "link")]):
            with self.subTest(argv=argv):
                p = subprocess.run([str(HELPER), *argv], capture_output=True, text=True,
                                   env=self.env(), check=False, timeout=30)
                self.assertEqual(p.returncode, 2)


class ServeTest(Base):
    """host-probe.sh DIR with probe.Probes on the other side."""

    def serve(self, mode: str, max_stop: int = 1) -> probe.Probes:
        self.dir = self.tmp / "probe"
        helper = subprocess.Popen([str(HELPER), str(self.dir)], env=self.env(mode),
                                  stderr=subprocess.DEVNULL)

        def stop() -> None:
            self.dir.mkdir(exist_ok=True)
            (self.dir / "quit").touch()
            try:
                helper.wait(timeout=30)
            except subprocess.TimeoutExpired:
                helper.kill()
                helper.wait()
        self.addCleanup(stop)
        return probe.Probes(self.dir, arm_timeout=30, max_stop=max_stop)

    def stopped_pid(self, probes: probe.Probes, handle: str) -> int:
        pid = int(probe.parse(probes.path(handle, "stopped").read_text(encoding="utf-8"))["pid"])
        self.addCleanup(lambda: subprocess.run(["kill", "-KILL", str(pid)], check=False,
                                               capture_output=True))
        return pid

    def done(self, probes: probe.Probes, handle: str) -> None:
        """Waits until the helper has finished the request: a next one gets served."""
        probes.arm(handle + "-next", REQUEST)

    def test_a_stop_healed_by_the_test_bed(self) -> None:
        probes = self.serve("stop", max_stop=30)  # the heal comes well within it
        before = time.time_ns()
        probes.arm("sync", REQUEST)
        node, t = probes.wait_stopped("sync", 30)
        self.assertEqual(node, "node2")
        self.assertGreaterEqual(t, before)
        pid = self.stopped_pid(probes, "sync")
        self.assertEqual(state(pid), "T")
        os.kill(pid, signal.SIGCONT)
        probes.check_held("sync")
        self.assertIn("cib_process_sync", (self.tmp / "prog").read_text(encoding="utf-8"))
        self.assertEqual(probes.version(), "bpftrace v0.26.0")

    def test_a_stop_that_lasts_too_long_is_ended_by_the_helper(self) -> None:
        probes = self.serve("stop")
        probes.arm("sync", REQUEST)
        probes.wait_stopped("sync", 30)
        pid = self.stopped_pid(probes, "sync")
        expired = probes.path("sync", "expired")
        deadline = time.monotonic() + 30
        while not expired.exists() and time.monotonic() < deadline:
            time.sleep(0.05)
        self.assertNotEqual(state(pid), "T")
        with self.assertRaisesRegex(LabError, "longer than 1 s"):
            probes.check_held("sync")

    def test_the_longest_stop_of_a_point(self) -> None:
        probes = self.serve("stop", max_stop=30)  # the point's own limit comes first
        probes.arm("sync", {**REQUEST, "point": {"function": "cib_process_sync", "max_stop": 1}})
        probes.wait_stopped("sync", 30)
        self.stopped_pid(probes, "sync")
        expired = probes.path("sync", "expired")
        deadline = time.monotonic() + 20
        while not expired.exists() and time.monotonic() < deadline:
            time.sleep(0.05)
        with self.assertRaisesRegex(LabError, "longer than 1 s"):
            probes.check_held("sync")

    def test_a_stopped_daemon_goes_on_when_the_helper_quits(self) -> None:
        probes = self.serve("stop", max_stop=30)
        probes.arm("sync", REQUEST)
        probes.wait_stopped("sync", 30)
        pid = self.stopped_pid(probes, "sync")
        (self.dir / "quit").touch()
        deadline = time.monotonic() + 30
        while state(pid) == "T" and time.monotonic() < deadline:
            time.sleep(0.05)
        self.assertNotEqual(state(pid), "T")
        self.assertFalse(probes.path("sync", "expired").exists())

    def test_files_are_replaced_not_written_through_links(self) -> None:
        self.dir = self.tmp / "probe"
        self.dir.mkdir()
        target = self.tmp / "target"
        target.mkdir()
        (self.dir / "helper.version").symlink_to(target)
        probes = self.serve("stop")
        self.done(probes, "x")
        self.assertFalse((self.dir / "helper.version").is_symlink())
        self.assertEqual(list(target.iterdir()), [])

    def test_a_refused_request(self) -> None:
        probes = self.serve("stop")
        with self.assertRaisesRegex(LabError, "refused: no plain file for libcrmcluster"):
            probes.arm("x", {**REQUEST, "point": {"function": "f", "object": "libcrmcluster"}})
        # what testbed/probe.py would not send: the helper's own rules
        probes.ids["raw"] = "f" * 16
        self.dir.mkdir(parents=True, exist_ok=True)
        probes.path("raw", "request").write_text(
            probe.request_text(REQUEST).replace("pacemaker-based", "sshd"), encoding="utf-8")
        with self.assertRaisesRegex(LabError, "refused: daemon not allowed"):
            probes.wait_stopped("raw", 30)

    def test_bpftrace_that_fails(self) -> None:
        probes = self.serve("fail")
        with self.assertRaisesRegex(LabError, "bpftrace ended: ERROR: no BTF"):
            probes.arm("x", REQUEST)

    def test_bpftrace_that_ends_without_a_stop(self) -> None:
        probes = self.serve("quiet")
        probes.arm("x", REQUEST)
        with self.assertRaisesRegex(LabError, "without a stop"):
            probes.wait_stopped("x", 30)

    def serve_with_a_late_look(self, mode: str) -> probe.Probes:
        """A daemon is stopped after the helper looked for that and before it acts on what it saw."""
        grep = shutil.which("grep")
        assert grep is not None
        late = self.tmp / "late"
        late.mkdir()
        (late / "grep").write_text(LATE_GREP.replace("@GREP@", grep), encoding="utf-8")
        (late / "grep").chmod(0o755)
        with mock.patch.dict(os.environ, {"PATH": f"{late}:{os.environ['PATH']}"}):
            return self.serve(mode, max_stop=30)

    def test_a_stop_seen_after_bpftrace_ended(self) -> None:
        probes = self.serve_with_a_late_look("late-ends")
        probes.arm("x", REQUEST)
        self.assertEqual(probes.wait_stopped("x", 30)[0], "node2")
        pid = self.stopped_pid(probes, "x")
        self.assertEqual(state(pid), "T")
        probes.cancel("x")  # not wanted any more: the daemon goes on
        self.done(probes, "x")
        self.assertNotEqual(state(pid), "T")

    def test_a_stop_that_comes_as_it_is_cancelled(self) -> None:
        probes = self.serve_with_a_late_look("late-stays")
        probes.arm("x", REQUEST)
        probes.cancel("x")
        self.done(probes, "x")
        self.assertFalse(probes.path("x", "stopped").exists())
        pid = int((self.tmp / "pids").read_text(encoding="utf-8").split()[0])  # that of the first request
        self.assertNotEqual(state(pid), "T")

    def test_two_stops_at_once_are_an_error(self) -> None:
        probes = self.serve("two")
        probes.arm("x", REQUEST)
        with self.assertRaisesRegex(LabError, "2 processes stopped at once"):
            probes.wait_stopped("x", 30)

    def test_a_cancelled_stop(self) -> None:
        probes = self.serve("never")
        probes.arm("x", REQUEST)
        with self.assertRaisesRegex(LabError, "no stop within"):
            probes.wait_stopped("x", 0.2)  # cancels
        self.assertTrue(probes.path("x", "cancel").exists())
        self.done(probes, "x")

    def test_a_request_that_is_not_a_small_file_is_refused(self) -> None:
        probes = self.serve("stop")
        self.dir.mkdir(parents=True, exist_ok=True)
        probes.ids["dir"], probes.ids["big"] = "d" * 16, "b" * 16
        probes.path("dir", "request").mkdir()
        with self.assertRaisesRegex(LabError, "refused"):
            probes.wait_stopped("dir", 30)
        probes.path("big", "request").write_text(probe.request_text(REQUEST) + "#" * 5000,
                                                 encoding="utf-8")
        with self.assertRaisesRegex(LabError, "refused"):  # cut at 4 KiB: no longer key=value
            probes.wait_stopped("big", 30)

    def test_requests_with_other_names_are_removed(self) -> None:
        probes = self.serve("stop")
        self.dir.mkdir(parents=True, exist_ok=True)
        (self.dir / "not-an-id.request").write_text("", encoding="utf-8")
        self.done(probes, "x")
        odd = self.dir / "not-an-id.request"
        deadline = time.monotonic() + 30
        while odd.exists() and time.monotonic() < deadline:
            time.sleep(0.05)
        self.assertFalse(odd.exists())


class ProbesTest(unittest.TestCase):
    """probe.Probes without a helper."""

    def setUp(self) -> None:
        d = tempfile.TemporaryDirectory()
        self.addCleanup(d.cleanup)
        self.dir = Path(d.name)

    def test_without_a_helper_arming_times_out_and_cancels(self) -> None:
        probes = probe.Probes(self.dir, arm_timeout=0.1)
        with self.assertRaisesRegex(LabError, "is testbed/host-probe.sh running"):
            probes.arm("x", REQUEST)
        self.assertEqual(probe.parse(probes.path("x", "request").read_text(encoding="utf-8")),
                         {"daemon": "pacemaker-based", "object": "pacemaker-based",
                          "function": "cib_process_sync", "where": "entry", "nodes": "node2,node3",
                          "max_stop": "10"})
        self.assertTrue(probes.path("x", "cancel").exists())
        self.assertEqual(probes.version(), "unknown")

    def test_a_request_the_rules_refuse_is_not_written(self) -> None:
        probes = probe.Probes(self.dir)
        with self.assertRaisesRegex(LabError, "C identifier"):
            probes.arm("x", {**REQUEST, "point": {"function": "a b"}})
        self.assertEqual(list(self.dir.iterdir()), [])
        probes.cancel("x")  # nothing asked, nothing to cancel
        self.assertEqual(list(self.dir.iterdir()), [])

    def test_an_incomplete_record_of_the_helper(self) -> None:
        probes = probe.Probes(self.dir)
        probes.ids["x"] = "0" * 16
        probes.path("x", "stopped").write_text("node=node2\ntime=soon\n", encoding="utf-8")
        with self.assertRaisesRegex(LabError, "incomplete"):
            probes.wait_stopped("x", 1)

    def test_points(self) -> None:
        self.assertIsNone(probe.point_problem(REQUEST))
        bad: dict[str, dict[str, Any]] = {
            "no point": {k: v for k, v in REQUEST.items() if k != "point"},
            "point not an object": {**REQUEST, "point": "f"},
            "unknown key in point": {**REQUEST, "point": {"function": "f", "line": 3}},
            "function not a string": {**REQUEST, "point": {"function": 3}},
            "return not a boolean": {**REQUEST, "point": {"function": "f", "return": 1}},
            "max_stop 0": {**REQUEST, "point": {"function": "f", "max_stop": 0}},
            "max_stop too long": {**REQUEST, "point": {"function": "f", "max_stop": probe.MAX_STOP_LIMIT + 1}},
            "max_stop not an integer": {**REQUEST, "point": {"function": "f", "max_stop": 2.5}},
            "max_stop a boolean": {**REQUEST, "point": {"function": "f", "max_stop": True}},
            "unknown daemon": {**REQUEST, "daemon": "sshd"},
            "nodes not a list": {**REQUEST, "nodes": "node2"},
            "empty nodes": {**REQUEST, "nodes": []},
            "a node and nodes": {**REQUEST, "node": "node2"},
        }
        for why, f in bad.items():
            with self.subTest(why):
                self.assertIsNotNone(probe.point_problem(f))
        self.assertEqual(probe.request_text({**REQUEST, "point": {"function": "f", "return": True,
                                                                  "object": "libcib"}}, 3),
                         "daemon=pacemaker-based\nobject=libcib\nfunction=f\nwhere=return\n"
                         "nodes=node2,node3\nmax_stop=3\n")
        self.assertEqual(probe.parse("a=b=c\nnoise\n"), {"a": "b=c"})
