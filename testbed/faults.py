# SPDX-License-Identifier: GPL-2.0-or-later
"""Injection of the faults of coverage/faults.json into a running lab, and the fence service.

Every fault has an injection and a heal; `heal_all` undoes whatever is still in effect.
The ids are those of coverage/faults.json; an id that is not there is refused.

* delay: netem on the node's interface (only where the kernel has sch_netem; `netem_works`),
  or, with a `daemon`, a pause of that daemon of the node (SIGSTOP, healed by SIGCONT)
* partition: nft rules in the nodes' network namespaces dropping traffic from the other
  group (one direction only for an asymmetric partition, which is stress, not a fault of
  the model)
* hang: freeze of the node's cgroup
* crash-reboot: kill of the node's cgroup, then a boot from its disk, kept, wiped, or with
  the CIB of an earlier snapshot
* daemon-crash: SIGKILL of one Pacemaker subdaemon (pacemakerd respawns it)
* fence-failure: the fence service answers fail, never (hang) or late
* agent-failure: a rule for the Probe agent (fail, hang or delay of one action)
"""

from __future__ import annotations

import json
import shutil
import threading
import time
from pathlib import Path
from subprocess import TimeoutExpired
from typing import Any

from testbed.lab import IFACE, Lab, LabError, Node, in_net, run
from testbed.trace import Recorder

ROOT = Path(__file__).resolve().parents[1]
DAEMONS = ("pacemaker-attrd", "pacemaker-based", "pacemaker-controld", "pacemaker-execd",
           "pacemaker-fenced", "pacemaker-schedulerd")
FENCE_MODES = ("pass", "fail", "hang", "late", "lie")


def daemon_pattern(daemon: str) -> str:
    """The pattern of pkill -f that finds a subdaemon's process (not a client or a tail)."""
    return f"libexec/pacemaker/{daemon}( |$)"


def fault_ids() -> set[str]:
    data = json.loads((ROOT / "coverage" / "faults.json").read_text(encoding="utf-8"))
    return {f["id"] for f in data["faults"]}


def netem_works(lab: Lab) -> bool:
    """Whether netem can be attached here (the kernel module may be missing)."""
    n = lab.nodes[0]
    p = in_net(n.netns, ["tc", "qdisc", "add", "dev", IFACE, "root", "netem", "delay", "1ms"],
               check=False)
    if p.returncode != 0:
        return False
    in_net(n.netns, ["tc", "qdisc", "del", "dev", IFACE, "root"], check=False)
    return True


class FenceService:
    """Answers the requests of fence_testbed, by the current mode.

    pass: kill the target (if it runs), boot it again after `reboot_after` seconds for a
    reboot, answer success. fail: answer failure. hang: never answer. late: kill, answer
    success after `late_by` seconds. lie: answer success without killing (self-tests only).

    `lock` guards the nodes' power: `off`, and every boot and kill of a node, here and in
    the Injector, so that a fencing reboot and the heal of a crash-reboot do not both boot
    the same node.

    The threads that answer requests and the timers of reboots are kept, so that `close`
    can end them: a late answer is dropped, a pending reboot cancelled, and `close` waits
    for the requests being answered (up to its timeout).
    """

    LATE_BY = 20.0

    def __init__(self, lab: Lab, rec: Recorder, reboot_after: float = 5.0):
        self.lab, self.rec = lab, rec
        self.mode = "pass"
        self.late_by = self.LATE_BY
        self.reboot_after = reboot_after
        self.off: set[str] = set()
        self.dir = lab.ctl / "fence"
        self.stop = threading.Event()
        self.thread = threading.Thread(target=self._loop, daemon=True)
        self.lock = threading.Lock()
        self.workers: list[threading.Thread] = []
        self.timers: list[threading.Timer] = []

    def start(self) -> None:
        self.thread.start()

    def close(self, timeout: float = 60.0) -> None:
        """Stops the service; waits up to `timeout` seconds for requests being answered (a
        power-off may take that long)."""
        self.stop.set()
        if self.thread.is_alive():
            self.thread.join(timeout=5)
        for t in self.timers:
            t.cancel()
        deadline = time.monotonic() + timeout
        for w in self.workers:
            w.join(timeout=max(0.0, deadline - time.monotonic()))

    def _loop(self) -> None:
        seen: set[str] = set()
        while not self.stop.is_set():
            for req in sorted(self.dir.glob("*.req")):
                if req.name in seen:
                    continue
                seen.add(req.name)
                w = threading.Thread(target=self._handle, args=(req,), daemon=True)
                self.workers.append(w)
                w.start()
            time.sleep(0.1)

    def _handle(self, req: Path) -> None:
        if self.stop.is_set():
            return
        r = json.loads(req.read_text())
        mode = self.mode
        self.rec.event("driver", "fence-req", id=r["id"], action=r["action"], target=r["target"],
                       requester=r["from"], mode=mode)
        if mode == "hang":
            return
        rc = 0
        if mode == "fail":
            rc = 1
        elif mode in ("pass", "late"):
            try:
                self._power_off(r["target"])
            except Exception as e:  # the node may still run: fencing failed, say so
                self.rec.event("driver", "fault-error", id="fence-power-off", node=r["target"],
                               error=str(e))
                self._answer(r, 1)
                return
            if mode == "late" and self.stop.wait(self.late_by):
                return  # the run is over: answer nothing
            if r["action"] == "reboot":
                timer = threading.Timer(self.reboot_after, self._power_on, args=(r["target"],))
                timer.daemon = True
                self.timers.append(timer)
                timer.start()
        self._answer(r, rc)

    def _answer(self, r: dict[str, Any], rc: int) -> None:
        tmp = self.dir / f".{r['id']}.resp.tmp"
        tmp.write_text(json.dumps({"rc": rc}))
        tmp.rename(self.dir / f"{r['id']}.resp")
        self.rec.event("driver", "fence-resp", id=r["id"], target=r["target"], rc=rc)

    def _power_off(self, target: str) -> None:
        with self.lock:
            n = self.lab.node(target)
            self.lab.kill(n)
            self.off.add(target)
            self.rec.event("driver", "power", node=target, state="off", reason="fencing")

    def _power_on(self, target: str) -> None:
        """Boots a fenced node. Runs in a Timer thread, where an exception would be lost: a
        failed boot is recorded and the node stays off, for `power_on_all` to try again."""
        with self.lock:
            if self.stop.is_set() or target not in self.off:
                return
            n = self.lab.node(target)
            try:
                if not n.running:
                    self.lab.boot(n)
            except Exception as e:
                self.rec.event("driver", "fault-error", id="fence-power-on", node=target,
                               error=str(e))
                return
            self.off.discard(target)
            self.rec.event("driver", "power", node=target, state="on", reason="fencing reboot")

    def power_on_all(self) -> None:
        for target in sorted(self.off):
            self._power_on(target)


class Injector:
    """Injects and heals faults; every action is recorded as a `fault` or `heal` event."""

    def __init__(self, lab: Lab, rec: Recorder, fence: FenceService, netem: bool):
        self.lab, self.rec, self.fence, self.netem = lab, rec, fence, netem
        self.known = fault_ids()
        self.snapshots: dict[str, Path] = {}
        self.lock = threading.Lock()

    def snapshot(self) -> None:
        """Keep the CIB on every node's disk, for a later boot with an old CIB."""
        for n in self.lab.nodes:
            dst = self.lab.dir / "snapshots" / n.name
            if dst.exists():
                shutil.rmtree(dst)
            shutil.copytree(n.disk / "var-lib-pacemaker" / "cib", dst, symlinks=True)
            self.snapshots[n.name] = dst
        self.rec.event("driver", "snapshot-cib", nodes=[n.name for n in self.lab.nodes])

    def inject(self, f: dict[str, Any]) -> None:
        fid = f["id"]
        if fid not in self.known:
            raise LabError(f"fault {fid!r} is not in coverage/faults.json")
        with self.lock:
            begun = time.time_ns()  # a fault may take effect before the event is recorded
            getattr(self, "_" + fid.replace("-", "_"))(f, heal=False)
        self.rec.event("driver", "fault", begun=begun, **f)

    def heal(self, f: dict[str, Any]) -> None:
        with self.lock:
            begun = time.time_ns()
            getattr(self, "_" + f["id"].replace("-", "_"))(f, heal=True)
        self.rec.event("driver", "heal", begun=begun, **f)

    def heal_all(self) -> None:
        """Ends every fault: network rules, freezes, fence and agent modes, nodes that are off."""
        self.fence.mode, self.fence.late_by = "pass", FenceService.LATE_BY
        for n in self.lab.nodes:
            self.lab.thaw(n)
            if n.running:  # a paused daemon goes on
                for d in DAEMONS:
                    try:
                        self.lab.exec(n, ["pkill", "-CONT", "-f", daemon_pattern(d)], timeout=10)
                    except (LabError, TimeoutExpired) as e:
                        self.rec.event("driver", "fault-error", what="heal-all", error=str(e),
                                       fault={"id": "delay", "node": n.name, "daemon": d})
            in_net(n.netns, ["nft", "delete", "table", "inet", "testbed"], check=False)
            if self.netem:
                in_net(n.netns, ["tc", "qdisc", "del", "dev", IFACE, "root"], check=False)
        agent = self.lab.ctl / "agent"
        if agent.exists():
            shutil.rmtree(agent)
            agent.mkdir()
        self.fence.power_on_all()
        with self.fence.lock:
            for n in self.lab.nodes:
                if not n.running:
                    self.lab.boot(n)
                    self.fence.off.discard(n.name)
                    self.rec.event("driver", "power", node=n.name, state="on", reason="heal")
        self.rec.event("driver", "heal-all")

    # ---- the faults ----

    def _delay(self, f: dict[str, Any], heal: bool) -> None:
        n = self.lab.node(f["node"])
        if "daemon" in f:
            self._pause(n, f["daemon"], heal)
            return
        if heal:
            in_net(n.netns, ["tc", "qdisc", "del", "dev", IFACE, "root"], check=False)
            return
        if not self.netem:
            raise LabError("delay needs netem, which this kernel does not offer")
        argv = ["tc", "qdisc", "add", "dev", IFACE, "root", "netem", "delay", f"{f['ms']}ms"]
        if f.get("jitter_ms"):
            argv += [f"{f['jitter_ms']}ms", "distribution", "normal"]
        in_net(n.netns, argv)

    def _pause(self, n: Node, daemon: str, heal: bool) -> None:
        """Stops a daemon of the node (SIGSTOP), or lets it go on (SIGCONT). The kernel keeps
        what is sent to it meanwhile: its messages and its clients' requests wait."""
        if daemon not in DAEMONS:
            raise LabError(f"unknown daemon {daemon}")
        signal = "-CONT" if heal else "-STOP"
        p = self.lab.exec(n, ["pkill", signal, "-f", daemon_pattern(daemon)], timeout=10)
        if p.returncode != 0:
            raise LabError(f"no {daemon} to {'continue' if heal else 'stop'} on {n.name}")

    def _partition(self, f: dict[str, Any], heal: bool) -> None:
        groups = f["groups"]
        for gi, group in enumerate(groups):
            for name in group:
                n = self.lab.node(name)
                in_net(n.netns, ["nft", "delete", "table", "inet", "testbed"], check=False)
                if heal or (f.get("asymmetric") and gi != 0):
                    continue
                others = [self.lab.node(m).address for g in groups if g is not group for m in g]
                rules = (
                    "table inet testbed {\n chain input {\n"
                    "  type filter hook input priority 0; policy accept;\n"
                    f"  ip saddr {{ {', '.join(others)} }} drop\n }}\n}}\n"
                )
                in_net(n.netns, ["nft", "-f", "-"], input=rules)

    def _hang(self, f: dict[str, Any], heal: bool) -> None:
        n = self.lab.node(f["node"])
        (self.lab.thaw if heal else self.lab.freeze)(n)

    def _crash_reboot(self, f: dict[str, Any], heal: bool) -> None:
        n = self.lab.node(f["node"])
        if heal:
            with self.fence.lock:
                if not n.running and n.name not in self.fence.off:
                    self.lab.boot(n)
            return
        with self.fence.lock:
            self.lab.kill(n)
            disk = f.get("disk", "keep")
            cib = n.disk / "var-lib-pacemaker" / "cib"
            if disk == "wipe":
                for p in cib.iterdir():
                    p.unlink()
            elif disk == "old":
                snap = self.snapshots.get(n.name)
                if snap is None:
                    raise LabError("crash-reboot with an old CIB needs a snapshot first")
                for p in cib.iterdir():
                    p.unlink()
                for p in snap.iterdir():
                    shutil.copy2(p, cib / p.name)
                run(["chown", "-R", "hacluster:haclient", str(cib)])

    def _daemon_crash(self, f: dict[str, Any], heal: bool) -> None:
        if heal:
            return  # pacemakerd respawns it
        n = self.lab.node(f["node"])
        if f["daemon"] not in DAEMONS:
            raise LabError(f"unknown daemon {f['daemon']}")
        self.lab.exec(n, ["pkill", "-KILL", "-f", daemon_pattern(f["daemon"])], timeout=10)

    def _fence_failure(self, f: dict[str, Any], heal: bool) -> None:
        """Sets the fence service's mode for the window. A fencing request needs a node to
        fence: the fault freezes one for the window ("@<rsc>": the node where that resource
        runs when the fault starts, recorded in the fault). The node is found first, so that
        a failure to find it changes nothing."""
        mode = f["mode"]
        if mode not in FENCE_MODES:
            raise LabError(f"unknown fence mode {mode}")
        n = None
        if f.get("node"):
            if f["node"].startswith("@") and not heal:
                f["node"] = self.locate(f["node"][1:])
            n = self.lab.node(f["node"])
        if heal:
            self.fence.mode, self.fence.late_by = "pass", FenceService.LATE_BY
        else:
            self.fence.mode = mode
            self.fence.late_by = f.get("late_by", FenceService.LATE_BY)
        if n is not None:
            if heal:
                self.lab.thaw(n)
            else:
                self.lab.freeze(n)

    def locate(self, rsc: str) -> str:
        """The node where resource rsc runs, as a running node reports it."""
        for n in self.lab.nodes:
            if not n.running or n.frozen():
                continue
            p = self.lab.exec(n, ["crm_resource", "--locate", "-r", rsc, "-Q"], timeout=20)
            names = p.stdout.split()
            if p.returncode == 0 and names:
                return names[0]
        raise LabError(f"cannot tell where {rsc} runs")

    def _agent_failure(self, f: dict[str, Any], heal: bool) -> None:
        for name in f["nodes"]:
            for action, what in f["rules"].items():
                p = self.lab.ctl / "agent" / name / f["rsc"] / action
                if heal:
                    p.unlink(missing_ok=True)
                else:
                    p.parent.mkdir(parents=True, exist_ok=True)
                    p.write_text(what + "\n")
