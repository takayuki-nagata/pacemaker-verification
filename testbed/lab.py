# SPDX-License-Identifier: GPL-2.0-or-later
"""A cluster of nodes built from namespaces and cgroups inside one container.

Each node is:

* a network namespace `pcmk-n<i>` joined by a veth pair to a bridge in the namespace
  `pcmk-sw`, with the address `198.18.0.<i>` (a benchmarking range, not a private one);
* a cgroup `/sys/fs/cgroup/testbed/node<i>`, through which the whole node is frozen (hang)
  or killed (crash, fencing);
* mount, UTS, IPC and PID namespaces created by `unshare`, whose first process
  (testbed/node-init.sh) mounts the node's own directories over /etc/corosync,
  /var/lib/pacemaker, /var/lib/corosync and /var/log, fresh tmpfs over /run, /tmp and
  /dev/shm, and starts corosync and pacemakerd.

The node's disk is `<run>/node<i>/` and survives a crash; its volatile state (/run,
/dev/shm and processes) does not. Every node mounts `<run>/ctl` at /testbed-ctl, through
which the test agents talk to the driver.

Everything here needs root with CAP_SYS_ADMIN and CAP_NET_ADMIN in the container (see
testbed/README.md). Namespaces are entered with `nsenter`, never with `ip netns exec`,
which remounts /sys and fails in a rootless container.
"""

from __future__ import annotations

import contextlib
import os
import shutil
import signal
import subprocess
import time
from dataclasses import dataclass, field
from pathlib import Path
from typing import Any

ROOT = Path(__file__).resolve().parents[1]
HERE = Path(__file__).resolve().parent

PREFIX = Path("/opt/pacemaker-san")
SUBNET = "198.18.0."
SWITCH = "pcmk-sw"
IFACE = "tb0"  # the node's interface (not eth0, which the container's own namespace has)
CGROUP = Path("/sys/fs/cgroup/testbed")
CTL_MOUNT = Path("/testbed-ctl")
FENCE_AGENT = PREFIX / "sbin" / "fence_testbed"
OCF_AGENT = Path("/usr/lib/ocf/resource.d/testbed/Probe")
PATH = f"{PREFIX}/sbin:{PREFIX}/bin:/usr/local/sbin:/usr/local/bin:/usr/sbin:/usr/bin:/sbin:/bin"
# Trace-level logging of the attribute manager, for trace validation: dampening timers,
# --wait's waitlist and its timeout, updates that change nothing are logged at trace level
# only, which PCMK_debug does not reach. Pacemaker enables a call site when its source
# file's name (__FILE__, a bare name in this build) is a substring of this list
# (crm_log_filter_source in lib/common/logging.c), in every process of a node. So the list
# names only the attribute manager's files that trace something (not attrd_elections.c,
# attrd_nodes.c, pacemaker-attrd.c), and not attrd_alerts.c (alerts, outside the model) nor
# attrd_utils.c: through utils.c, the latter would make lib/pengine/utils.c and
# lib/common/utils.c trace in every daemon (about 70% of the trace lines of a run, mostly
# the scheduler's), for two lines of its own (the pattern of a failure clearing, whose
# matches attrd_corosync.c traces, and the minimum protocol version, constant here).
# Library files whose names are substrings of the list trace too (lib/common/cib.c and
# messages.c, lib/cluster/corosync.c: about fifteen call sites); alerts.c and nodes.c do not.
# cpg.c (lib/cluster/cpg.c, the only file of that name) logs each message a process queues
# for its process group, with its number for it, and each one a process receives (addressed to
# it or to all, once the library has checked it), with the sender's number, which lets trace
# validation pair them. It traces in every daemon, about a quarter
# of the lines of a run.
TRACE_FILES = ("attrd_attributes.c,attrd_cib.c,attrd_corosync.c,attrd_ipc.c,attrd_messages.c,"
               "attrd_sync.c,cpg.c")

# Debug-level logging, for trace validation: of the attribute manager, and of the controller,
# whose join logs at debug only the offers it accepts ("Accepting join-%d request", in
# do_dc_join_filter_offer) and a finalization that syncs from the DC's own CIB ("Finalizing
# join-%d ... (sync'ing from local CIB)", in do_dc_join_finalize). PCMK_debug names daemons,
# and PCMK_trace_files does not affect it.
PCMK_DEBUG = "pacemaker-attrd,pacemaker-controld"

# The sanitizers write one file per process under the node's /var/log/sanitizer; leak
# detection needs ptrace and is off. log_path alone does not reach UBSan in a program that has
# AddressSanitizer too, so a preloaded library sets both (testbed/sanitizer/report-path.c);
# AddressSanitizer refuses to start after a preloaded library unless told not to check.
# UBSAN_OPTIONS names AddressSanitizer's files on purpose: UBSan starts at its first report, and
# then gives its log_path to AddressSanitizer, whose report would replace UBSan's in one file.
SANITIZER_DIR = Path("/usr/local/lib/testbed")
REPORT_PATH_LIB = SANITIZER_DIR / "report-path.so"
SUPPRESSIONS = SANITIZER_DIR / "ubsan.supp"
ASAN_OPTIONS = ("log_path=/var/log/sanitizer/asan:detect_leaks=0:abort_on_error=0:"
                "quarantine_size_mb=16:malloc_context_size=10:verify_asan_link_order=0")
UBSAN_OPTIONS = ("log_path=/var/log/sanitizer/asan:print_stacktrace=1:halt_on_error=0:"
                 f"suppressions={SUPPRESSIONS}")


class LabError(RuntimeError):
    pass


def run(argv: list[str], check: bool = True, timeout: float | None = 60,
        input: str | None = None) -> subprocess.CompletedProcess[str]:
    p = subprocess.run(argv, capture_output=True, text=True, timeout=timeout, input=input)
    if check and p.returncode != 0:
        raise LabError(f"{' '.join(argv)}: exit {p.returncode}: {p.stderr.strip() or p.stdout.strip()}")
    return p


def in_net(netns: str, argv: list[str], **kw: Any) -> subprocess.CompletedProcess[str]:
    return run(["nsenter", f"--net=/run/netns/{netns}", *argv], **kw)


def node_name(i: int) -> str:
    return f"node{i}"


def corosync_conf(nodes: int, token_ms: int = 3000, two_node: bool = False) -> str:
    """corosync.conf of an n-node cluster over UDP unicast.

    Not knet, corosync 3's default: knet insists on socket buffers larger than an unprivileged
    socket may have (SO_RCVBUFFORCE needs CAP_NET_ADMIN in the initial user namespace) and
    stops. The membership and ordering protocol (totem) is the same; udpu has no encryption,
    which an isolated test network does not need.

    With `two_node`, one node of two has quorum alone, once it has seen the other (votequorum
    then sets wait_for_all)."""
    entries = "".join(
        f"    node {{\n        ring0_addr: {SUBNET}{i}\n        name: {node_name(i)}\n"
        f"        nodeid: {i}\n    }}\n"
        for i in range(1, nodes + 1)
    )
    return (
        "# Written by testbed/lab.py\n"
        "totem {\n    version: 2\n    cluster_name: testbed\n    transport: udpu\n"
        "    crypto_cipher: none\n    crypto_hash: none\n"
        f"    token: {token_ms}\n}}\n\n"
        f"nodelist {{\n{entries}}}\n\n"
        "quorum {\n    provider: corosync_votequorum\n" + ("    two_node: 1\n" if two_node else "") + "}\n\n"
        # corosync would move itself to the root cgroup (for real-time scheduling) and so
        # escape the node's cgroup, through which the test bed freezes and kills the node.
        "system {\n    move_to_root_cgroup: no\n    sched_rr: no\n}\n\n"
        "logging {\n    to_logfile: yes\n    logfile: /var/log/corosync/corosync.log\n"
        "    to_stderr: no\n    to_syslog: no\n    timestamp: hires\n    debug: off\n}\n"
    )


@dataclass
class Node:
    index: int
    disk: Path
    netns: str
    cgroup: Path
    env: dict[str, str] = field(default_factory=dict)
    proc: subprocess.Popen[bytes] | None = None

    @property
    def name(self) -> str:
        return node_name(self.index)

    @property
    def address(self) -> str:
        return f"{SUBNET}{self.index}"

    def pids(self) -> list[int]:
        try:
            text = (self.cgroup / "cgroup.procs").read_text()
        except FileNotFoundError:
            return []
        return [int(x) for x in text.split()]

    def init_pid(self) -> int | None:
        """The pid, in the container, of the first process of the node's PID namespace."""
        for pid in self.pids():
            try:
                status = Path(f"/proc/{pid}/status").read_text()
            except OSError:
                continue
            for line in status.splitlines():
                if line.startswith("NSpid:"):
                    ids = line.split()[1:]
                    if len(ids) >= 2 and ids[-1] == "1":
                        return pid
        return None

    @property
    def running(self) -> bool:
        return self.init_pid() is not None

    def frozen(self) -> bool:
        try:
            return "frozen 1" in (self.cgroup / "cgroup.events").read_text()
        except FileNotFoundError:
            return False


class Lab:
    """A cluster of `nodes` nodes whose disks are under `run_dir`."""

    def __init__(self, run_dir: Path, nodes: int = 3, env: dict[str, str] | None = None,
                 token_ms: int = 3000, two_node: bool = False):
        self.dir = run_dir
        self.ctl = run_dir / "ctl"
        self.token_ms = token_ms
        self.two_node = two_node
        self.extra_env = env or {}
        self.nodes = [
            Node(i, run_dir / node_name(i), f"pcmk-n{i}", CGROUP / node_name(i))
            for i in range(1, nodes + 1)
        ]

    # ---- setup and teardown ----

    def setup(self) -> None:
        """Network, cgroups, the nodes' disks and the test agents; nothing runs yet."""
        self.teardown()
        self.dir.mkdir(parents=True, exist_ok=True)
        for sub in ("fence", "agent"):
            (self.ctl / sub).mkdir(parents=True, exist_ok=True)
        os.chmod(self.ctl, 0o755)
        CTL_MOUNT.mkdir(exist_ok=True)
        self._install_agents()
        self._install_clients()
        self._install_sanitizer()
        self._network()
        CGROUP.mkdir(exist_ok=True)
        for n in self.nodes:
            n.cgroup.mkdir(exist_ok=True)
            self._disk(n)

    def teardown(self) -> None:
        """Kill every node and remove the network and the cgroups (idempotent)."""
        for n in self.nodes:
            self.kill(n)
        for n in self.nodes:
            if n.cgroup.exists():
                n.cgroup.rmdir()
        if CGROUP.exists():
            for d in CGROUP.iterdir():
                if d.is_dir():
                    self._kill_cgroup(d)
                    d.rmdir()
        for ns in [SWITCH] + [n.netns for n in self.nodes]:
            if Path(f"/run/netns/{ns}").exists():
                run(["ip", "netns", "delete", ns], check=False)

    def _install_agents(self) -> None:
        shutil.copyfile(HERE / "agents" / "fence_testbed", FENCE_AGENT)
        os.chmod(FENCE_AGENT, 0o755)
        OCF_AGENT.parent.mkdir(parents=True, exist_ok=True)
        shutil.copyfile(HERE / "agents" / "ocf" / "Probe", OCF_AGENT)
        os.chmod(OCF_AGENT, 0o755)

    def _install_clients(self) -> None:
        """Make the test-bed client helpers (testbed/clients/) available to every node at
        /testbed-ctl/clients: a scenario step builds and runs one there, against the same
        Pacemaker prefix the node's daemons use (see testbed/clients and testbed/README.md)."""
        dst = self.ctl / "clients"
        dst.mkdir(parents=True, exist_ok=True)
        for src in sorted((HERE / "clients").glob("*")):
            if src.is_file():
                out = dst / src.name
                shutil.copyfile(src, out)
                os.chmod(out, 0o755 if src.suffix == ".sh" else 0o644)

    def _install_sanitizer(self) -> None:
        """Build the library that sends the sanitizers' reports to the node's files, and
        install UBSan's suppressions (testbed/sanitizer/)."""
        SANITIZER_DIR.mkdir(parents=True, exist_ok=True)
        shutil.copyfile(HERE / "sanitizer" / "ubsan.supp", SUPPRESSIONS)
        os.chmod(SUPPRESSIONS, 0o644)
        run(["cc", "-shared", "-fPIC", "-Wall", "-Wextra", "-Werror", "-o", str(REPORT_PATH_LIB),
             str(HERE / "sanitizer" / "report-path.c")])

    def _network(self) -> None:
        run(["ip", "netns", "add", SWITCH])
        in_net(SWITCH, ["ip", "link", "add", "br0", "type", "bridge"])
        in_net(SWITCH, ["ip", "link", "set", "lo", "up"])
        for n in self.nodes:
            run(["ip", "netns", "add", n.netns])
            port = f"p{n.index}"
            run(["ip", "link", "add", IFACE, "netns", n.netns, "type", "veth",
                 "peer", "name", port, "netns", SWITCH])
            in_net(SWITCH, ["ip", "link", "set", port, "master", "br0"])
            in_net(SWITCH, ["ip", "link", "set", port, "up"])
            in_net(n.netns, ["ip", "addr", "add", f"{n.address}/24", "dev", IFACE])
            in_net(n.netns, ["ip", "link", "set", IFACE, "up"])
            in_net(n.netns, ["ip", "link", "set", "lo", "up"])
        in_net(SWITCH, ["ip", "link", "set", "br0", "up"])

    def _disk(self, n: Node) -> None:
        d = n.disk
        etc = d / "etc-corosync"
        etc.mkdir(parents=True, exist_ok=True)
        (etc / "corosync.conf").write_text(corosync_conf(len(self.nodes), self.token_ms, self.two_node))
        (d / "var-lib-corosync").mkdir(exist_ok=True)
        for sub in ("cib", "pengine", "blackbox", "cores"):
            (d / "var-lib-pacemaker" / sub).mkdir(parents=True, exist_ok=True)
        for sub in ("pacemaker", "corosync", "sanitizer"):
            (d / "var-log" / sub).mkdir(parents=True, exist_ok=True)
        run(["chown", "-R", "hacluster:haclient", str(d / "var-lib-pacemaker"),
             str(d / "var-log" / "pacemaker")])
        os.chmod(d / "var-log" / "sanitizer", 0o1777)

    # ---- node lifecycle ----

    def node_env(self, n: Node) -> dict[str, str]:
        env = {
            "PATH": PATH,
            "HOME": "/root",
            "LANG": "C.UTF-8",
            "TZ": "UTC",
            "ASAN_OPTIONS": ASAN_OPTIONS,
            "UBSAN_OPTIONS": UBSAN_OPTIONS,
            "LD_PRELOAD": str(REPORT_PATH_LIB),
            "PCMK_logfile": "/var/log/pacemaker/pacemaker.log",
            "PCMK_logfacility": "none",
            "PCMK_debug": PCMK_DEBUG,
            "PCMK_trace_files": TRACE_FILES,
            "PCMK_blackbox": "no",
            "TESTBED_NODE": n.name,
            "TESTBED_DISK": str(n.disk),
            "TESTBED_CTL": str(self.ctl),
        }
        env.update(self.extra_env)
        return env

    def boot(self, n: Node) -> None:
        """Start the node: namespaces, then corosync, then pacemakerd (node-init.sh)."""
        if n.running:
            raise LabError(f"{n.name} is already running")
        self.thaw(n)
        script = (
            f"echo $$ > {n.cgroup}/cgroup.procs && exec nsenter --net=/run/netns/{n.netns} "
            "unshare --mount --uts --ipc --pid --fork --mount-proc --propagation private "
            f"/bin/sh {HERE / 'node-init.sh'}"
        )
        with open(n.disk / "init.log", "ab") as log:  # the child keeps its own descriptor
            n.proc = subprocess.Popen(["/bin/sh", "-c", script], env=self.node_env(n),
                                      stdin=subprocess.DEVNULL, stdout=log, stderr=log,
                                      start_new_session=True)
        deadline = time.monotonic() + 30
        while time.monotonic() < deadline:
            if n.running:
                return
            if n.proc.poll() is not None:
                raise LabError(f"{n.name} did not start; see {n.disk / 'init.log'}")
            time.sleep(0.1)
        raise LabError(f"{n.name} did not start within 30 s")

    def kill(self, n: Node) -> None:
        """Power the node off: every process of its cgroup, at once."""
        self._kill_cgroup(n.cgroup)
        if n.proc is not None:
            with contextlib.suppress(subprocess.TimeoutExpired):
                n.proc.wait(timeout=10)
            n.proc = None

    @staticmethod
    def _kill_cgroup(cg: Path) -> None:
        if not cg.exists():
            return
        kill_file = cg / "cgroup.kill"
        if kill_file.exists():
            kill_file.write_text("1")
            if (cg / "cgroup.freeze").exists():  # a frozen node: let the killed tasks run to exit
                (cg / "cgroup.freeze").write_text("0")
        else:  # kernels before cgroup.kill: freeze, kill each process, thaw
            (cg / "cgroup.freeze").write_text("1")
            for pid in (cg / "cgroup.procs").read_text().split():
                with contextlib.suppress(ProcessLookupError):
                    os.kill(int(pid), signal.SIGKILL)
            (cg / "cgroup.freeze").write_text("0")
        deadline = time.monotonic() + 30
        while time.monotonic() < deadline:
            if not (cg / "cgroup.procs").read_text().strip():
                return
            time.sleep(0.05)
        left = []
        for pid in (cg / "cgroup.procs").read_text().split():
            try:
                stat = Path(f"/proc/{pid}/stat").read_text()
                left.append(f"{pid} {stat[stat.index('(') : stat.rindex(')') + 1]} "
                            f"{stat[stat.rindex(')') + 2]}")
            except (OSError, ValueError):
                left.append(pid)
        raise LabError(f"processes of {cg} survived SIGKILL for 30 s: {', '.join(left)}")

    def freeze(self, n: Node) -> None:
        (n.cgroup / "cgroup.freeze").write_text("1")

    def thaw(self, n: Node) -> None:
        if (n.cgroup / "cgroup.freeze").exists():
            (n.cgroup / "cgroup.freeze").write_text("0")

    # ---- commands on a node ----

    def command(self, n: Node, argv: list[str]) -> list[str]:
        """The argv that runs `argv` inside node n, in its cgroup (frozen with it)."""
        pid = n.init_pid()
        if pid is None:
            raise LabError(f"{n.name} is not running")
        inner = " ".join(_quote(a) for a in argv)
        return ["/bin/sh", "-c",
                f"echo $$ > {n.cgroup}/cgroup.procs && exec nsenter --target {pid} "
                f"--net --mount --uts --ipc --pid -- {inner}"]

    def exec(self, n: Node, argv: list[str], timeout: float = 60,
             input: str | None = None) -> subprocess.CompletedProcess[str]:
        """Runs argv in node n and returns its result; raises TimeoutExpired on timeout."""
        env = self.node_env(n)
        return subprocess.run(self.command(n, argv), capture_output=True, text=True,
                              timeout=timeout, env=env, input=input)

    def node(self, name: str) -> Node:
        for n in self.nodes:
            if n.name == name:
                return n
        raise LabError(f"no node {name}")


def _quote(s: str) -> str:
    if s and all(c.isalnum() or c in "-_=./:,@%+" for c in s):
        return s
    return "'" + s.replace("'", "'\\''") + "'"
