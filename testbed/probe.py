# SPDX-License-Identifier: GPL-2.0-or-later
"""Stops of a daemon at a point of its code, through the host's probe helper.

A fault step `{"fault": {"id": "delay", "daemon": D, "point": {...}, "nodes": [...]}}` stops
daemon D of one of the nodes when it enters a function (or returns from it), rather than at
once as a pause does (testbed/faults.py). The container cannot attach probes (rootless
podman), so testbed/host-probe.sh does it on the host, as root, with bpftrace. This module
is the test bed's side of their exchange, through files in a directory both see
(`.lake/probe/` of the work tree, which the container mounts):

    <id>.request   the test bed: key=value lines (written to a temporary name, then renamed)
    <id>.armed     the helper: the probe is attached
    <id>.stopped   the helper: key=value lines node, pid and time (ns since the epoch, read
                   on the host after the kernel stopped the process)
    <id>.expired   the helper: the stop lasted longer than max_stop seconds, and the helper
                   let the daemon go on by itself
    <id>.error     the helper: the request was refused or the probe failed (the reason)
    <id>.cancel    the test bed: the stop is no longer wanted (the helper detaches, and
                   lets go on what it stopped)
    helper.version the helper, when it starts: bpftrace=<its version line>

The request names only values the helper checks against fixed rules: a daemon of DAEMONS, an
object of OBJECTS, a C identifier, nodes nodeN, entry or return, which the helper puts into a
fixed bpftrace program; and the longest stop, at most MAX_STOP_LIMIT seconds, which the helper
itself keeps to. Nothing the container writes is run as code on the host.

The stop is a delay of the daemon, as a pause is: it is recorded as a `fault` event when the
helper reports it (with the node that stopped, and `begun` the helper's time), and healed by
the test bed's own SIGCONT (Injector.heal).
"""

from __future__ import annotations

import os
import re
import time
import uuid
from pathlib import Path
from typing import Any

from testbed.faults import DAEMONS
from testbed.lab import LabError

ROOT = Path(__file__).resolve().parents[1]
DEFAULT_DIR = ROOT / ".lake" / "probe"
# Shared objects of the build whose functions may be probed besides the daemons' own
OBJECTS = ("libcib", "libcrmcluster", "libcrmcommon")
FUNCTION = re.compile(r"[A-Za-z_][A-Za-z0-9_]{0,127}")
NODE = re.compile(r"node[0-9]{1,2}")
POINT_KEYS = {"function", "return", "object", "max_stop"}
MAX_STOP = 10  # seconds a stop may last before the helper lets the daemon go on, unless the point says
MAX_STOP_LIMIT = 60  # the most a point may say (host-probe.sh MAX_STOP_LIMIT)
ARM_TIMEOUT = 60.0  # seconds the helper may take to attach a probe
STOP_WAIT = 600  # seconds the helper waits for a stop before it detaches (host-probe.sh)
POLL = 0.05


def point_problem(f: dict[str, Any]) -> str | None:
    """Why a delay's `point` (and its `nodes`) cannot be requested, or None."""
    at = f.get("point")
    if not isinstance(at, dict) or "function" not in at or set(at) - POINT_KEYS:
        return f"'point' must be an object with 'function' and optionally {sorted(POINT_KEYS - {'function'})}"
    if not isinstance(at["function"], str) or not FUNCTION.fullmatch(at["function"]):
        return f"'point.function' {at['function']!r} is not a C identifier"
    if not isinstance(at.get("return", False), bool):
        return "'point.return' must be true or false"
    if "object" in at and at["object"] not in OBJECTS:
        return f"'point.object' must be one of {list(OBJECTS)}"
    longest = at.get("max_stop", MAX_STOP)
    if type(longest) is not int or not 1 <= longest <= MAX_STOP_LIMIT:
        return f"'point.max_stop' must be an integer from 1 to {MAX_STOP_LIMIT} (seconds)"
    if f.get("daemon") not in DAEMONS:
        return f"unknown daemon {f.get('daemon')!r}"
    nodes = f.get("nodes")
    if (not isinstance(nodes, list) or not nodes
            or not all(isinstance(n, str) and NODE.fullmatch(n) for n in nodes)):
        return "'nodes' must be a non-empty list of nodeN"
    if "node" in f:
        return "a stop at a point names candidate 'nodes', not 'node'"
    return None


def request_text(f: dict[str, Any], max_stop: int = MAX_STOP) -> str:
    """The request for the stop of delay f (checked by point_problem), as the helper reads it: it
    may last `max_stop` seconds, unless the point says how long."""
    at = f["point"]
    lines = {
        "daemon": f["daemon"],
        "object": at.get("object", f["daemon"]),
        "function": at["function"],
        "where": "return" if at.get("return") else "entry",
        "nodes": ",".join(f["nodes"]),
        "max_stop": str(at.get("max_stop", max_stop)),
    }
    return "".join(f"{k}={v}\n" for k, v in lines.items())


def parse(text: str) -> dict[str, str]:
    """key=value lines (what the helper writes)."""
    out = {}
    for line in text.splitlines():
        k, sep, v = line.partition("=")
        if sep:
            out[k] = v
    return out


class Probes:
    """The test bed's side of the exchange with the host's helper (see the module's docstring)."""

    def __init__(self, directory: Path = DEFAULT_DIR, arm_timeout: float = ARM_TIMEOUT,
                 max_stop: int = MAX_STOP):
        self.dir, self.arm_timeout, self.max_stop = directory, arm_timeout, max_stop
        self.ids: dict[str, str] = {}  # handle of the fault -> id of its request
        self.longest: dict[str, int] = {}  # handle -> seconds its stop may last

    def path(self, handle: str, suffix: str) -> Path:
        return self.dir / f"{self.ids[handle]}.{suffix}"

    def _error(self, handle: str) -> None:
        err = self.path(handle, "error")
        if err.exists():
            raise LabError(f"probe for {handle}: the host's helper: "
                           f"{err.read_text(encoding='utf-8').strip()}")

    def arm(self, handle: str, f: dict[str, Any]) -> None:
        """Asks the helper to stop as f says, and waits until the probe is attached."""
        problem = point_problem(f)
        if problem:
            raise LabError(f"probe for {handle}: {problem}")
        self.dir.mkdir(parents=True, exist_ok=True)
        self.ids[handle] = uuid.uuid4().hex[:16]
        self.longest[handle] = f["point"].get("max_stop", self.max_stop)
        tmp = self.path(handle, "tmp")
        tmp.write_text(request_text(f, self.max_stop), encoding="utf-8")
        os.replace(tmp, self.path(handle, "request"))
        deadline = time.monotonic() + self.arm_timeout
        while not self.path(handle, "armed").exists():
            self._error(handle)
            if time.monotonic() >= deadline:
                self.cancel(handle)
                raise LabError(f"probe for {handle}: the host's helper did not attach it within "
                               f"{self.arm_timeout} s (is testbed/host-probe.sh running?)")
            time.sleep(POLL)

    def wait_stopped(self, handle: str, timeout: float) -> tuple[str, int]:
        """Waits until the daemon has stopped: (its node, the helper's time in ns)."""
        deadline = time.monotonic() + timeout
        stopped = self.path(handle, "stopped")
        while not stopped.exists():
            self._error(handle)
            if time.monotonic() >= deadline:
                self.cancel(handle)
                raise LabError(f"probe for {handle}: no stop within {timeout} s")
            time.sleep(POLL)
        rec = parse(stopped.read_text(encoding="utf-8"))
        try:
            return rec["node"], int(rec["time"])
        except (KeyError, ValueError):
            raise LabError(f"probe for {handle}: the helper's record is incomplete: {rec}") from None

    def check_held(self, handle: str) -> None:
        """Before the heal: LabError if the helper let the daemon go on by itself."""
        self._error(handle)
        if self.path(handle, "expired").exists():
            raise LabError(f"probe for {handle}: the stop lasted longer than {self.longest[handle]} s; "
                           "the host's helper let the daemon go on")

    def version(self) -> str:
        """The helper's bpftrace, as the helper reported it ("unknown" when it did not)."""
        try:
            text = (self.dir / "helper.version").read_text(encoding="utf-8")
        except OSError:
            return "unknown"
        return parse(text).get("bpftrace", "unknown")

    def cancel(self, handle: str) -> None:
        """Tells the helper that the stop is not wanted (any more)."""
        if handle in self.ids:
            self.path(handle, "cancel").touch()
