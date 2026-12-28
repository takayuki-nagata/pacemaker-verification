# SPDX-License-Identifier: GPL-2.0-or-later
"""What the reducers of runs to traces (testbed/reduce_*.py) share: the error for a run they do
not take, the reading of the daemons' lines, where a trace ends, and the command line."""

from __future__ import annotations

import argparse
import json
import sys
from collections.abc import Callable
from pathlib import Path
from typing import Any

from testbed import logcat
from testbed.trace import read_jsonl


class UnsupportedError(Exception):
    """The run has something the model does not cover."""


def parsed(ev: dict[str, Any]) -> logcat.Line | None:
    """The line of the log event `ev` as testbed/logcat.py reads it, or None for a call it does
    not list. Raises UnsupportedError for a line of a listed call that does not fit its format."""
    try:
        return logcat.parse(ev)
    except logcat.LogFormatError as e:
        raise UnsupportedError(str(e)) from e


def spanned(t: int, until: int, **obs: Any) -> dict[str, Any]:
    """An observation of the driver's sequence that took effect between `t` and `until` (ms)."""
    return {"t": t, **obs, **({"span": until - t} if until > t else {})}


def activity_end(driver: list[dict[str, Any]]) -> int | None:
    """When (ns) the driver's activity ended, and with it the trace: at its `activity-end`, or at
    its `heal-all` in a run without it; None in a run without either."""
    return next((ev["t"] for kind in ("activity-end", "heal-all") for ev in driver
                 if ev.get("type") == kind), None)


def daemon_log(events: list[dict[str, Any]], node: str, daemons: tuple[str, ...]) -> list[dict[str, Any]]:
    """The lines of the `daemons` of `node`, in the order of the node's log. Raises
    UnsupportedError when one names no call: it might be one of those the reducer reads."""
    sources = {f"{node}/{d}": d for d in daemons}
    lines = [ev for ev in events if ev.get("type") == "log" and ev.get("src") in sources]
    if (bad := next((ev for ev in lines if not logcat.names_call(ev)), None)) is not None:
        text = bad.get("msg", bad.get("raw", ""))
        raise UnsupportedError(f"a line of {sources[bad['src']]} on {node} names no call: {text[:200]!r}")
    return sorted(lines, key=lambda ev: ev["seq"])


def main(name: str, reduce: Callable[[list[dict[str, Any]]], dict[str, Any]], doc: str,
         argv: list[str] | None) -> int:
    """The command line of the reducer testbed/`name`.py, with its module documentation `doc`."""
    ap = argparse.ArgumentParser(prog=f"testbed/{name}.py", description=doc.split("\n\n")[0])
    ap.add_argument("run", type=Path, help="a run directory of testbed/run.py")
    args = ap.parse_args(argv)
    try:
        trace = reduce(read_jsonl(args.run / "events.jsonl"))
    except UnsupportedError as e:
        print(f"{name}: unsupported: {e}", file=sys.stderr)
        return 2
    print(json.dumps(trace))
    return 0
