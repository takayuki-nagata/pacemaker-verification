#!/usr/bin/env python3
# SPDX-License-Identifier: GPL-2.0-or-later
"""Run a differential test of pcmk-model against Pacemaker.

    python3 -I difftest/run.py {scores,dates,rules,placement,cib} --harness <dir> [--seed N] [--count N] [--report FILE]
                                            [--oracle-timeout S]
                                            [--campaign FILE [--commit SHA] [--image TAG]]

`--harness` is the output directory of oracle/harness/build.sh (inside the oracle image).
The harness runs with `ASAN_OPTIONS=detect_leaks=0` unless ASAN_OPTIONS is set; a run of it
that takes longer than `--oracle-timeout` seconds is killed and goes wrong.
The requests are the regression corpus (difftest/corpus/<subsystem>/*.jsonl), the generator's
boundary cases and `--count` random requests of each operation from `--seed`. Exit status:
0 when every compared request agrees, 1 on a disagreement or a run of the harness that went
wrong with no request to blame (then no campaign is written), 2 on a usage or setup error
(a harness that goes wrong on every run is one).

`--campaign FILE` also writes the run as a campaign record (coverage/README.md) without an
id, for `scripts/inventory add-campaign`. It names the commit that ran, which must be
the checked-out HEAD of a clean work tree (`--commit`, where git cannot tell, must name it
in full; where git can, it must equal HEAD), and
one target `<subsystem>/<op>` per operation, with per-target counts.
"""

from __future__ import annotations

import argparse
import datetime
import itertools
import json
import os
import subprocess
import sys
from collections.abc import Iterator
from pathlib import Path
from typing import Any

if __package__ in (None, ""):  # run as a file (python3 -I path/to/this.py): import from the top level
    sys.path.insert(0, str(Path(__file__).resolve().parents[1]))

from difftest import cib, dates, driver, placement, rules, scores  # noqa: E402

ROOT = Path(__file__).resolve().parents[1]

SUBSYSTEMS = {"cib": (cib, "cib"), "dates": (dates, "dates"),  # name -> (module, harness binary)
              "placement": (placement, "placement"), "rules": (rules, "rules"), "scores": (scores, "scores")}


def corpus(name: str) -> Iterator[dict[str, Any]]:
    """Requests of the regression corpus: one JSON object with a "request" per line."""
    for path in sorted((ROOT / "difftest" / "corpus" / name).glob("*.jsonl")):
        for line in path.read_text(encoding="utf-8").splitlines():
            if line.strip():
                yield json.loads(line)["request"]


def head_commit() -> str:
    """HEAD of the work tree, refusing local changes to tracked or untracked files."""
    def git(*args: str) -> str:
        return subprocess.run(["git", *args], cwd=ROOT, capture_output=True, text=True,
                              check=True).stdout.strip()
    if git("status", "--porcelain"):
        raise RuntimeError("the work tree has changes; a campaign records a committed tree")
    return git("rev-parse", "HEAD")


def campaign_commit(commit: str | None) -> str:
    """The commit a campaign records: HEAD of a clean work tree, which `commit` (if given)
    must equal; where git cannot tell, `commit` must be given. Raises ValueError."""
    try:
        head = head_commit()
    except RuntimeError as e:
        raise ValueError(str(e)) from None
    except (OSError, subprocess.CalledProcessError):
        head = None  # git cannot tell here (for example not a repository): --commit says
    if head is None and not commit:
        raise ValueError("git cannot tell the commit; pass --commit")
    if head is not None and commit and commit != head:
        raise ValueError(f"--commit {commit} is not HEAD ({head})")
    result = commit or head
    assert result is not None  # one of them is set, or ValueError was raised above
    return result


def campaign(subsystem: str, summary: driver.Summary, seed: int, count: int, commit: str,
             image: str | None) -> dict[str, Any]:
    """A campaign record of a run (without an id) for scripts/inventory add-campaign."""
    by_target = {
        f"{subsystem}/{op}": {"compared": t["agree"] + t["disagree"], **t}
        for op, t in sorted(summary.by_op.items())
    }
    record = {
        "date": datetime.date.today().isoformat(),
        "kind": "difftest",
        "area": subsystem,
        "targets": sorted(by_target),
        "commit": commit,
        "pacemaker": "2.1.11",
        "params": {"seed": seed, "count": count},
        "result": {
            "compared": summary.compared,
            "agree": summary.agree,
            "disagree": len(summary.disagreements),
            "skipped": summary.skipped,
            "by_target": by_target,
        },
    }
    if image:
        record["image"] = image
    return record


def oracle_env() -> dict[str, str]:
    """The oracle's environment: this one, with LeakSanitizer off unless ASAN_OPTIONS is set
    (in a container it cannot trace the process, and fails at exit)."""
    env = dict(os.environ)
    env.setdefault("ASAN_OPTIONS", "detect_leaks=0")
    return env


def main(argv: list[str] | None = None) -> int:
    ap = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    ap.add_argument("subsystem", choices=sorted(SUBSYSTEMS))
    ap.add_argument("--harness", required=True, type=Path, help="directory of the built harnesses")
    ap.add_argument("--model", default=str(ROOT / ".lake" / "build" / "bin" / "pcmk-model"))
    ap.add_argument("--seed", type=int, default=0)
    ap.add_argument("--count", type=int, default=1000, help="random requests per operation")
    ap.add_argument("--report", type=Path, help="write the disagreements here as JSON lines")
    ap.add_argument("--show", type=int, default=10, help="disagreements to print")
    ap.add_argument("--oracle-timeout", type=float, default=driver.ORACLE_TIMEOUT,
                    help="seconds a run of the harness may take (one run answers up to "
                    f"{driver.BATCH} requests)")
    ap.add_argument("--campaign", type=Path, help="write a campaign record of the run here")
    ap.add_argument("--commit", help="commit that runs, where git cannot tell (with --campaign)")
    ap.add_argument("--image", help="oracle image tag to record (with --campaign)")
    args = ap.parse_args(argv)
    commit = args.commit
    if args.campaign:
        try:
            commit = campaign_commit(commit)
        except ValueError as e:
            print(f"difftest: --campaign: {e}", file=sys.stderr)
            return 2

    module, binary = SUBSYSTEMS[args.subsystem]
    harness = args.harness / binary
    for exe in (Path(args.model), harness):
        if not exe.is_file():
            print(f"difftest: {exe} not found (lake build; oracle/harness/build.sh)", file=sys.stderr)
            return 2

    requests = itertools.chain(corpus(args.subsystem), module.requests(args.seed, args.count))
    try:
        summary = driver.run([args.model], [str(harness)], requests, module.to_oracle,
                             normalize=getattr(module, "normalize", None), oracle_env=oracle_env(),
                             oracle_timeout=args.oracle_timeout)
    except driver.OracleBrokenError as e:
        print(f"difftest: {e}", file=sys.stderr)
        return 2

    print(
        f"difftest {args.subsystem}: seed {args.seed}, count {args.count}: "
        f"{summary.compared} compared, {summary.agree} agree, "
        f"{len(summary.disagreements)} disagree, {summary.skipped} unsupported (skipped)"
    )
    if summary.unattributed:
        print(f"difftest: {len(summary.unattributed)} runs of the harness went wrong although no "
              "request does on its own; the first:", file=sys.stderr)
        print(json.dumps(summary.unattributed[0]), file=sys.stderr)
    for d in summary.disagreements[: args.show]:
        print(json.dumps({"request": d.request, "model": d.model, "oracle": d.oracle}))
    if args.report:
        with args.report.open("w", encoding="utf-8") as f:
            for d in summary.disagreements:
                f.write(json.dumps({"request": d.request, "model": d.model, "oracle": d.oracle}) + "\n")
    if args.campaign and summary.unattributed:
        print("difftest: --campaign: not written, the run is not clean", file=sys.stderr)
        return 1
    if args.campaign:
        record = campaign(args.subsystem, summary, args.seed, args.count, commit, args.image)
        args.campaign.write_text(json.dumps(record, indent=2) + "\n", encoding="utf-8")
    if summary.compared == 0:
        print("difftest: nothing was compared", file=sys.stderr)
        return 1
    return 1 if summary.disagreements or summary.unattributed else 0


if __name__ == "__main__":
    sys.exit(main())
