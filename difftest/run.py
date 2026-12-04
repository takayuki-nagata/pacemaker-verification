#!/usr/bin/env python3
# SPDX-License-Identifier: GPL-2.0-or-later
"""Run a differential test of pcmk-model against Pacemaker.

    python3 -I difftest/run.py scores --harness <dir> [--seed N] [--count N] [--report FILE]

`--harness` is the output directory of oracle/harness/build.sh (inside the oracle image).
The requests are the regression corpus (difftest/corpus/<subsystem>/*.jsonl), the generator's
boundary cases and `--count` random requests of each operation from `--seed`. Exit status:
0 when every compared request agrees, 1 on a disagreement, 2 on a usage or setup error.
"""

from __future__ import annotations

import argparse
import itertools
import json
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))

from difftest import driver, scores  # noqa: E402

SUBSYSTEMS = {"scores": (scores, "scores")}  # name -> (module, harness binary)


def corpus(name: str):
    """Requests of the regression corpus: one JSON object with a "request" per line."""
    for path in sorted((ROOT / "difftest" / "corpus" / name).glob("*.jsonl")):
        for line in path.read_text(encoding="utf-8").splitlines():
            if line.strip():
                yield json.loads(line)["request"]


def main(argv: list[str]) -> int:
    ap = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    ap.add_argument("subsystem", choices=sorted(SUBSYSTEMS))
    ap.add_argument("--harness", required=True, type=Path, help="directory of the built harnesses")
    ap.add_argument("--model", default=str(ROOT / ".lake" / "build" / "bin" / "pcmk-model"))
    ap.add_argument("--seed", type=int, default=0)
    ap.add_argument("--count", type=int, default=1000, help="random requests per operation")
    ap.add_argument("--report", type=Path, help="write the disagreements here as JSON lines")
    ap.add_argument("--show", type=int, default=10, help="disagreements to print")
    args = ap.parse_args(argv)

    module, binary = SUBSYSTEMS[args.subsystem]
    harness = args.harness / binary
    for exe in (Path(args.model), harness):
        if not exe.is_file():
            print(f"difftest: {exe} not found (lake build; oracle/harness/build.sh)", file=sys.stderr)
            return 2

    requests = itertools.chain(corpus(args.subsystem), module.requests(args.seed, args.count))
    summary = driver.run([args.model], [str(harness)], requests, module.to_oracle)

    print(
        f"difftest {args.subsystem}: seed {args.seed}, count {args.count}: "
        f"{summary.compared} compared, {summary.agree} agree, "
        f"{len(summary.disagreements)} disagree, {summary.skipped} unsupported (skipped)"
    )
    for d in summary.disagreements[: args.show]:
        print(json.dumps({"request": d.request, "model": d.model, "oracle": d.oracle}))
    if args.report:
        with args.report.open("w", encoding="utf-8") as f:
            for d in summary.disagreements:
                f.write(json.dumps({"request": d.request, "model": d.model, "oracle": d.oracle}) + "\n")
    if summary.compared == 0:
        print("difftest: nothing was compared", file=sys.stderr)
        return 1
    return 1 if summary.disagreements else 0


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
