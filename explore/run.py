#!/usr/bin/env python3
# SPDX-License-Identifier: GPL-2.0-or-later
"""Explore a model with pcmk-model and record the exploration.

    python3 -I explore/run.py MODEL --bounds JSON [--properties P,Q] [--max-states N]
                              [--out DIR] [--campaign FILE --area AREA --target T ...
                               [--commit SHA] [--image TAG]]

runs `pcmk-model explore --model MODEL` within the bounds (a JSON object, see
coverage/README.md) and prints a summary. `--out DIR` writes the whole result
(`result.json`) and each counterexample (`<property>.json`) there. Exit status: 0 when the
exploration was complete and found no violation, 1 when it found one or stopped at the limit
on states, 2 on a usage or setup error.

`--campaign FILE` also writes the exploration as a campaign record (coverage/README.md)
without an id, for `scripts/inventory add-campaign`, crediting the given targets of the
area. The commit is checked as for difftest/run.py: HEAD of a clean work tree.
"""

from __future__ import annotations

import argparse
import datetime
import json
import subprocess
import sys
from pathlib import Path
from typing import Any

if __package__ in (None, ""):  # run as a file (python3 -I path/to/this.py): import from the top level
    sys.path.insert(0, str(Path(__file__).resolve().parents[1]))

from difftest.run import campaign_commit  # noqa: E402

ROOT = Path(__file__).resolve().parents[1]
MODEL = ROOT / ".lake" / "build" / "bin" / "pcmk-model"


def explore(exe: Path, model: str, bounds: str, properties: str | None,
            max_states: int | None) -> dict[str, Any]:
    """Run pcmk-model explore and return its result. Raises ValueError on a usage error."""
    cmd = [str(exe), "explore", "--model", model, "--bounds", bounds]
    if properties is not None:
        cmd += ["--properties", properties]
    if max_states is not None:
        cmd += ["--max-states", str(max_states)]
    done = subprocess.run(cmd, capture_output=True, text=True, check=False)
    if done.returncode != 0:
        raise ValueError(done.stderr.strip() or f"pcmk-model exited with {done.returncode}")
    result: dict[str, Any] = json.loads(done.stdout)
    return result


def campaign(result: dict[str, Any], area: str, targets: list[str], commit: str,
             image: str | None) -> dict[str, Any]:
    """A campaign record of an exploration (without an id) for scripts/inventory add-campaign."""
    record: dict[str, Any] = {
        "date": datetime.date.today().isoformat(),
        "kind": "explore",
        "area": area,
        "targets": sorted(targets),
        "commit": commit,
        "pacemaker": "2.1.11",
        "params": {
            "model": result["model"],
            "properties": result["properties"],
            "bounds": result["bounds"],
            "max_states": result["max_states"],
        },
        "result": {
            "states": result["states"],
            "complete": result["complete"],
            "exhausted": result["exhausted"],
            "violations": result["violations"],
            "applicable": result["applicable"],
        },
    }
    if image:
        record["image"] = image
    return record


def summary(result: dict[str, Any]) -> str:
    lines = [
        f"explore {result['model']} {json.dumps(result['bounds'], sort_keys=True)}: "
        f"{result['states']} states, complete={result['complete']}, "
        f"exhausted={result['exhausted']}, violations={result['violations']}",
    ]
    for name in result["properties"]:
        found = [c for c in result["counterexamples"] if c["property"] == name]
        verdict = f"violated ({len(found[0]['events'])} steps)" if found else "holds"
        lines.append(f"  {name}: {verdict}, applies to {result['applicable'].get(name, 0)}")
    return "\n".join(lines)


def write_out(out: Path, result: dict[str, Any]) -> None:
    out.mkdir(parents=True, exist_ok=True)
    (out / "result.json").write_text(json.dumps(result, indent=2) + "\n", encoding="utf-8")
    for c in result["counterexamples"]:
        (out / f"{c['property']}.json").write_text(json.dumps(c, indent=2) + "\n", encoding="utf-8")


def main(argv: list[str] | None = None) -> int:
    ap = argparse.ArgumentParser(prog="explore/run.py", description=__doc__.split("\n\n")[0])
    ap.add_argument("model")
    ap.add_argument("--bounds", required=True, help="the bounds, a JSON object")
    ap.add_argument("--properties", help="properties to check, comma-separated (default: all)")
    ap.add_argument("--max-states", type=int, help="limit on distinct states")
    ap.add_argument("--out", type=Path, help="write the result and counterexamples here")
    ap.add_argument("--campaign", type=Path, help="write a campaign record of the run here")
    ap.add_argument("--area", help="area of the campaign (with --campaign)")
    ap.add_argument("--target", action="append", default=[], help="target credited (with --campaign)")
    ap.add_argument("--commit", help="commit that runs, where git cannot tell (with --campaign)")
    ap.add_argument("--image", help="oracle image tag to record (with --campaign)")
    ap.add_argument("--pcmk-model", type=Path, default=MODEL, help="the pcmk-model executable")
    args = ap.parse_args(argv)

    commit = None
    if args.campaign:
        if not args.area or not args.target:
            print("explore: --campaign needs --area and at least one --target", file=sys.stderr)
            return 2
        try:
            commit = campaign_commit(args.commit)
        except ValueError as e:
            print(f"explore: --campaign: {e}", file=sys.stderr)
            return 2
    if not args.pcmk_model.exists():
        print(f"explore: {args.pcmk_model} not found (lake build)", file=sys.stderr)
        return 2
    try:
        result = explore(args.pcmk_model, args.model, args.bounds, args.properties, args.max_states)
    except ValueError as e:
        print(f"explore: {e}", file=sys.stderr)
        return 2
    print(summary(result))
    if args.out:
        write_out(args.out, result)
    if args.campaign:
        assert commit is not None
        record = campaign(result, args.area, args.target, commit, args.image)
        args.campaign.write_text(json.dumps(record, indent=2) + "\n", encoding="utf-8")
    return 0 if result["complete"] and result["violations"] == 0 else 1


if __name__ == "__main__":
    sys.exit(main())
