#!/usr/bin/env python3
# SPDX-License-Identifier: GPL-2.0-or-later
"""Validate runs of the test bed against the model of the attribute manager.

    python3 -I testbed/validate.py RUN_DIR... [--max-configs N] [--pcmk-model PATH]
        [--campaign FILE --area AREA --target T ... [--commit SHA] [--image TAG]]

For each run (a directory testbed/run.py wrote), reduces its events.jsonl to the trace of
its attribute managers (testbed/reduce_attrd.py), writes it as `trace.json` in the run's
directory, runs `pcmk-model validate --model attrd` on it and writes the verdict as
`validation.json` there:

    {"result": "accepted" | "rejected" | "inconclusive" | "unsupported", "observations": n,
     "consumed": n, "configs": n, "reason": ...}

(`reason` for an unsupported run, why the reducer does not take it; the whole answer of
pcmk-model is in `validate.out.json`). It prints one line per run. Exit status: 0 when every
run was accepted, 1 when some run was rejected (and none was inconclusive or unsupported),
2 when some run was inconclusive or unsupported, or on a usage or setup error.

`--campaign FILE` writes the validation as a `trace` campaign record (coverage/README.md)
without an id, for `scripts/inventory add-campaign`, crediting the given targets of the area,
only when every run was accepted or rejected: an inconclusive or unsupported run is not a
verdict. The runs must be of one scenario. The commit is the validator's, checked as for
difftest/run.py (HEAD of a clean work tree); the commits the runs were made with are listed
in `params.testbed_commits`.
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
from testbed import workload  # noqa: E402
from testbed.reduce_attrd import UnsupportedError, reduce  # noqa: E402
from testbed.trace import read_jsonl  # noqa: E402

ROOT = Path(__file__).resolve().parents[1]
MODEL = ROOT / ".lake" / "build" / "bin" / "pcmk-model"
VERDICTS = ("accepted", "rejected", "inconclusive")


def validate_run(run_dir: Path, exe: Path, max_configs: int) -> dict[str, Any]:
    """Reduce and validate one run, writing trace.json, validate.out.json and
    validation.json in its directory; returns the verdict. Raises ValueError when pcmk-model
    does not give one (a usage error, or the replay refused the witness)."""
    try:
        trace = reduce(read_jsonl(run_dir / "events.jsonl"))
    except UnsupportedError as e:
        verdict: dict[str, Any] = {"result": "unsupported", "reason": str(e)}
    else:
        (run_dir / "trace.json").write_text(json.dumps(trace) + "\n", encoding="utf-8")
        done = subprocess.run([str(exe), "validate", "--model", "attrd", "--max-configs",
                               str(max_configs)], input=json.dumps(trace), capture_output=True,
                              text=True, check=False)
        if done.returncode != 0:
            raise ValueError(f"{run_dir}: pcmk-model exited with {done.returncode}: "
                             f"{done.stderr.strip()}")
        (run_dir / "validate.out.json").write_text(done.stdout, encoding="utf-8")
        out = json.loads(done.stdout)
        if out["result"] not in VERDICTS:
            raise ValueError(f"{run_dir}: unexpected result {out['result']}")
        verdict = {k: out[k] for k in ("result", "observations", "consumed", "configs")}
    (run_dir / "validation.json").write_text(json.dumps(verdict, indent=1) + "\n", encoding="utf-8")
    return verdict


def campaign(runs: list[tuple[dict[str, Any], dict[str, Any]]], area: str, targets: list[str],
             commit: str, image: str | None, max_configs: int) -> dict[str, Any]:
    """A trace campaign record (without an id) of runs, each its summary.json and verdict."""
    scenarios = {s["scenario"] for s, _ in runs}
    if len(scenarios) != 1:
        raise ValueError(f"the runs are of several scenarios: {', '.join(sorted(scenarios))}")
    scenario = scenarios.pop()
    record: dict[str, Any] = {
        "date": datetime.date.today().isoformat(),
        "kind": "trace",
        "area": area,
        "targets": sorted(targets),
        "commit": commit,
        "pacemaker": "2.1.11",
        "params": {
            "model": "attrd",
            "scenario": scenario,
            "faults": sorted({f for s, _ in runs for f in s.get("faults", [])}),
            "workload": workload.workload_names(workload.load(scenario)),
            "runs": len(runs),
            "seeds": [s["seed"] for s, _ in runs],
            "testbed_commits": sorted({s["commit"] for s, _ in runs if "commit" in s}),
            "max_configs": max_configs,
        },
        "result": {
            "events": sum(s.get("events", 0) for s, _ in runs),
            "observations": sum(v["observations"] for _, v in runs),
            "accepted": sum(1 for _, v in runs if v["result"] == "accepted"),
            "rejected": sum(1 for _, v in runs if v["result"] == "rejected"),
        },
    }
    if image:
        record["image"] = image
    return record


def main(argv: list[str] | None = None) -> int:
    ap = argparse.ArgumentParser(prog="testbed/validate.py", description=__doc__.split("\n\n")[0])
    ap.add_argument("runs", nargs="+", type=Path, help="run directories of testbed/run.py")
    ap.add_argument("--max-configs", type=int, default=2_000_000,
                    help="limit on the configurations of a search")
    ap.add_argument("--campaign", type=Path, help="write a campaign record here")
    ap.add_argument("--area", help="area of the campaign (with --campaign)")
    ap.add_argument("--target", action="append", default=[], help="target credited (with --campaign)")
    ap.add_argument("--commit", help="commit that runs, where git cannot tell (with --campaign)")
    ap.add_argument("--image", help="oracle image tag to record (with --campaign)")
    ap.add_argument("--pcmk-model", type=Path, default=MODEL, help="the pcmk-model executable")
    args = ap.parse_args(argv)

    commit = None
    if args.campaign:
        if not args.area or not args.target:
            print("validate: --campaign needs --area and at least one --target", file=sys.stderr)
            return 2
        try:
            commit = campaign_commit(args.commit)
        except ValueError as e:
            print(f"validate: --campaign: {e}", file=sys.stderr)
            return 2
    if not args.pcmk_model.exists():
        print(f"validate: {args.pcmk_model} not found (lake build)", file=sys.stderr)
        return 2
    runs = []
    for run_dir in args.runs:
        summary_file = run_dir / "summary.json"
        if not summary_file.exists():
            print(f"validate: {run_dir} is not a run of the test bed (no summary.json)",
                  file=sys.stderr)
            return 2
        summary = json.loads(summary_file.read_text(encoding="utf-8"))
        try:
            verdict = validate_run(run_dir, args.pcmk_model, args.max_configs)
        except ValueError as e:
            print(f"validate: {e}", file=sys.stderr)
            return 2
        detail = verdict.get("reason") or (f"{verdict['consumed']}/{verdict['observations']} "
                                           f"observations, {verdict['configs']} configurations")
        print(f"{run_dir.name}: {verdict['result']} ({detail})")
        runs.append((summary, verdict))
    results = {v["result"] for _, v in runs}
    if results & {"inconclusive", "unsupported"}:
        if args.campaign:
            print("validate: no campaign: some run has no verdict", file=sys.stderr)
        return 2
    if args.campaign:
        assert commit is not None
        try:
            record = campaign(runs, args.area, args.target, commit, args.image, args.max_configs)
        except (ValueError, workload.ScenarioError) as e:
            print(f"validate: --campaign: {e}", file=sys.stderr)
            return 2
        args.campaign.write_text(json.dumps(record, indent=2) + "\n", encoding="utf-8")
    return 1 if "rejected" in results else 0


if __name__ == "__main__":
    sys.exit(main())
