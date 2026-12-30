#!/usr/bin/env python3
# SPDX-License-Identifier: GPL-2.0-or-later
"""Validate runs of the test bed against the model of the attribute manager, of the CIB managers
or of the controllers.

    python3 -I testbed/validate.py RUN_DIR... [--model attrd|cib|controld] [--max-configs N]
        [--pcmk-model PATH] [--campaign FILE --area AREA --target T ... [--commit SHA]
        [--image TAG]]

For each run (a directory testbed/run.py wrote), reduces its events.jsonl to the trace of
the daemons of the model (`--model`, the attribute managers by default: testbed/reduce_attrd.py;
`cib`, the CIB managers and the controllers' join: testbed/reduce_cib.py; `controld`, the election
of the DC and the join of the controllers: testbed/reduce_controld.py), writes it as `trace.json`
(`MODEL-trace.json` for the last two) in the run's directory, runs `pcmk-model validate --model
MODEL` on it and writes the verdict as `validation.json` (`MODEL-validation.json`) there:

    {"model": MODEL,
     "result": "accepted" | "rejected" | "inconclusive" | "unsupported" | "replay-refused",
     "observations": n, "consumed": n, "configs": n, "reason": ...}

and, for an accepted run, `transitions`, how many transitions of each kind of the model its witness
takes, 0 included. `reason` is for an unsupported run: why the reducer does not take it.
`unlisted`, if there, counts the log lines by call (`file.c:line`) that neither the reducers'
catalog nor the list of calls they do not read accounts for (testbed/unread.py); it says nothing
about the verdict. The whole answer of pcmk-model is in `validate.out.json`,
`MODEL-validate.out.json`. `replay-refused` is a bug of the validator: its search found a witness
that the replay refused; the answer is kept to look into it, and the other runs are still
validated. The files of the models are named apart so that a run validated against several keeps
them all; a validation that ends with no verdict or with a run the reducer does not take keeps nothing
of an earlier one but what it wrote. It prints one line per run. Exit status: 0 when every run was
accepted, 1 when some run was rejected (and every run has a verdict), 2 when some run was
inconclusive, unsupported or replay-refused, or on a usage or setup error.

`--campaign FILE` writes the validation as a `trace` campaign record (coverage/README.md)
without an id, for `scripts/inventory add-campaign`, crediting the given targets of the area.
A run that is inconclusive or unsupported has no verdict: the record lists it with its seed and
the reason (`result.no_verdict`), apart from those accepted and rejected, and the exit status is
2 all the same. No record is written when no run has a verdict, or when the replay refused a
witness. The runs must be of one scenario. The commit is the validator's, checked as for
difftest/run.py (HEAD of a clean work tree); the commits the runs were made with are listed
in `params.testbed_commits`.
"""

from __future__ import annotations

import argparse
import datetime
import json
import subprocess
import sys
from collections.abc import Callable
from pathlib import Path
from typing import Any

if __package__ in (None, ""):  # run as a file (python3 -I path/to/this.py): import from the top level
    sys.path.insert(0, str(Path(__file__).resolve().parents[1]))

from difftest.run import campaign_commit  # noqa: E402
from testbed import reduce_attrd, reduce_cib, reduce_controld, unread, workload  # noqa: E402
from testbed.reduce_common import UnsupportedError  # noqa: E402
from testbed.trace import read_jsonl  # noqa: E402

ROOT = Path(__file__).resolve().parents[1]
MODEL = ROOT / ".lake" / "build" / "bin" / "pcmk-model"
# pcmk-model's exit status for each result
STATUS = {"accepted": 0, "rejected": 0, "inconclusive": 0, "replay-refused": 1}
# the reducer of each model, which raises UnsupportedError for a run it does not take
REDUCERS: dict[str, Callable[[list[dict[str, Any]]], dict[str, Any]]] = {
    "attrd": reduce_attrd.reduce,
    "cib": reduce_cib.reduce,
    "controld": reduce_controld.reduce,
}


def files(model: str) -> tuple[str, str, str]:
    """The names of the trace, pcmk-model's answer and the verdict of a validation."""
    prefix = "" if model == "attrd" else f"{model}-"
    return f"{prefix}trace.json", f"{prefix}validate.out.json", f"{prefix}validation.json"


def validate_run(run_dir: Path, exe: Path, max_configs: int, model: str = "attrd") -> dict[str, Any]:
    """Reduce and validate one run against `model`, writing the trace, pcmk-model's answer and
    the verdict in its directory (`files`); returns the verdict. Raises ValueError when
    pcmk-model gives no answer (a usage error, or it was killed) or an unexpected one."""
    trace_file, out_file, verdict_file = (run_dir / f for f in files(model))
    for f in (trace_file, out_file, verdict_file):
        f.unlink(missing_ok=True)
    events = read_jsonl(run_dir / "events.jsonl")
    try:
        trace = REDUCERS[model](events)
    except UnsupportedError as e:
        verdict: dict[str, Any] = {"model": model, "result": "unsupported", "reason": str(e)}
    else:
        trace_file.write_text(json.dumps(trace) + "\n", encoding="utf-8")
        done = subprocess.run([str(exe), "validate", "--model", model, "--max-configs",
                               str(max_configs)], input=json.dumps(trace), capture_output=True,
                              text=True, check=False)
        if done.returncode not in STATUS.values() or not done.stdout.strip():
            raise ValueError(f"{run_dir}: pcmk-model exited with {done.returncode}: "
                             f"{done.stderr.strip()}")
        out_file.write_text(done.stdout, encoding="utf-8")
        out = json.loads(done.stdout)
        if STATUS.get(out["result"]) != done.returncode:
            raise ValueError(f"{run_dir}: unexpected result {out['result']} with exit status "
                             f"{done.returncode}")
        verdict = {"model": model, **{k: out[k] for k in ("result", "observations", "consumed",
                                                          "configs")}}
        if out["result"] == "accepted":
            verdict["transitions"] = out["transitions"]
            verdict["properties"] = out["properties"]
            if out.get("reordered"):  # only the CIB's
                verdict["reordered"] = out["reordered"]
    if unlisted := unread.unlisted(events):
        verdict["unlisted"] = unlisted
    verdict_file.write_text(json.dumps(verdict, indent=1) + "\n", encoding="utf-8")
    return verdict


# the results that are no verdict on the run
NO_VERDICT = ("inconclusive", "unsupported")


def detail(verdict: dict[str, Any]) -> str:
    """Why the reducer did not take a run, or how far its validation came."""
    return verdict.get("reason") or (f"{verdict['consumed']}/{verdict['observations']} "
                                     f"observations, {verdict['configs']} configurations")


def transitions(verdicts: list[dict[str, Any]]) -> dict[str, dict[str, int]]:
    """For each kind of transition of the model, how many of the accepted runs took it in their
    witness (`runs`), and how often in all (`steps`): 0 for a kind that none took."""
    counts: dict[str, dict[str, int]] = {}
    for v in verdicts:
        for kind, n in v.get("transitions", {}).items():
            c = counts.setdefault(kind, {"runs": 0, "steps": 0})
            c["runs"] += n > 0
            c["steps"] += n
    return counts


def properties(runs: list[tuple[dict[str, Any], dict[str, Any]]]) -> dict[str, dict[str, Any]]:
    """For each property of the model, of the runs accepted: to how many witnesses it applied
    (`runs`), at how many of their states and steps (`checked`), and the seeds of the runs whose
    witness violates it (`violated`). A violation is a candidate to look at, not a verdict."""
    found: dict[str, dict[str, Any]] = {}
    for summary, v in runs:
        for name, p in v.get("properties", {}).items():
            f = found.setdefault(name, {"runs": 0, "checked": 0, "violated": []})
            f["runs"] += p["checked"] > 0
            f["checked"] += p["checked"]
            if p["violated"]:
                f["violated"].append(summary["seed"])
    return found


def campaign(runs: list[tuple[dict[str, Any], dict[str, Any]]], area: str, targets: list[str],
             commit: str, image: str | None, max_configs: int, model: str = "attrd") -> dict[str, Any]:
    """A trace campaign record (without an id) of runs, each its summary.json and verdict. Raises
    ValueError for runs that make none."""
    scenarios = {s["scenario"] for s, _ in runs}
    if len(scenarios) != 1:
        raise ValueError(f"the runs are of several scenarios: {', '.join(sorted(scenarios))}")
    scenario = scenarios.pop()
    judged = [v for _, v in runs if v["result"] in ("accepted", "rejected")]
    if not judged:
        raise ValueError("no run has a verdict")
    held = properties(runs)
    if ((len(judged) < len(runs) or any(p["violated"] for p in held.values()))
            and len({s["seed"] for s, _ in runs}) < len(runs)):
        raise ValueError("two runs have the same seed, which is to tell the runs without a verdict "
                         "or with a violated property")
    no_verdict = [{"seed": s["seed"], "result": v["result"], "reason": detail(v)}
                  for s, v in runs if v["result"] in NO_VERDICT]
    taken = transitions(judged)
    record: dict[str, Any] = {
        "date": datetime.date.today().isoformat(),
        "kind": "trace",
        "area": area,
        "targets": sorted(targets),
        "commit": commit,
        "pacemaker": "2.1.11",
        "params": {
            "model": model,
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
            "observations": sum(v["observations"] for v in judged),
            "accepted": sum(1 for v in judged if v["result"] == "accepted"),
            "rejected": sum(1 for v in judged if v["result"] == "rejected"),
            **({"no_verdict": no_verdict} if no_verdict else {}),
            **({"transitions": taken} if taken else {}),
            **({"properties": held} if held else {}),
        },
    }
    if image:
        record["image"] = image
    return record


def main(argv: list[str] | None = None) -> int:
    ap = argparse.ArgumentParser(prog="testbed/validate.py", description=__doc__.split("\n\n")[0])
    ap.add_argument("runs", nargs="+", type=Path, help="run directories of testbed/run.py")
    ap.add_argument("--model", choices=sorted(REDUCERS), default="attrd",
                    help="the model to validate against (default attrd)")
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
    if args.campaign:
        args.campaign.unlink(missing_ok=True)  # when no record is written, none is left from before
    runs = []
    for run_dir in args.runs:
        summary_file = run_dir / "summary.json"
        if not summary_file.exists():
            print(f"validate: {run_dir} is not a run of the test bed (no summary.json)",
                  file=sys.stderr)
            return 2
        summary = json.loads(summary_file.read_text(encoding="utf-8"))
        try:
            verdict = validate_run(run_dir, args.pcmk_model, args.max_configs, args.model)
        except ValueError as e:
            print(f"validate: {e}", file=sys.stderr)
            return 2
        print(f"{run_dir.name}: {verdict['result']} ({detail(verdict)})")
        if "unlisted" in verdict:
            print(f"  log calls that testbed/unread.py does not account for: "
                  f"{', '.join(f'{call} ({n})' for call, n in verdict['unlisted'].items())}")
        if "reordered" in verdict:
            print(f"  digests that differ where the model's CIBs do not, taken for another order of the "
                  f"elements: {verdict['reordered']}")
        for name, p in verdict.get("properties", {}).items():
            if p["violated"]:
                print(f"  candidate: the run found violates {name} {p['violated']} times, "
                      f"first after {p['first']['move']} moves, at {p['first']['at']}")
        runs.append((summary, verdict))
    results = {v["result"] for _, v in runs}
    if "replay-refused" in results:
        if args.campaign:
            print("validate: no campaign: the replay refused a witness", file=sys.stderr)
        return 2
    if args.campaign:
        assert commit is not None
        try:
            record = campaign(runs, args.area, args.target, commit, args.image, args.max_configs,
                              args.model)
        except (ValueError, workload.ScenarioError) as e:
            print(f"validate: --campaign: {e}", file=sys.stderr)
            return 2
        args.campaign.write_text(json.dumps(record, indent=2) + "\n", encoding="utf-8")
        counts = record["result"]
        print(f"campaign written to {args.campaign}: {counts['accepted']} accepted, "
              f"{counts['rejected']} rejected, {len(counts.get('no_verdict', []))} without a verdict")
    return 2 if results & set(NO_VERDICT) else 1 if "rejected" in results else 0


if __name__ == "__main__":
    sys.exit(main())
