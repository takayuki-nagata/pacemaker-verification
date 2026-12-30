#!/usr/bin/env python3
# SPDX-License-Identifier: GPL-2.0-or-later
"""Whether trace validation notices errors of the model: validate runs of the test bed again with one
error put into the model.

    python3 -I testbed/mutate.py RUN_DIR... --work DIR --out FILE [--model attrd|cib|controld] [--mutant ID ...]
        [--factor N] [--max-configs N] [--timeout SECONDS]

The errors are those of `trace/mutants/MODEL.json`, a list of

    {"id": ID, "file": "PcmkVerif/Model/...", "old": TEXT, "new": TEXT, "misreading": WHAT,
     "upstream": {"path": FILE, "function": NAME} | "none (WHY)", "fixed_by": COMMIT}

each of which stands for a misreading of the C function `upstream`, or of what corosync does: `old`,
which the file has exactly once, becomes `new`. `fixed_by` is for an error that the model once had: the
commit that corrected it.

The library is copied to the directory DIR (a new one, or that of an earlier trial) and changed and
built there: the work tree is only read (do not build in it during a trial, which copies its build).
Only one trial at a time may use DIR, and a build that failed or was stopped is thrown away, as lake
may take what it left for that of another source. Each run (a directory testbed/run.py wrote) is
reduced as testbed/validate.py does and validated with the model as it is; runs that it does not
accept are left out. Then, for each error, the changed model is built and validates the same traces,
with a limit of `--factor` times the configurations that the model as it is took, at least
`perturb.FLOOR` and at most `--max-configs`. FILE gets one JSON object a line for each validation:

    {"run": NAME, "model": MODEL, "mutant": ID | null,
     "result": "rejected" | "inconclusive" | "accepted" | "no-answer" | "replay-refused",
     "reason": WHY-NO-ANSWER, "limit": n, "configs": n, "consumed": n, "observations": n,
     "positions": [...], "next": [...], "seconds": x, "mutation": SHA256, "source": SHA256, "trace": SHA256}

(`mutant` null: the model as it is; `positions` and `next`, where a search without a witness came
furthest). An existing FILE is continued as by testbed/perturb.py. Validations with an earlier
form of an error are not counted; FILE is refused if it has validations of these runs with another
library (`source`) or trace.

An error is `rejected` when some run was, `accepted` when all were, and else has `no verdict`: only the
first was noticed. An accepted run that took as many configurations as with the model as it is
(marked `=`) hints that the error made no difference to the search; without the mark, it may still
make none that a run could show. This judges the model's
validation, not Pacemaker, so it writes no campaign. Exit status: 0 when the trial ran, 1 when a
run was not accepted by the model as it is or the replay refused a witness, 2 when the reducer
did not take a run, an error does not build or builds to the same program, or on a usage or setup error.
"""

from __future__ import annotations

import argparse
import fcntl
import json
import shutil
import subprocess
import sys
from pathlib import Path
from typing import IO, Any

if __package__ in (None, ""):  # run as a file (python3 -I path/to/this.py): import from the top level
    sys.path.insert(0, str(Path(__file__).resolve().parents[1]))

from testbed.perturb import ask, digest, limit_of, read_records, settled  # noqa: E402
from testbed.reduce_common import UnsupportedError  # noqa: E402
from testbed.trace import read_jsonl  # noqa: E402
from testbed.validate import REDUCERS  # noqa: E402

ROOT = Path(__file__).resolve().parents[1]
# what `lake build pcmk-model` reads, besides the modules under PcmkVerif/
PROJECT = ("PcmkVerif.lean", "lakefile.toml", "lean-toolchain", "lake-manifest.json")
MARK = ".mutate"  # the file that tells a directory of ours from any other; not empty while its build is no sound one
# where the modules of each model are
MODULES: dict[str, tuple[str, ...]] = {
    "attrd": ("PcmkVerif/Model/Attrd/",), "cib": ("PcmkVerif/Model/Cib/",),
    "controld": ("PcmkVerif/Model/Controld/", "PcmkVerif/Model/Election.lean")}
KEYS = {"id", "file", "old", "new", "misreading", "upstream"}
MORE = ("positions", "next")

Mutant = dict[str, Any]


def load(model: str, root: Path = ROOT) -> list[Mutant]:
    """The errors to put into a model. Raises ValueError when the list is malformed."""
    path = root / "trace" / "mutants" / f"{model}.json"
    entries = json.loads(path.read_text(encoding="utf-8"))
    ids: set[str] = set()
    for m in entries:
        if not isinstance(m, dict) or not KEYS <= m.keys() <= KEYS | {"fixed_by"}:
            raise ValueError(f"{path}: an entry has not the keys {', '.join(sorted(KEYS))}")
        if m["id"] in ids:
            raise ValueError(f"{path}: two entries {m['id']}")
        ids.add(m["id"])
        # not the monitor of trace validation, which is no model of Pacemaker
        if not m["file"].startswith(MODULES[model]) or m["file"].endswith("/Trace.lean"):
            raise ValueError(f"{path}: {m['id']}: {m['file']} is not a module of the model")
        mutated((root / m["file"]).read_text(encoding="utf-8"), m)
    return list(entries)


def mutated(text: str, m: Mutant) -> str:
    """The module `text` with the error `m`."""
    if text.count(m["old"]) != 1 or m["old"] == m["new"]:
        raise ValueError(f"{m['id']}: {m['file']} has the old text {text.count(m['old'])} times, not once, "
                         f"or the new one is the same")
    return text.replace(m["old"], m["new"])


def sources(root: Path) -> dict[str, bytes]:
    """The files that make the library, by their paths."""
    paths = [*sorted((root / "PcmkVerif").rglob("*.lean")), *(root / name for name in PROJECT)]
    return {p.relative_to(root).as_posix(): p.read_bytes() for p in paths if p.exists()}


def prepare(work: Path) -> IO[str]:
    """Make `work` a directory for the changed library, or take that of an earlier trial. Returns the
    file that keeps other trials out while it is open. Raises ValueError for a directory with other
    contents or in use."""
    new = not (work / MARK).exists()
    if new and work.exists() and any(work.iterdir()):
        raise ValueError(f"{work} is not empty, nor the directory of an earlier trial")
    work.mkdir(parents=True, exist_ok=True)
    lock = (work / MARK).open("a", encoding="utf-8")
    try:
        fcntl.flock(lock, fcntl.LOCK_EX | fcntl.LOCK_NB)
    except OSError as e:
        lock.close()
        raise ValueError(f"{work} is in use by another trial") from e
    if new:
        (work / MARK).write_text("building\n", encoding="utf-8")
    return lock


def build(work: Path, root: Path, files: dict[str, bytes], lock: IO[str]) -> str | None:
    """Build pcmk-model in `work` from `files`, and from nothing else; returns why it does not build. It
    goes on from the last build there, or, if that did not end well, from the build of `root`. lake
    holds `lock` too: when only the trial is killed, `work` stays in use until lake has ended."""
    if (work / MARK).read_text(encoding="utf-8"):
        shutil.rmtree(work / ".lake", ignore_errors=True)
        if (root / ".lake" / "build").exists():
            shutil.copytree(root / ".lake" / "build", work / ".lake" / "build", symlinks=True)
    (work / MARK).write_text("building\n", encoding="utf-8")
    shutil.rmtree(work / "PcmkVerif", ignore_errors=True)
    for name, data in files.items():
        (work / name).parent.mkdir(parents=True, exist_ok=True)
        (work / name).write_bytes(data)
    done = subprocess.run(["lake", "build", "pcmk-model"], cwd=work, capture_output=True, text=True, check=False,
                          pass_fds=(lock.fileno(),))
    if done.returncode != 0:
        return f"lake ended with {done.returncode}: {(done.stdout + done.stderr).strip()[-2000:]}"
    (work / MARK).write_text("", encoding="utf-8")
    return None


def verdict(results: list[str]) -> str:
    """What the validations of all runs say of an error."""
    if "rejected" in results:
        return "rejected"
    return "accepted" if all(r == "accepted" for r in results) else "no verdict"


def table(mutants: list[Mutant], runs: list[str], done: dict[tuple[str, str | None], dict[str, Any]]) -> str:
    """For each error its verdict and the result of each run, then how many errors have each verdict."""
    lines = [f"run {i}: {run}" for i, run in enumerate(runs, 1)]
    lines.append(f"{'':<34}{'verdict':<12}" + "".join(f"{i:>16}" for i in range(1, len(runs) + 1)))
    count = {"rejected": 0, "no verdict": 0, "accepted": 0}
    for m in mutants:
        rs = [done[run, m["id"]] for run in runs if (run, m["id"]) in done]
        if len(rs) == len(runs):
            v = verdict([r["result"] for r in rs])
            count[v] += 1
            same = [r["result"] == "accepted" and r["configs"] == done[r["run"], None]["configs"] for r in rs]
            lines.append(f"{m['id']:<34}{v:<12}" + "".join(
                f"{r['result'] + (' =' if s else ''):>16}" for r, s in zip(rs, same, strict=True)))
        else:
            count["not built"] = count.get("not built", 0) + 1
    return "\n".join([*lines, ", ".join(f"{n} {v}" for v, n in count.items())])


def main(argv: list[str] | None = None, root: Path = ROOT) -> int:
    ap = argparse.ArgumentParser(prog="testbed/mutate.py", description=__doc__.split("\n\n")[0])
    ap.add_argument("runs", nargs="+", type=Path, help="run directories of testbed/run.py")
    ap.add_argument("--work", type=Path, required=True, help="where to build the changed models")
    ap.add_argument("--out", type=Path, required=True, help="where to add a record of each validation")
    ap.add_argument("--model", choices=sorted(MODULES), default="attrd",
                    help="the model to change and to validate against (default attrd)")
    ap.add_argument("--mutant", action="append", help="only this error of the list (may be repeated)")
    ap.add_argument("--factor", type=int, default=4,
                    help="configurations for a changed model, in multiples of the unchanged one's (default 4)")
    ap.add_argument("--max-configs", type=int, default=200_000, help="limit on the configurations")
    ap.add_argument("--timeout", type=float, default=300, help="seconds for each validation")
    args = ap.parse_args(argv)
    exe = args.work / ".lake" / "build" / "bin" / "pcmk-model"
    status = 0
    lock: IO[str] | None = None
    try:
        mutants = load(args.model, root)
        if args.mutant:
            unknown = set(args.mutant) - {m["id"] for m in mutants}
            if unknown:
                raise ValueError(f"no such error: {', '.join(sorted(unknown))}")
            mutants = [m for m in mutants if m["id"] in args.mutant]
        files = sources(root)
        source = digest(b"".join(name.encode() + b"\0" + digest(data).encode() for name, data in files.items()))
        mutation = {None: "", **{m["id"]: digest(json.dumps([m["file"], m["old"], m["new"]]).encode())
                                 for m in mutants}}
        traces: dict[str, dict[str, Any]] = {}
        for run_dir in args.runs:
            name = run_dir.resolve().name
            try:
                trace = REDUCERS[args.model](read_jsonl(run_dir / "events.jsonl"))
            except UnsupportedError as e:
                print(f"{name}: unsupported ({e})")
                status = 2
                continue
            if traces.setdefault(name, trace) != trace:
                raise ValueError(f"two runs {name}")
        hashes = {name: digest(json.dumps(trace).encode()) for name, trace in traces.items()}
        done: dict[tuple[str, str | None], dict[str, Any]] = {}  # the last record of each
        for r in read_records(args.out, "mutant"):
            if r["model"] == args.model and r["run"] in traces:
                if (r["source"], r["trace"]) != (source, hashes[r["run"]]):
                    raise ValueError(f"{args.out} has validations of a run {r['run']} with another library or trace")
                if mutation.get(r["mutant"]) == r["mutation"]:
                    done[r["run"], r["mutant"]] = r
        lock = prepare(args.work)
        error = build(args.work, root, files, lock)
        if error is not None:
            raise ValueError(f"the model as it is does not build: {error}")
        intact = digest(exe.read_bytes())

        with args.out.open("a", encoding="utf-8") as out:
            def validate(run: str, mutant: str | None, limit: int) -> dict[str, Any]:
                """The validation of a run, made unless `done` has it."""
                r = done.get((run, mutant))
                if r is None or not settled(r, limit):
                    r = {"run": run, "model": args.model, "mutant": mutant,
                         **ask(traces[run], exe, args.model, limit, args.timeout, MORE),
                         "mutation": mutation[mutant], "source": source, "trace": hashes[run]}
                    done[run, mutant] = r
                    out.write(json.dumps(r) + "\n")
                    out.flush()
                return r

            limits: dict[str, int] = {}
            for run in traces:
                r = validate(run, None, args.max_configs)
                print(f"{run}: {r['result']} by the model as it is, {r['configs']} configurations", flush=True)
                if r["result"] == "accepted":
                    limits[run] = limit_of(r["configs"], args.factor, args.max_configs)
                else:
                    status = max(status, 1)
            for m in mutants if limits else []:
                if all(settled(done.get((run, m["id"])), limit) for run, limit in limits.items()):
                    continue
                changed = mutated(files[m["file"]].decode(), m).encode()
                error = build(args.work, root, {**files, m["file"]: changed}, lock)
                if error is None and digest(exe.read_bytes()) == intact:
                    error = "it builds to the same program"
                if error is not None:
                    print(f"{m['id']}: not built: {error}", flush=True)
                    status = 2
                    continue
                results = [validate(run, m["id"], limit)["result"] for run, limit in limits.items()]
                print(f"{m['id']}: {', '.join(results)}", flush=True)
    except (OSError, ValueError) as e:
        print(f"mutate: {e}", file=sys.stderr)
        return 2
    finally:
        if lock is not None:
            lock.close()
    if not limits:
        print("the model as it is accepts no run: no error was tried")
        return status
    print(table(mutants, list(limits), done))
    refused = any(done[k]["result"] == "replay-refused" for k in done if k[0] in limits)
    return max(status, int(refused))


if __name__ == "__main__":
    sys.exit(main())
