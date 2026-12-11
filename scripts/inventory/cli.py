# SPDX-License-Identifier: GPL-2.0-or-later
"""Check and report the inventory: suspected bugs, the scope of the search, and what was run.

    uv run --locked --group dev python scripts/inventory check
    uv run --locked --group dev python scripts/inventory report
    uv run --locked --group dev python scripts/inventory new-finding --title T --kind K --subsystem S --how H
    uv run --locked --group dev python scripts/inventory add-campaign FILE

The inventory (formats in findings/README.md and coverage/README.md):

* findings/F-NNNN.md: one suspected bug of Pacemaker, a JSON metadata block followed by
  Markdown;
* coverage/<area>.json: the scope of an area: its targets with their goals, the faults the
  area's models and tests consider, and what is out of scope;
* coverage/faults.json: the vocabulary of faults, shared by models and the test bed;
* coverage/campaigns/C-NNNN.json: one run that was made (a differential test, an exhaustive
  exploration, a trace validation or test-bed runs judged by external checks), with its
  parameters and results;
* markers in the Markdown files that state values of campaigns (scripts/inventory/markdown.py).

Findings that must not be public yet are kept in the same format outside the tree, by
default in `pcmk-private-findings/` inside the git directory (`--private DIR`); `check` and
`report` read them too, and identifiers are shared. The check lists the library's Lean
declarations with CheckEnv.lean, so it needs `lake build` first.

Exit status of `check`: 0 when the inventory is consistent, 1 when it is not, 2 on a usage
error.
"""

from __future__ import annotations

import argparse
import datetime
import json
import sys
from collections.abc import Callable
from pathlib import Path

from scripts.inventory.checks import check
from scripts.inventory.records import default_private_dir, dump, load, read_text, write_finding
from scripts.inventory.report import report
from scripts.inventory.schema import choices, is_id

DEFAULT_ROOT = Path(__file__).resolve().parents[2]

FINDING_BODY = """
## Summary

{title}

## Evidence

## Reproduction

## Upstream
"""


def next_id(prefix: str, existing: list[str]) -> str:
    """The id after the highest of `existing` (ids of the right form, as loading ensures)."""
    return f"{prefix}-{max((int(i[2:]) for i in existing), default=0) + 1:04d}"


def new_finding(root: Path, private: Path | None, args: argparse.Namespace) -> Path:
    # numbered from the file names, in the tree and in the private directory, whether or not
    # their metadata can be read
    dirs = [d for d in (root / "findings", private) if d is not None and d.is_dir()]
    fid = next_id("F", [p.stem for d in dirs for p in d.iterdir() if is_id("F", p.stem)])
    meta = {
        "id": fid, "title": args.title, "status": "suspected", "kind": args.kind,
        "subsystem": args.subsystem, "upstream": [],
        "discovered": {"date": datetime.date.today().isoformat(), "how": args.how},
        "evidence": [], "upstream_main": None, "report": None, "fork_issue": None,
    }
    dest = private if args.private_finding else root / "findings"
    if dest is None:
        raise SystemExit("inventory: no private directory (not in a git repository?)")
    dest.mkdir(parents=True, exist_ok=True)
    path = dest / f"{fid}.md"
    write_finding(path, meta, FINDING_BODY.format(title=args.title))
    return path


def add_campaign(root: Path, private: Path | None, source: Path,
                 lean_names: Callable[[], dict[str, str]] | None = None) -> tuple[Path | None, list[str]]:
    """Number the campaign in `source`, store it, and keep it only if the inventory is then
    consistent."""
    text, error = read_text(source)
    try:
        data = json.loads(text) if text is not None else None
    except json.JSONDecodeError as e:
        error, data = f"not valid JSON: {e}", None
    if not isinstance(data, dict):
        return None, [f"{source}: {error or 'must be a JSON object'}"]
    before = check(root, private, lean_names).errors
    if before:
        return None, ["the inventory has problems already; fix them first", *before]
    cid = next_id("C", list(load(root, private).campaigns))
    dest = root / "coverage" / "campaigns" / f"{cid}.json"
    dest.parent.mkdir(parents=True, exist_ok=True)
    dest.write_text(dump({"id": cid, **{k: v for k, v in data.items() if k != "id"}}), encoding="utf-8")
    errors = ["internal error"]
    try:
        errors = check(root, private, lean_names).errors
    finally:
        if errors:
            dest.unlink()
    return (None, errors) if errors else (dest, [])


def main(argv: list[str] | None = None) -> int:
    ap = argparse.ArgumentParser(prog="inventory", description=(__doc__ or "").splitlines()[0])
    ap.add_argument("--root", type=Path, default=DEFAULT_ROOT, help=argparse.SUPPRESS)
    ap.add_argument("--private", type=Path, help="directory of findings kept out of the tree")
    sub = ap.add_subparsers(dest="cmd", required=True)
    sub.add_parser("check", help="check the inventory")
    sub.add_parser("report", help="print the findings and the coverage")
    nf = sub.add_parser("new-finding", help="create a finding from the template")
    nf.add_argument("--title", required=True)
    nf.add_argument("--kind", required=True, choices=choices("finding", "kind"))
    nf.add_argument("--subsystem", required=True)
    nf.add_argument("--how", required=True, choices=choices("finding", "discovered", "how"))
    nf.add_argument("--private-finding", action="store_true", help="create it in the private directory")
    ac = sub.add_parser("add-campaign", help="number and store a campaign record")
    ac.add_argument("file", type=Path)
    args = ap.parse_args(argv)

    root = args.root.resolve()
    private = args.private if args.private else default_private_dir(root)
    if args.cmd in ("check", "report"):
        inv = check(root, private)
        for e in inv.errors:
            print(f"inventory: {e}", file=sys.stderr)
        if inv.errors:
            print(f"inventory: FAILED ({len(inv.errors)} problems)", file=sys.stderr)
            return 1
        if args.cmd == "report":
            print(report(inv))
        else:
            print(f"inventory: OK ({len(inv.findings)} findings, {len(inv.areas)} areas, "
                  f"{len(inv.campaigns)} campaigns)")
        return 0
    if args.cmd == "new-finding":
        print(new_finding(root, private, args))
        return 0
    path, errors = add_campaign(root, private, args.file)
    for e in errors:
        print(f"inventory: {e}", file=sys.stderr)
    if path is None:
        return 1
    print(path.relative_to(root))
    return 0
