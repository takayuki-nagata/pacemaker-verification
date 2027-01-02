#!/usr/bin/env python3
# SPDX-License-Identifier: GPL-2.0-or-later
"""Check that the tests keep covering what they covered.

Run by scripts/check_tests.sh as `python3 -I scripts/check_coverage.py <coverage.json>`, on
the report of `coverage json`. Every measured file must have a floor in FLOORS, and its
coverage (statements and branches together, in percent) must not fall below it; files
without statements are left out. A floor is the coverage measured when it was set, rounded
down: raise it when the tests cover more, and lower it only for a reason given in the
commit (code that moved or was removed, not tests that were dropped). A floor without a
measured file fails too, so that the table follows renames.
"""

from __future__ import annotations

import json
import sys
from pathlib import Path

FLOORS = {
    "difftest/cib.py": 100,
    "difftest/dates.py": 100,
    "difftest/driver.py": 100,
    "difftest/placement.py": 100,
    "difftest/rules.py": 100,
    "difftest/run.py": 25,  # the command line around subprocesses; driver.py is the logic
    "difftest/scores.py": 96,
    "explore/run.py": 95,
    "scripts/check_coverage.py": 94,
    "scripts/check_lean_hygiene.py": 96,
    "scripts/check_mutants.py": 96,
    "scripts/check_public_safety.py": 88,
    "scripts/fork_issue.py": 94,  # running gh itself is not tested (no network)
    "scripts/guard.py": 96,
    "scripts/inventory/__init__.py": 100,
    "scripts/inventory/checks.py": 100,
    "scripts/inventory/cli.py": 100,
    "scripts/inventory/markdown.py": 95,
    "scripts/inventory/records.py": 96,
    "scripts/inventory/refs.py": 96,
    "scripts/inventory/report.py": 100,
    "scripts/inventory/schema.py": 100,
    "scripts/spacetime.py": 97,
    "testbed/checks.py": 99,
    "testbed/design_cib.py": 98,
    "testbed/design_controld.py": 97,
    "testbed/design_controld_clients.py": 97,
    "testbed/design_controld_fencing.py": 97,
    "testbed/design_controld_join.py": 97,
    "testbed/design_controld_orders.py": 97,
    "testbed/expect_cib.py": 97,
    "testbed/logcat.py": 100,
    "testbed/mutate.py": 97,
    "testbed/perturb.py": 97,
    "testbed/probe.py": 100,
    "testbed/reduce_attrd.py": 99,
    "testbed/reduce_cib.py": 99,
    "testbed/reduce_common.py": 100,
    "testbed/reduce_controld.py": 98,
    "testbed/reduce_group.py": 99,
    "testbed/trace.py": 87,
    "testbed/unread.py": 100,
    "testbed/validate.py": 97,
    "testbed/workload.py": 91,
}


def check(report: dict[str, object], floors: dict[str, int]) -> list[str]:
    files = report.get("files")
    if not isinstance(files, dict):
        return ["the report has no files"]
    measured: dict[str, float] = {}
    for name, data in files.items():
        summary = data.get("summary") if isinstance(data, dict) else None
        if not isinstance(summary, dict) or not isinstance(summary.get("percent_covered"), (int, float)):
            return [f"{name}: no percent_covered in the report"]
        if summary.get("num_statements") == 0:  # an empty file, such as a package's __init__
            continue
        measured[Path(name).as_posix()] = float(summary["percent_covered"])
    problems = []
    for name, pct in sorted(measured.items()):
        if name not in floors:
            problems.append(f"{name}: measured {pct:.1f}%, but has no floor in FLOORS")
        elif pct < floors[name]:
            problems.append(f"{name}: {pct:.1f}% is below its floor of {floors[name]}%")
    problems += [f"{name}: has a floor but was not measured" for name in sorted(set(floors) - set(measured))]
    return problems


def main(argv: list[str] | None = None) -> int:
    if argv is None:
        argv = sys.argv[1:]
    if len(argv) != 1:
        print("usage: check_coverage.py <coverage.json>", file=sys.stderr)
        return 2
    try:
        report = json.loads(Path(argv[0]).read_text(encoding="utf-8"))
    except (OSError, ValueError) as e:
        print(f"coverage: cannot read {argv[0]}: {e}", file=sys.stderr)
        return 1
    problems = check(report if isinstance(report, dict) else {}, FLOORS)
    for p in problems:
        print(f"coverage: {p}", file=sys.stderr)
    if problems:
        print(f"coverage: FAILED ({len(problems)} problems)", file=sys.stderr)
        return 1
    print(f"coverage: OK ({len(report['files'])} files at or above their floors)")
    return 0


if __name__ == "__main__":
    sys.exit(main())
