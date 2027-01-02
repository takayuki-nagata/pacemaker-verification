#!/usr/bin/env python3
# SPDX-License-Identifier: GPL-2.0-or-later
"""Check that the tests keep killing the mutants of the core modules.

After `mutmut run` (configured in pyproject.toml, [tool.mutmut]), run from the top level:

    uv run --locked --group dev python scripts/check_mutants.py

It reads mutmut's results through mutmut's own data classes. Per source file, the score is
the share of mutants that the tests killed (a failing test, a timeout or a type error)
among all its mutants except skipped ones (a mutant no test reaches counts as surviving).
Every mutated file must have a floor in FLOORS, and its score must not fall below it; a
mutant that was never checked fails the check, since the run did not finish. Floors are
set as for scripts/check_coverage.py: measured, rounded down; raise freely, lower only for
a reason given in the commit.

mutmut is too heavy for the machine the other checks run on (AGENTS.md, "Checks"): run it
in the oracle image on the remote CI host, with limits on memory and processors.
Exit status: 0 when every file keeps its floor, 1 when not, 2 when there are no results.
"""

from __future__ import annotations

import argparse
import sys
from collections.abc import Iterable
from pathlib import Path

if __package__ in (None, ""):  # run as a file: import from the top level
    sys.path.insert(0, str(Path(__file__).resolve().parents[1]))

# measured on 2026-12-13 (3,512 mutants, about 28 minutes on 2 CPUs), rounded down, with the two
# mutants that timed out (of difftest/scores.py) not counted as killed; testbed/logcat.py measured
# on 2026-12-17 (99 of 108 killed; the 9 left give the same result: other defaults of `func` and
# `loc`, other splits of a path that give the same last part, and `partition` for `rpartition`,
# the same as long as no listed file name holds ":"); testbed/reduce_*.py and testbed/validate.py
# measured on 2026-12-26 (all 15 files: 10,404 mutants, 86 minutes on 2 CPUs), and
# testbed/reduce_common.py on 2026-12-29 (98 of 102; the 4 left change a help text). Most mutants left
# there change the text of a help or an error, the encoding or layout of a file, a default for a
# field that every event has, or a first value that is replaced before it is read, or give the
# same result (`strict=` of lists of one length, another number for "never"); a few differ only
# for two events in the same millisecond or nanosecond. The reducers were measured again on
# 2026-12-30, when testbed/reduce_group.py (817 of 877) was taken out of testbed/reduce_attrd.py
# and testbed/reduce_cib.py, and testbed/reduce_controld.py (1,063 of 1,147) was added; of those
# left there, many change what a field holds before the start of the process sets it.
# difftest/dates.py was measured on 2027-01-01 (438 of 442), difftest/rules.py on 2027-01-02 (1,457 of
# 1,474, in two runs; most of those left change which random numbers are drawn, a name that stands for every
# other value, or `strict=` of lists of one length), and difftest/placement.py on the same day (2,650
# of 2,665; of the 15 left, 11 change an ID that nothing reads, a default that no request needs or the
# text of an error, and tests for the other 4 were added afterwards)
FLOORS: dict[str, int] = {
    "difftest/cib.py": 100,
    "difftest/dates.py": 99,
    "difftest/driver.py": 95,
    "difftest/placement.py": 99,
    "difftest/rules.py": 97,
    "difftest/scores.py": 96,
    "scripts/inventory/checks.py": 95,
    "scripts/inventory/cli.py": 83,
    "scripts/inventory/markdown.py": 89,
    "scripts/inventory/records.py": 85,
    "scripts/inventory/refs.py": 88,
    "scripts/inventory/report.py": 95,
    "scripts/inventory/schema.py": 97,
    "testbed/checks.py": 94,
    "testbed/logcat.py": 91,
    "testbed/reduce_attrd.py": 97,
    "testbed/reduce_cib.py": 95,
    "testbed/reduce_common.py": 96,
    "testbed/reduce_controld.py": 92,
    "testbed/reduce_group.py": 93,
    "testbed/validate.py": 85,
}

KILLED = frozenset({"killed", "timeout", "caught by type check"})
UNTESTED = frozenset({"skipped"})
UNFINISHED = frozenset({"not checked", "check was interrupted by user"})


def score(statuses: Iterable[str]) -> tuple[int, int, int]:
    """(killed, tested, unfinished) among the statuses of one file's mutants."""
    killed = tested = unfinished = 0
    for s in statuses:
        if s in UNFINISHED:
            unfinished += 1
        elif s not in UNTESTED:
            tested += 1
            killed += s in KILLED
    return killed, tested, unfinished


def check(results: dict[str, list[str]], floors: dict[str, int]) -> list[str]:
    """Problems of the results (source file -> statuses of its mutants) against the floors."""
    problems = []
    for path, statuses in sorted(results.items()):
        killed, tested, unfinished = score(statuses)
        if unfinished:
            problems.append(f"{path}: {unfinished} mutants were not checked; the run did not finish")
        if path not in floors:
            problems.append(f"{path}: {killed}/{tested} killed, but has no floor in FLOORS")
        elif tested and 100 * killed / tested < floors[path]:
            problems.append(f"{path}: {100 * killed / tested:.1f}% killed ({killed}/{tested}) "
                            f"is below its floor of {floors[path]}%")
    for path in sorted(set(floors) - set(results)):
        problems.append(f"{path}: has a floor but no mutants")
    return problems


def collect() -> dict[str, list[str]]:
    """Source file -> the statuses of its mutants, from mutmut's results in ./mutants."""
    from mutmut.mutation.data import SourceFileMutationData
    from mutmut.stats import status_by_exit_code
    from mutmut.utils.file_utils import walk_mutatable_files

    results = {}
    for path in walk_mutatable_files():
        data = SourceFileMutationData(path=path)
        data.load()
        if data.exit_code_by_key:
            results[str(path)] = [status_by_exit_code[c] for c in data.exit_code_by_key.values()]
    return results


def main(argv: list[str] | None = None) -> int:
    ap = argparse.ArgumentParser(description=(__doc__ or "").splitlines()[0])
    ap.parse_args(argv)
    try:
        results = collect()
    except FileNotFoundError as e:  # mutmut found no configuration: not at the top level
        print(f"check-mutants: {e}", file=sys.stderr)
        return 2
    if not results:
        print("check-mutants: no results; run `mutmut run` first", file=sys.stderr)
        return 2
    for path, statuses in sorted(results.items()):
        killed, tested, _ = score(statuses)
        print(f"check-mutants: {path}: {killed}/{tested} killed")
    problems = check(results, FLOORS)
    for p in problems:
        print(f"check-mutants: {p}", file=sys.stderr)
    if problems:
        print(f"check-mutants: FAILED ({len(problems)} problems)", file=sys.stderr)
        return 1
    print(f"check-mutants: OK ({len(results)} files at or above their floors)")
    return 0


if __name__ == "__main__":
    sys.exit(main())
