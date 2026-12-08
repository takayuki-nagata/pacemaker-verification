#!/usr/bin/env python3
# SPDX-License-Identifier: GPL-2.0-or-later
"""Stop a commit early when a staged Lean file holds an obvious `sorry` or `debug.skipKernelTC`.

Run by `.githooks/pre-commit` as `python3 -I scripts/check_lean_hygiene.py --staged`. In the
staged `.lean` files of the library (`PcmkVerif.lean` and `PcmkVerif/`) it rejects
`debug.skipKernelTC` anywhere, and `sorry` or `admit` at the start of a line or after `by`,
`:=`, `=>` or `·`. It reads lines, not Lean: the text after `--` is dropped and everything else
is read as code, so it misses what hides elsewhere, and prose that starts a line with "sorry"
needs rewording. The authoritative checks run on the compiled library:
`scripts/lean/CheckEnv.lean` and `scripts/run_leanchecker.sh` (see AGENTS.md).
"""

from __future__ import annotations

import re
import subprocess
import sys
from pathlib import Path

SKIP_KERNEL_RE = re.compile(r"\bdebug\.skipKernelTC\b")
SORRY_RE = re.compile(r"(?:^|\bby|:=|=>|·)\s*(sorry|admit)(?![\w'?!.])")


def git(root: Path, *args: str) -> bytes:
    return subprocess.run(["git", "-C", str(root), *args], check=True, stdout=subprocess.PIPE).stdout


def is_library_file(path: str) -> bool:
    return path.endswith(".lean") and (path == "PcmkVerif.lean" or path.startswith("PcmkVerif/"))


def staged_files(root: Path) -> list[tuple[str, str]]:
    names = git(root, "diff", "--cached", "--name-only", "-z", "--diff-filter=ACMR").split(b"\0")
    paths = [n.decode() for n in names if n and is_library_file(n.decode())]
    return [(p, git(root, "cat-file", "blob", f":{p}").decode()) for p in paths]


def check(path: str, src: str) -> list[str]:
    problems = []
    for lineno, line in enumerate(src.splitlines(), 1):
        code = line.split("--", 1)[0]
        if SKIP_KERNEL_RE.search(code):
            problems.append(f"{path}:{lineno}: forbidden `debug.skipKernelTC`")
        for m in SORRY_RE.finditer(code):
            problems.append(f"{path}:{lineno}: forbidden `{m.group(1)}`")
    return problems


def main(argv: list[str] | None = None) -> int:
    if (sys.argv[1:] if argv is None else argv) != ["--staged"]:
        print("usage: check_lean_hygiene.py --staged", file=sys.stderr)
        return 2
    root = Path(git(Path.cwd(), "rev-parse", "--show-toplevel").decode().strip())
    files = staged_files(root)
    problems = [p for path, src in files for p in check(path, src)]
    for p in problems:
        print(f"lean-hygiene: {p}", file=sys.stderr)
    if problems:
        print(f"lean-hygiene: FAILED ({len(problems)} problems)", file=sys.stderr)
        return 1
    print(f"lean-hygiene: OK ({len(files)} staged files)")
    return 0


if __name__ == "__main__":
    sys.exit(main())
