#!/usr/bin/env python3
# SPDX-License-Identifier: GPL-2.0-or-later
"""Reject Lean constructs that would weaken what the proofs establish.

Run with `python3 -I scripts/check_lean_hygiene.py [--staged]`. It reads every `.lean` file
of the library (`PcmkVerif.lean` and `PcmkVerif/`), from the work tree or, with `--staged`,
from the index, with comments and string literals removed, and checks:

* forbidden tokens in every layer: `sorry`, `admit`, `axiom`, `native_decide`,
  `implemented_by`, `extern`, `unsafe`, `ofReduceBool`, `trustCompiler`,
  `debug.skipKernelTC`;
* `partial` outside `PcmkVerif/Cli/` (a partial function cannot be reasoned about);
* the import direction: `Spec` imports neither `Model` nor `Proofs` nor `Cli`; `Model`
  imports neither `Proofs` nor `Cli`; nothing imports `Cli`.

`scripts/lean/CheckAxioms.lean` checks the compiled result independently; this script
catches the same mistakes earlier and with a line number.
"""

from __future__ import annotations

import os
import re
import subprocess
import sys
from pathlib import Path

FORBIDDEN = (
    "sorry",
    "admit",
    "axiom",
    "native_decide",
    "implemented_by",
    "extern",
    "unsafe",
    "ofReduceBool",
    "trustCompiler",
)
FORBIDDEN_RE = re.compile(r"(?<![\w.'])(" + "|".join(FORBIDDEN) + r")(?![\w'])")
SKIP_KERNEL_RE = re.compile(r"debug\.skipKernelTC")
PARTIAL_RE = re.compile(r"(?<![\w.'])partial(?![\w'])")
IMPORT_RE = re.compile(r"^\s*(?:public\s+)?(?:meta\s+)?import\s+(?:all\s+)?([\w.]+)", re.M)

# layer -> layers it must not import
LAYER_FORBIDDEN_IMPORTS = {
    "Spec": ("Model", "Proofs", "Cli"),
    "Model": ("Proofs", "Cli"),
    "Proofs": ("Cli",),
    "Root": ("Cli",),
}


def strip_comments_and_strings(src: str) -> str:
    """Blank out comments (nested `/- -/`, `--`) and string/char literals, keeping newlines."""
    out = []
    i, n, depth = 0, len(src), 0
    while i < n:
        c = src[i]
        two = src[i : i + 2]
        if depth:
            if two == "/-":
                depth += 1
                out.append("  ")
                i += 2
            elif two == "-/":
                depth -= 1
                out.append("  ")
                i += 2
            else:
                out.append("\n" if c == "\n" else " ")
                i += 1
        elif two == "/-":
            depth = 1
            out.append("  ")
            i += 2
        elif two == "--":
            while i < n and src[i] != "\n":
                out.append(" ")
                i += 1
        elif c == '"':
            out.append(" ")
            i += 1
            while i < n and src[i] != '"':
                if src[i] == "\\":
                    out.append(" ")
                    i += 1
                out.append("\n" if i < n and src[i] == "\n" else " ")
                i += 1
            out.append(" ")
            i += 1
        else:
            out.append(c)
            i += 1
    return "".join(out)


def layer_of(path: str) -> str:
    parts = path.split("/")
    if len(parts) >= 2 and parts[0] == "PcmkVerif":
        return parts[1]
    return "Root"


def git(*args: str) -> bytes:
    return subprocess.run(["git", *args], check=True, stdout=subprocess.PIPE).stdout


def lean_files(staged: bool) -> list[tuple[str, str]]:
    if staged:
        names = git("diff", "--cached", "--name-only", "-z", "--diff-filter=ACM").split(b"\0")
        result = []
        for raw in names:
            path = raw.decode()
            if is_library_file(path):
                result.append((path, git("cat-file", "blob", f":{path}").decode()))
        return result
    names = git("ls-files", "-z", "--cached", "--others", "--exclude-standard").split(b"\0")
    return [
        (p, Path(p).read_text(encoding="utf-8"))
        for p in sorted({r.decode() for r in names})
        if is_library_file(p) and Path(p).is_file()
    ]


def is_library_file(path: str) -> bool:
    return path.endswith(".lean") and (path == "PcmkVerif.lean" or path.startswith("PcmkVerif/"))


def check(path: str, src: str) -> list[str]:
    problems = []
    code = strip_comments_and_strings(src)
    layer = layer_of(path)
    for lineno, line in enumerate(code.splitlines(), 1):
        for m in FORBIDDEN_RE.finditer(line):
            problems.append(f"{path}:{lineno}: forbidden `{m.group(1)}`")
        if SKIP_KERNEL_RE.search(line):
            problems.append(f"{path}:{lineno}: forbidden `debug.skipKernelTC`")
        if layer != "Cli" and PARTIAL_RE.search(line):
            problems.append(f"{path}:{lineno}: `partial` is allowed only under PcmkVerif/Cli/")
    for m in IMPORT_RE.finditer(code):
        mod = m.group(1)
        lineno = code.count("\n", 0, m.start()) + 1
        parts = mod.split(".")
        if len(parts) >= 2 and parts[0] == "PcmkVerif":
            target = parts[1]
            if target in LAYER_FORBIDDEN_IMPORTS.get(layer, ()):
                problems.append(f"{path}:{lineno}: layer {layer} must not import {mod}")
    return problems


def main(argv: list[str] | None = None) -> int:
    if argv is None:
        argv = sys.argv[1:]
    staged = argv == ["--staged"]
    if argv and not staged:
        print("usage: check_lean_hygiene.py [--staged]", file=sys.stderr)
        return 2
    root = git("rev-parse", "--show-toplevel").decode().strip()
    os.chdir(root)
    files = lean_files(staged)
    problems = [p for path, src in files for p in check(path, src)]
    for p in problems:
        print(f"lean-hygiene: {p}", file=sys.stderr)
    if problems:
        print(f"lean-hygiene: FAILED ({len(problems)} problems)", file=sys.stderr)
        return 1
    print(f"lean-hygiene: OK ({len(files)} files)")
    return 0


if __name__ == "__main__":
    sys.exit(main())
