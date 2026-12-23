# SPDX-License-Identifier: GPL-2.0-or-later
"""What the records point at: Lean declarations, functions of the pinned upstream source,
corpus lines, files and commits of the repository.

The Lean declarations are those CheckEnv.lean lists from the compiled library. The C
functions come from tree-sitter's syntax tree of the upstream file: a function counts as
defined where the tree has a `function_definition` of that name, over its lines.
"""

from __future__ import annotations

import subprocess
from collections.abc import Callable
from functools import cache
from pathlib import Path
from typing import Any

import tree_sitter_c
from tree_sitter import Language, Node, Parser

UPSTREAM = Path("upstream") / "pacemaker"
LEAN_NAMES = ["lake", "env", "lean", "--run", "scripts/lean/CheckEnv.lean", "--names"]


def lean_names_of(root: Path) -> dict[str, str]:
    """The declarations written in the library and their kinds (`theorem`, `def`, ...), from
    CheckEnv.lean (after `lake build`)."""
    try:
        out = subprocess.run(LEAN_NAMES, cwd=root, capture_output=True, text=True)
    except OSError as e:
        raise LookupError(f"cannot run lake: {e}") from e
    if out.returncode != 0:
        raise LookupError(f"CheckEnv.lean --names failed: {out.stderr.strip()}")
    names: dict[str, str] = {}
    for line in out.stdout.splitlines():
        kind, _, name = line.partition(" ")
        if not name:
            raise LookupError(f"CheckEnv.lean --names printed {line!r}, not `<kind> <name>`")
        names[name] = kind
    return names


@cache
def _parser() -> Parser:
    return Parser(Language(tree_sitter_c.language()))


def _declared_name(node: Node) -> str | None:
    """The name a function definition defines: the identifier at the end of its chain of
    declarators (pointer, function, parenthesized: `void (*f(int))(int)` defines f)."""
    d = node.child_by_field_name("declarator")
    while d is not None and d.type != "identifier":
        d = d.child_by_field_name("declarator") or (d.named_children[0] if d.named_children else None)
    return d.text.decode() if d is not None and d.text else None


def c_functions(source: bytes) -> dict[str, list[tuple[int, int]]]:
    """Function name -> the line ranges (from 1, inclusive) of its definitions."""
    out: dict[str, list[tuple[int, int]]] = {}
    stack = [_parser().parse(source).root_node]
    while stack:
        node = stack.pop()
        if node.type == "function_definition":
            name = _declared_name(node)
            if name:
                out.setdefault(name, []).append((node.start_point[0] + 1, node.end_point[0] + 1))
        else:
            stack.extend(reversed(node.children))  # in source order
    return out


class Refs:
    def __init__(self, root: Path, lean_names: Callable[[], dict[str, str]] | None = None) -> None:
        self.root = root
        self._lean_names = lean_names or (lambda: lean_names_of(root))
        self._lean: dict[str, str] | None = None
        self.lean_error: str | None = None
        self._files: dict[str, tuple[list[str], dict[str, list[tuple[int, int]]]] | None] = {}

    def lean_kind(self, name: str) -> str | None:
        """The kind of the library's declaration `name` (`theorem`, `def`, ...), "" when the
        library has no such declaration, None when the names cannot be listed."""
        if self._lean is None and self.lean_error is None:
            try:
                self._lean = self._lean_names()
            except LookupError as e:
                self.lean_error = str(e)
        return None if self._lean is None else self._lean.get(name, "")

    def lean_under(self, prefix: str) -> list[str] | None:
        """The library's definitions whose names start with `prefix`; None when the names cannot be
        listed, which `lean_error` tells."""
        if self.lean_kind(prefix) is None:
            return None
        return [n for n, kind in (self._lean or {}).items() if n.startswith(prefix) and kind == "def"]

    def _upstream(self, rel: str) -> tuple[list[str], dict[str, list[tuple[int, int]]]] | None:
        if rel not in self._files:
            path = self.repo_file(str(UPSTREAM / rel)) if rel else None
            if path is None:
                self._files[rel] = None
            else:
                data = path.read_bytes()
                self._files[rel] = (data.decode("utf-8", "replace").splitlines(), c_functions(data))
        return self._files[rel]

    def upstream_ref_error(self, ref: dict[str, Any]) -> str | None:
        """{"path", "function"}: the function is defined in that file of upstream/pacemaker."""
        src = self._upstream(ref["path"])
        if src is None:
            return f"upstream file {ref['path']} not found in {UPSTREAM}"
        if ref["function"] not in src[1]:
            return f"no definition of {ref['function']} in upstream {ref['path']}"
        return None

    def upstream_lines_error(self, e: dict[str, Any]) -> str | None:
        """{"path", "function", "lines": [first, last], "excerpt"}: lines of the function's
        definition that contain the excerpt."""
        error = self.upstream_ref_error(e)
        if error:
            return error
        src = self._upstream(e["path"])
        assert src is not None  # upstream_ref_error found it
        lines, functions = src
        first, last = e["lines"]
        if not first <= last <= len(lines):
            return f"lines {e['lines']} are not lines of the file (it has {len(lines)})"
        if not any(start <= last and first <= end for start, end in functions[e["function"]]):
            return f"lines {e['lines']} are outside the definition of {e['function']}"
        if not any(e["excerpt"].strip() in line for line in lines[first - 1:last]):
            return f"the excerpt is not in lines {e['lines']}"
        return None

    def repo_file(self, rel: str, under: str = "") -> Path | None:
        """A file of the repository by its relative path, without leaving the tree."""
        parts = Path(rel).parts
        if not rel or Path(rel).is_absolute() or ".." in parts or not rel.startswith(under):
            return None
        path = self.root / rel
        return path if path.is_file() else None

    def corpus_line(self, rel: str, line: int) -> bool:
        """Whether line `line` (from 1) of a file under difftest/corpus/ is not blank."""
        path = self.repo_file(rel, "difftest/corpus/")
        if path is None:
            return False
        lines = path.read_text(encoding="utf-8", errors="replace").splitlines()
        return line <= len(lines) and bool(lines[line - 1].strip())


class Commits:
    """Whether a commit is in the history of HEAD, where git can tell (not in a shallow clone)."""

    def __init__(self, root: Path) -> None:
        self.root = root
        self.usable = self._git("rev-parse", "--is-shallow-repository") == "false"

    def _git(self, *args: str) -> str | None:
        try:
            r = subprocess.run(["git", *args], cwd=self.root, capture_output=True, text=True)
        except OSError:
            return None
        return r.stdout.strip() if r.returncode == 0 else None

    def error(self, sha: str) -> str | None:
        if not self.usable:
            return None
        if self._git("cat-file", "-e", sha + "^{commit}") is None:
            return f"commit {sha} is not in the repository"
        if self._git("merge-base", "--is-ancestor", sha, "HEAD") is None:
            return f"commit {sha} is not in the history of HEAD"
        return None
