# SPDX-License-Identifier: GPL-2.0-or-later
"""For the tests of the design properties' tables: the table of the controller's state machine
(state and input to the next state and the actions), read from the syntax tree of upstream's C code
and from what a Lean file of tests/lean/ prints."""

from __future__ import annotations

import re
import subprocess
from collections.abc import Iterable, Iterator, Mapping
from pathlib import Path

import tree_sitter_c
from tree_sitter import Language, Node, Parser

ROOT = Path(__file__).resolve().parents[2]
CONTROLD = ROOT / "upstream/pacemaker/daemons/controld"

# (state, input) -> (next state, actions in the order in which they are done)
Table = dict[tuple[str, str], tuple[str, list[str]]]


def nodes(source: bytes) -> Iterator[Node]:
    stack = [Parser(Language(tree_sitter_c.language())).parse(source).root_node]
    while stack:
        node = stack.pop()
        yield node
        stack.extend(reversed(node.children))  # in source order


def text(node: Node | None) -> str:
    assert node is not None and node.text is not None
    return node.text.decode()


def words(source: str) -> list[str]:
    """The identifiers of a C expression."""
    return [text(n) for n in nodes(f"long long x = {source};".encode()) if n.type == "identifier"][1:]


class Upstream:
    """The tables of the controller's state machine, from the C code."""

    def __init__(self) -> None:
        self.header = (CONTROLD / "controld_fsa.h").read_bytes()
        self.matrix = (CONTROLD / "controld_matrix.c").read_bytes()
        self.states = [s for s in self.enum("crmd_fsa_state") if s != "S_ILLEGAL"]
        self.inputs = self.enum("crmd_fsa_input")
        self.groups = {text(n.child_by_field_name("name")): words(text(n.child_by_field_name("value")))
                       for n in nodes(self.header) if n.type == "preproc_def"
                       and text(n.child_by_field_name("name")).startswith("O_")}
        self.order = self.priorities()
        self.dropped: set[str] = set()

    def enum(self, name: str) -> list[str]:
        for n in nodes(self.header):
            body = n.child_by_field_name("body")
            if n.type == "enum_specifier" and body is not None and text(n.child_by_field_name("name")) == name:
                return [text(e.child_by_field_name("name")) for e in body.named_children
                        if e.type == "enumerator"]
        raise AssertionError(f"no enum {name}")

    def rows(self, array: str) -> list[list[str]]:
        """The cells of a two-dimensional array of controld_matrix.c."""
        for n in nodes(self.matrix):
            if n.type == "init_declarator" and any(
                    text(d) == array for d in nodes(text(n.child_by_field_name("declarator")).encode())
                    if d.type == "identifier"):
                value = n.child_by_field_name("value")
                assert value is not None
                return [[text(c) for c in row.named_children if c.type != "comment"]
                        for row in value.named_children if row.type == "initializer_list"]
        raise AssertionError(f"no array {array}")

    def priorities(self) -> list[str]:
        """The actions in the order in which s_crmd_fsa_actions does them."""
        out: list[str] = []
        for n in nodes((CONTROLD / "controld_fsa.c").read_bytes()):
            if n.type == "function_definition" and "s_crmd_fsa_actions" in text(n.child_by_field_name("declarator")):
                for call in nodes(text(n).encode()):
                    if call.type == "call_expression" and text(call.child_by_field_name("function")) == "do_fsa_action":
                        arguments = call.child_by_field_name("arguments")
                        assert arguments is not None
                        out.append(text(arguments.named_children[1]))
        return out

    def table(self, inputs: Iterable[str], names: Mapping[str, str]) -> Table:
        """The table for `inputs`, with the actions that `names` has, under the names it gives them;
        `dropped` collects the others."""
        assert set(names) <= set(self.order)
        next_states, actions = self.rows("fsa_next_states"), self.rows("fsa_actions")
        out: Table = {}
        for i in inputs:
            row = self.inputs.index(i)
            assert len(next_states[row]) == len(actions[row]) == len(self.states)
            for s, to, cell in zip(self.states, next_states[row], actions[row], strict=True):
                done = {a for w in words(cell) for a in self.groups.get(w, [w])}
                self.dropped |= done - set(names)
                out[s, i] = (to, [names[a] for a in self.order if a in done and a in names])
        return out


def upper(prefix: str, name: str) -> str:
    return prefix + re.sub(r"(?<!^)([A-Z])", r"_\1", name).upper()


def lean_table(name: str) -> Table:
    """The table that tests/lean/`name` prints, a line `state input next action...` per pair."""
    for command in (["build", "PcmkVerif"], ["env", "lean", f"tests/lean/{name}"]):
        run = subprocess.run(["lake", *command], cwd=ROOT, capture_output=True, text=True)
        assert run.returncode == 0, run.stdout + run.stderr
    out: Table = {}
    for line in run.stdout.splitlines():
        s, i, to, *actions = line.split()
        out[upper("S_", s), upper("I_", i)] = (upper("S_", to), actions)
    return out
