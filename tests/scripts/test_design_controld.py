# SPDX-License-Identifier: GPL-2.0-or-later
"""The table of the controllers' design properties (PcmkVerif.Model.Controld.Design.designTable)
against upstream's, read from the syntax tree of the C code, against that of the CIB, and against
that of the check of the logs (testbed/design_controld.py)."""

from __future__ import annotations

import re
import shutil
import subprocess
import unittest
from collections.abc import Iterator
from pathlib import Path

import tree_sitter_c
from tree_sitter import Language, Node, Parser

from testbed import design_cib, design_controld

ROOT = Path(__file__).resolve().parents[2]
CONTROLD = ROOT / "upstream/pacemaker/daemons/controld"

# the actions that the table has, and their names in it
ACTIONS = {
    "A_DC_TIMER_STOP": "dcTimerStop", "A_DC_TIMER_START": "dcTimerStart", "A_RECOVER": "recover",
    "A_CL_JOIN_RESULT": "answerVerdict", "A_CL_JOIN_REQUEST": "answerOffer", "A_CL_JOIN_QUERY": "query",
    "A_CL_JOIN_ANNOUNCE": "announce", "A_ELECTION_VOTE": "vote", "A_ELECTION_START": "voteLate",
    "A_DC_TAKEOVER": "takeOver", "A_DC_RELEASE": "release", "A_DC_RELEASED": "released",
    "A_DC_JOIN_OFFER_ALL": "offerAll", "A_DC_JOIN_OFFER_ONE": "offerOne",
    "A_DC_JOIN_PROCESS_REQ": "takeRequest", "A_DC_JOIN_PROCESS_ACK": "takeConfirmation",
    "A_DC_JOIN_FINALIZE": "finalize", "A_DC_JOIN_FINAL": "recordDc"}
INPUTS = ["I_NODE_JOIN", "I_JOIN_OFFER", "I_JOIN_REQUEST", "I_JOIN_RESULT", "I_ELECTION", "I_ELECTION_DC",
          "I_DC_TIMEOUT", "I_NOT_DC", "I_PENDING", "I_RELEASE_DC", "I_RELEASE_SUCCESS", "I_INTEGRATED",
          "I_FINALIZED", "I_ERROR", "I_FAIL"]
# those that the module's documentation names as left out although they matter to the table
NEVER_RAISED = {"I_RESTART", "I_RECOVERED", "I_RELEASE_FAIL", "I_CIB_UPDATE", "I_HALT"}
# the actions of those inputs that the table leaves out: logs, the exit, and the other subsystems
OTHER_ACTIONS = {"A_NOTHING", "A_LOG", "A_WARN", "A_ERROR", "A_EXIT_1", "A_PE_START", "A_PE_STOP", "A_PE_INVOKE",
                 "A_TE_START", "A_TE_STOP", "A_TE_HALT", "A_TE_CANCEL", "A_LRM_CONNECT", "A_LRM_DISCONNECT"}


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

    def table(self) -> dict[tuple[str, str], tuple[str, list[str]]]:
        next_states, actions = self.rows("fsa_next_states"), self.rows("fsa_actions")
        out = {}
        for i in INPUTS:
            row = self.inputs.index(i)
            assert len(next_states[row]) == len(actions[row]) == len(self.states)
            for s, to, cell in zip(self.states, next_states[row], actions[row], strict=True):
                done = {a for w in words(cell) for a in self.groups.get(w, [w])}
                self.dropped |= done - set(ACTIONS)
                out[s, i] = (to, [ACTIONS[a] for a in self.order if a in done and a in ACTIONS])
        return out


def upper(prefix: str, name: str) -> str:
    return prefix + re.sub(r"(?<!^)([A-Z])", r"_\1", name).upper()


@unittest.skipUnless(CONTROLD.is_dir() and shutil.which("lake"), "needs the submodule and lake")
class TableTest(unittest.TestCase):
    upstream: Upstream
    table: dict[tuple[str, str], tuple[str, list[str]]]

    @classmethod
    def setUpClass(cls) -> None:
        cls.upstream = Upstream()
        for command in (["build", "PcmkVerif"], ["env", "lean", "tests/lean/ControldDesignTable.lean"]):
            run = subprocess.run(["lake", *command], cwd=ROOT, capture_output=True, text=True)
            assert run.returncode == 0, run.stdout + run.stderr
        cls.table = {}
        for line in run.stdout.splitlines():
            s, i, to, *actions = line.split()
            cls.table[upper("S_", s), upper("I_", i)] = (upper("S_", to), actions)

    def test_upstream(self) -> None:
        self.assertEqual(len(self.table), len(self.upstream.states) * len(INPUTS))
        self.assertEqual(self.table, self.upstream.table())
        self.assertEqual(self.upstream.dropped, OTHER_ACTIONS)

    def test_every_action_has_its_place(self) -> None:
        for a in ACTIONS:
            self.assertEqual(self.upstream.order.count(a), 1, a)

    def test_every_action_of_the_table_occurs(self) -> None:
        self.assertEqual({a for _, done in self.table.values() for a in done}, set(ACTIONS.values()))

    def test_the_table_of_the_cib(self) -> None:
        """The two tables agree where they overlap."""
        names = {"offerAll": "offerAll", "offerOne": "offerOne", "takeRequest": "processRequest",
                 "finalize": "finalize"}
        for key, expected in design_cib.TABLE.items():
            to, done = self.table[key]
            self.assertEqual((to, [names[a] for a in done if a in names] or ["none"]),
                             (expected[0], [expected[1]]), key)

    def test_the_table_of_the_log_check(self) -> None:
        self.assertEqual({k: (to, frozenset(done)) for k, (to, done) in self.table.items()}, design_controld.TABLE)

    def test_the_inputs_left_out(self) -> None:
        """Nothing raises those that the module calls never raised: outside of the table and of the
        function that names the inputs, no code of the controller mentions them."""
        for path in sorted(CONTROLD.glob("*.c")):
            if path.name == "controld_matrix.c":
                continue
            stack, used = [next(nodes(path.read_bytes()))], set()
            while stack:
                n = stack.pop()
                if n.type == "function_definition" and "fsa_input2string(" in text(n.child_by_field_name("declarator")):
                    continue
                if n.type == "identifier":
                    used.add(text(n))
                stack.extend(n.children)
            self.assertEqual(used & NEVER_RAISED, set(), path.name)


if __name__ == "__main__":
    unittest.main()
