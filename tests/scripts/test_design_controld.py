# SPDX-License-Identifier: GPL-2.0-or-later
"""The table of the controllers' design properties (PcmkVerif.Model.Controld.Design.designTable)
against upstream's, read from the syntax tree of the C code, against that of the CIB, and against
that of the check of the logs (testbed/design_controld.py)."""

from __future__ import annotations

import shutil
import unittest

from testbed import design_cib, design_controld
from tests.scripts.fsa import CONTROLD, Table, Upstream, lean_table, nodes, text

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


@unittest.skipUnless(CONTROLD.is_dir() and shutil.which("lake"), "needs the submodule and lake")
class TableTest(unittest.TestCase):
    upstream: Upstream
    table: Table

    @classmethod
    def setUpClass(cls) -> None:
        cls.upstream = Upstream()
        cls.table = lean_table("ControldDesignTable.lean")

    def test_upstream(self) -> None:
        self.assertEqual(len(self.table), len(self.upstream.states) * len(INPUTS))
        self.assertEqual(self.table, self.upstream.table(INPUTS, ACTIONS))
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
