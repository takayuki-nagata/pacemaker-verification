-- SPDX-License-Identifier: GPL-2.0-or-later
-- Prints the table of the design properties of the CIB (PcmkVerif.Model.Cib.Design.designTable),
-- one line `state input next action` per pair, for tests/scripts/test_design_cib.py to compare with
-- upstream's table and with testbed/design_cib.py.
import PcmkVerif.Model.Cib.Design

open PcmkVerif.Model.Cib.Design

def shown {α : Type} [Repr α] (a : α) : String :=
  ((toString (repr a)).splitOn ".").getLast!

#eval show IO Unit from do
  for s in [FsaState.idle, .election, .integration, .finalizeJoin, .notDc, .policyEngine, .releaseDc,
      .pending, .transitionEngine, .recovery] do
    for i in [Input.nodeJoin, .joinRequest, .election, .electionDc, .integrated, .finalized,
        .releaseDc] do
      let (t, a) := designTable s i
      IO.println s!"{shown s} {shown i} {shown t} {shown a}"
