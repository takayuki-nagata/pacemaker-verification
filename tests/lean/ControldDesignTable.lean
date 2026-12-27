-- SPDX-License-Identifier: GPL-2.0-or-later
-- Prints the table of the design properties of the controllers
-- (PcmkVerif.Model.Controld.Design.designTable), one line `state input next action...` per pair, for
-- tests/scripts/test_design_controld.py to compare with upstream's.
import PcmkVerif.Model.Controld.Design

open PcmkVerif.Model.Controld.Design

def shown {α : Type} [Repr α] (a : α) : String :=
  ((toString (repr a)).splitOn ".").getLast!

#eval show IO Unit from do
  for s in [State.idle, .election, .integration, .finalizeJoin, .notDc, .policyEngine, .recovery,
      .releaseDc, .starting, .pending, .stopping, .terminate, .transitionEngine, .halt] do
    for i in [Input.nodeJoin, .joinOffer, .joinRequest, .joinResult, .election, .electionDc,
        .dcTimeout, .notDc, .pending, .releaseDc, .releaseSuccess, .integrated, .finalized, .error,
        .fail] do
      let (t, actions) := designTable s i
      IO.println (" ".intercalate ([shown s, shown i, shown t] ++ actions.map shown))
