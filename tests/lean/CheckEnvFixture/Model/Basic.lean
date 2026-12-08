-- SPDX-License-Identifier: GPL-2.0-or-later
-- A fixture of tests/scripts/test_check_env.py: scripts/lean/CheckEnv.lean must report the
-- violations marked BAD here and nothing else. Not part of the library PcmkVerif.

namespace CheckEnvFixture.Model

/-- The release.

upstream: none (the release tag itself) -/
def upstreamTag : String := "Pacemaker-2.1.11"

/-- Correct: the file exists and contains the name.

upstream: include/crm/common/scores.h:PCMK_SCORE_INFINITY @ Pacemaker-2.1.11 -/
def goodPath : Int := 1000000

/-- Correct: from the C library.

upstream: C library `LLONG_MAX` -/
def goodLibrary : Int := 2 ^ 63 - 1

/-- Correct, and the derived instances need no line.

upstream: lib/common/scores.c:pcmk__add_scores @ Pacemaker-2.1.11 -/
inductive GoodType where
  | a
  | b
  deriving Repr, DecidableEq

end CheckEnvFixture.Model
