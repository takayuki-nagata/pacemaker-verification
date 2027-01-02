-- SPDX-License-Identifier: GPL-2.0-or-later
import PcmkVerif.Model.Basic
import PcmkVerif.Cli.Request
import PcmkVerif.Cli.Score
import PcmkVerif.Cli.Cib
import PcmkVerif.Cli.Date
import PcmkVerif.Cli.Rule
import PcmkVerif.Cli.Placement
import PcmkVerif.Cli.Explore
import PcmkVerif.Cli.Attrd
import PcmkVerif.Cli.CibExplore
import PcmkVerif.Cli.ControldExplore
import PcmkVerif.Cli.Validate
import PcmkVerif.Cli.AttrdTrace
import PcmkVerif.Cli.CibTrace
import PcmkVerif.Cli.ControldTrace

/-!
# `pcmk-model`

The command line of the model:

    pcmk-model                  answer requests as JSON lines on standard input
                                (`PcmkVerif.Cli.Request`; operations in `PcmkVerif.Cli.Score`,
                                `PcmkVerif.Cli.Date`, `PcmkVerif.Cli.Rule`, `PcmkVerif.Cli.Placement`
                                and `PcmkVerif.Cli.Cib`)
    pcmk-model explore ...      explore a model within bounds (`PcmkVerif.Cli.Explore`;
                                the models: `PcmkVerif.Cli.Attrd`,
                                `PcmkVerif.Cli.CibExplore`,
                                `PcmkVerif.Cli.ControldExplore`)
    pcmk-model validate ...     validate a trace against a model (`PcmkVerif.Cli.Validate`;
                                the traces: `PcmkVerif.Cli.AttrdTrace`,
                                `PcmkVerif.Cli.CibTrace`)
    pcmk-model --version
-/

namespace PcmkVerif.Cli

def version : String := "pcmk-model 0.1.0 (models " ++ PcmkVerif.Model.upstreamTag ++ ")"

/-- The models that `pcmk-model explore` knows. -/
def models : List (String × Explore.Model) := [("attrd", Attrd.model), ("cib", CibExplore.model),
  ("controld", ControldExplore.model)]

/-- The models that `pcmk-model validate` knows. -/
def traceModels : List (String × Validate.Model) := [("attrd", AttrdTrace.model), ("cib", CibTrace.model),
  ("controld", ControldTrace.model)]

/-- The operations of the requests. -/
def runOp (op : String) (input : Lean.Json) : Handler Lean.Json :=
  if op.startsWith "cib_" then cibOp op input
  else if op.startsWith "date_" then dateOp op input
  else if op.startsWith "rule_" then ruleOp op input
  else if op.startsWith "placement_" then placementOp op input
  else scoreOp op input

end PcmkVerif.Cli

def main (args : List String) : IO UInt32 := do
  match args with
  | ["--version"] => IO.println PcmkVerif.Cli.version; return 0
  | [] => PcmkVerif.Cli.loop PcmkVerif.Cli.runOp (← IO.getStdin) (← IO.getStdout); return 0
  | "explore" :: rest => PcmkVerif.Cli.Explore.main PcmkVerif.Cli.models rest
  | "validate" :: rest => PcmkVerif.Cli.Validate.main PcmkVerif.Cli.traceModels rest
  | _ =>
    IO.eprintln "usage: pcmk-model [--version | explore ... | validate ...]  (requests as JSON lines on stdin)"
    return 2
