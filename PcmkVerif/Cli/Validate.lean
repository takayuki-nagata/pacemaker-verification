-- SPDX-License-Identifier: GPL-2.0-or-later
import Lean.Data.Json
import PcmkVerif.Model.Validate

/-!
# `pcmk-model validate`

    pcmk-model validate --model M [--max-configs N] [--check-guide N]  < trace.json

checks whether the trace on standard input (a JSON object, whose form the model defines: for
attrd, `PcmkVerif.Cli.AttrdTrace`; for cib, `PcmkVerif.Cli.CibTrace`) is made by a run of the model `M`, and prints one JSON
object:

    {"model": M, "max_configs": N,
     "result": "accepted" | "rejected" | "inconclusive" | "replay-refused",
     "configs": n, "observations": n, "consumed": n, ...}

An accepted trace comes with its witness (`"witness"`, the moves) and the run it replays
(`"events"`); it is reported only after `checkWitness` replayed the witness (whose soundness
is proved in `PcmkVerif.Proofs.Validate`). `"transitions"` counts the transitions of each kind
in the witness, 0 included (`{"deliver": 12, "crash": 0, ...}`): what this run exercised of the
model, as the search explains it (another witness may take others). Each event of `"events"` has
`"at"`, how far each sequence of the trace is consumed after it. `"properties"` judges the model's
properties, those that `pcmk-model explore` checks, on that run (`Validator.judge`):

    {"agreement": {"checked": n, "violated": n, "first": null | {"move": i, "at": [...]}}, ...}

to how many of its states and steps each applies, how many violate it, and after how many moves
and observations the first of these comes. With `--check-guide N` a witness also comes with the
kinds of events for which the search's guide and the model disagree at every `N`-th configuration
of its run, one entry for each (`"guide_gaps"`, empty unless the validator has a bug;
`Validator.guideGapsAlong`): this takes seconds for each configuration where a trace has many
requests. A rejected trace (no run consumes it) and an
inconclusive one (the limit on configurations was reached first) come with the
configuration that consumed the most: how far each sequence was consumed (`"positions"`),
the next observation of each (`"next"`), the model's state there (`"state"`) and the
transitions it has (`"enabled"`, where a model may leave some out: for attrd, the requests
of clients that no next observation shows). The exit status is 0 when the validation ran,
whatever it found, 1 when the replay refused a witness the search found
(`"replay-refused"`, a bug of the validator), and 2 for a usage error or a trace that
cannot be read.
-/

namespace PcmkVerif.Cli.Validate

open Lean (Json toJson)
open PcmkVerif.Model.Validate (Move Judged)

/-- The name of a kind of event: the `"event"` of its JSON (`"?"` without one). -/
def kindName (kind : Json) : String := (kind.getObjValAs? String "event").toOption.getD "?"

/-- How many transitions of each kind a witness takes, by the kind's name (`kindName`),
with 0 for those of `all` (one kind for each constructor) that it does not take. -/
def transitionsJson {K : Type} (kindJson : K → Json) (all : List K) (w : List (Move K)) : Json :=
  let name (k : K) : String := kindName (kindJson k)
  let taken := w.foldl (fun (m : Std.HashMap String Nat) => fun
    | .step k _ => m.alter (name k) fun n => some (n.getD 0 + 1)
    | .skip _ => m) {}
  Json.mkObj (all.map fun k => (name k, toJson (taken.getD (name k) 0)))

/-- What the run of a witness says of the properties, by name (`Validator.judge`), with the positions
of a configuration as `pos` gives them. -/
def judgedJson {C : Type} (pos : C → List Nat) (js : List (Judged C)) : Json :=
  Json.mkObj (js.map fun j => (j.name, Json.mkObj [("checked", toJson j.checked),
    ("violated", toJson j.violated),
    ("first", match j.first with
      | some (i, c) => Json.mkObj [("move", toJson i), ("at", toJson (pos c))]
      | none => Json.null)]))

/-- What a model needs to validate traces from the command line: from the trace and the
limit on configurations, and `N` to check the guide at every `N`-th configuration of a witness (none:
not at all), the result as JSON, with whether the replay accepted the witness
(true when there is none), or why the trace cannot be read. -/
structure Model where
  run : Json → Nat → Option Nat → Except String (Json × Bool)

/-- The options of `validate`. -/
structure Options where
  model : Option String := none
  maxConfigs : Nat := 1000000
  checkGuide : Option Nat := none

/-- Read the options. -/
def parseOptions : Options → List String → Except String Options
  | o, [] => pure o
  | o, "--model" :: v :: rest => parseOptions { o with model := some v } rest
  | o, "--max-configs" :: v :: rest =>
    match v.toNat? with
    | some n => parseOptions { o with maxConfigs := n } rest
    | none => throw s!"--max-configs: {v} is not a natural number"
  | o, "--check-guide" :: v :: rest =>
    match v.toNat? with
    | some (n + 1) => parseOptions { o with checkGuide := some (n + 1) } rest
    | _ => throw s!"--check-guide: {v} is not a positive number"
  | _, [a] =>
    if a ∈ ["--model", "--max-configs", "--check-guide"] then throw s!"{a} needs a value"
    else throw s!"unexpected argument {a}"
  | _, a :: _ => throw s!"unexpected argument {a}"

def usage : String :=
  "usage: pcmk-model validate --model M [--max-configs N] [--check-guide N]  < trace.json"

/-- Run `validate` with its arguments and the trace's text, among the `models` it knows. -/
def runArgs (models : List (String × Model)) (args : List String) (input : String) :
    Except String (Json × Bool) := do
  let o ← parseOptions {} args
  let some name := o.model | throw "--model is required"
  let some m := models.lookup name
    | throw s!"unknown model {name} (known: {", ".intercalate (models.map (·.1))})"
  let trace ← match Json.parse input with
    | .ok t@(.obj _) => pure t
    | .ok _ => throw "the trace must be a JSON object"
    | .error e => throw s!"trace: {e}"
  let (out, ok) ← m.run trace o.maxConfigs o.checkGuide
  let head := Json.mkObj [("model", toJson name), ("max_configs", toJson o.maxConfigs)]
  pure (head.mergeObj out, ok)

/-- The `validate` subcommand, with the models it knows. -/
def main (models : List (String × Model)) (args : List String) : IO UInt32 := do
  let input ← (← IO.getStdin).readToEnd
  match runArgs models args input with
  | .ok (j, true) => IO.println j.compress; return 0
  | .ok (j, false) =>
    IO.println j.compress
    IO.eprintln "pcmk-model validate: the replay refused the witness the search found"
    return 1
  | .error e => IO.eprintln s!"pcmk-model validate: {e}\n{usage}"; return 2

end PcmkVerif.Cli.Validate
