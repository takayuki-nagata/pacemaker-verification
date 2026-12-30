-- SPDX-License-Identifier: GPL-2.0-or-later
import Lean.Data.Json
import PcmkVerif.Model.Validate

/-!
# `pcmk-model validate`

    pcmk-model validate --model M [--max-configs N] [--check-guide N]  < trace.json

checks whether the trace on standard input (a JSON object, whose form the model defines: for
attrd, `PcmkVerif.Cli.AttrdTrace`; for cib, `PcmkVerif.Cli.CibTrace`; for controld,
`PcmkVerif.Cli.ControldTrace`) is made by a run of the model
`M`, and prints one JSON object:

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

A model gives how its trace is read, with `field`, `fieldD` and `sequences`, runs `search`, and has
`report` write the result, with what `Output` asks for.
-/

namespace PcmkVerif.Cli.Validate

open Lean (Json FromJson ToJson toJson fromJson?)
open PcmkVerif.Model.Validate (Move Judged Validator Outcome checkWitness)

/-! ## Reading a trace -/

/-- A field of an object. (Where `PcmkVerif.Cli.Request` is imported, its `field` goes before this
one, even if opened: write `Validate.field` there.) -/
def field {α : Type} [FromJson α] (j : Json) (k : String) : Except String α :=
  match j.getObjVal? k with
  | .ok v => match fromJson? v with
    | .ok x => pure x
    | .error e => throw s!"{k}: {e}"
  | .error _ => throw s!"missing {k}"

/-- A field of an object that may be missing, and then is `default`. -/
def fieldD {α : Type} [FromJson α] (j : Json) (k : String) (default : α) : Except String α :=
  match j.getObjVal? k with
  | .ok _ => field j k
  | .error _ => pure default

/-- Read the sequences of a trace, one for each of its `nodes` and the driver's, and check them: the
times (`time`) do not decrease within a sequence, and every observation names only nodes of the
trace (`named`) and passes `check`. -/
def sequences {O : Type} (j : Json) (nodes : Nat) (parse : Json → Except String O) (time : O → Nat)
    (named : O → List Nat) (check : O → Except String Unit) : Except String (List (List O)) := do
  let seqs : List (List Json) ← field j "sequences"
  unless seqs.length == nodes + 1 do throw "sequences: one per node and the driver's"
  let seqs ← seqs.mapM (·.mapM parse)
  for s in seqs do
    unless (s.zip s.tail).all (fun (a, b) => time a ≤ time b) do
      throw "sequences: times must not decrease within a sequence"
  for o in seqs.flatten do
    for n in named o do
      unless n < nodes do throw s!"node {n} is not one of the trace's {nodes} nodes"
    check o
  pure seqs

/-! ## Writing the result -/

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

/-- A move of a witness as JSON. -/
def moveJson {K : Type} (kindJson : K → Json) : Move K → Json
  | .step k i => Json.mkObj [("kind", kindJson k), ("index", toJson i)]
  | .skip i => Json.mkObj [("skip", toJson i)]

/-- What `report` needs of a model to write the result of a search, besides the validator: the
positions of a configuration (`pos`), an observation as JSON (`obs`), a kind of event as JSON
(`kind`) and one kind for each constructor (`everyKind`), the name of a skip from one configuration
to another (`skipName`), the transitions to list where a search stopped (`enabled`), the properties
to judge on the run of a witness, and what else to say of a witness (`more`). -/
structure Output (S K E C O : Type) where
  pos : C → List Nat
  obs : O → Json
  kind : K → Json
  everyKind : List K
  skipName : C → C → String := fun _ _ => "skip"
  enabled : S → C → Json
  properties : List (Model.Explore.Property S E)
  more : List (Move K) → List (String × Json) := fun _ => []

/-- The events of the run a witness replays with the validator `v` (without checking it). -/
def Output.events {S K E C O : Type} [ToJson E] (out : Output S K E C O) (v : Validator S K E C) :
    S → C → List (Move K) → List Json
  | _, _, [] => []
  | s, c, .skip i :: w => match (v.skip c s)[i]? with
    | some c' =>
      Json.mkObj [("event", out.skipName c c'), ("at", toJson (out.pos c'))] :: out.events v s c' w
    | none => []
  | s, c, .step k i :: w => match (v.gen s k)[i]? with
    | some (e, t) => match v.step c s e t with
      | some c' =>
        (toJson e).mergeObj (Json.mkObj [("at", toJson (out.pos c'))]) :: out.events v t c' w
      | none => []
    | none => []

/-- Where a search of a trace with the sequences `seqs` stopped, for triage. -/
def Output.furthest {S K E C O : Type} [ToJson S] (out : Output S K E C O) (v : Validator S K E C)
    (seqs : List (List O)) (s : S) (c : C) : List (String × Json) :=
  let pos := out.pos c
  [("consumed", toJson (v.progress c)), ("positions", toJson pos),
   ("next", Json.arr (seqs.zipIdx.map fun (seq, j) => match seq[pos.getD j 0]? with
      | some o => out.obs o
      | none => Json.null).toArray),
   ("state", toJson s), ("enabled", out.enabled s c)]

/-- The result of the search `outcome` with the validator `v`, from `s0` and `c0`, of a trace with
the sequences `seqs`, as `Model.run` gives it. -/
def report {S K E C O : Type} [ToJson S] [ToJson E] [BEq K] (out : Output S K E C O)
    (v : Validator S K E C) (seqs : List (List O)) (s0 : S) (c0 : C) (checkGuide : Option Nat)
    (outcome : Outcome S K C) : Json × Bool :=
  let total := (seqs.map List.length).foldl (· + ·) 0
  let result (name : String) (configs : Nat) (more : List (String × Json)) : Json :=
    Json.mkObj ([("observations", toJson total), ("result", Json.str name),
      ("configs", toJson configs)] ++ more)
  match outcome with
  | .accepted w n =>
    let ok := checkWitness v s0 c0 w
    (result (if ok then "accepted" else "replay-refused") n ([
      ("consumed", toJson total), ("replayed", toJson ok),
      ("transitions", transitionsJson out.kind out.everyKind w),
      ("properties", judgedJson out.pos (v.judge out.properties s0 c0 w)),
      ("witness", Json.arr (w.map (moveJson out.kind)).toArray),
      ("events", Json.arr (out.events v s0 c0 w).toArray)] ++ out.more w ++
      match checkGuide with
      | some every => [("guide_gaps", toJson ((v.guideGapsAlong every 0 s0 c0 w).map out.kind))]
      | none => []), ok)
  | .rejected (s, c) n => (result "rejected" n (out.furthest v seqs s c), true)
  | .inconclusive (s, c) n => (result "inconclusive" n (out.furthest v seqs s c), true)

/-! ## The command line -/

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
