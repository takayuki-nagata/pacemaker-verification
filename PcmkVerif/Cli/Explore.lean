-- SPDX-License-Identifier: GPL-2.0-or-later
import Lean.Data.Json
import PcmkVerif.Model.Explore

/-!
# `pcmk-model explore`

    pcmk-model explore --model M --bounds JSON [--properties P,Q] [--max-states N]

explores the model `M` within the bounds (a JSON object, as in an `explore` campaign of
`coverage/README.md`; its `depth` is the number of steps) and prints one JSON object:

    {"model": M, "bounds": ..., "properties": [...], "max_states": N,
     "states": n, "complete": bool, "exhausted": bool, "violations": n,
     "counterexamples": [{"property": P, "start": S, "events": [E...], "last": S}],
     "applicable": {P: n}}

`--properties` selects some of the model's properties (all by default; each once, and
at least one). The exit status is
0 when the exploration ran, whatever it found, and 2 for a usage error.
-/

namespace PcmkVerif.Cli.Explore

open Lean (Json ToJson toJson)
open PcmkVerif.Model.Explore

/-- What a model needs to be explored from the command line: from the bounds, its system
and properties, or why the bounds are not understood. -/
structure Model where
  /-- The names of the properties the model offers. -/
  properties : List String
  /-- Run the exploration with the bounds, the selected properties and the limit on states,
  and return its result as JSON (the keys after `max_states` above, and `bounds` with the
  bounds it applied, defaults included, which replace those given in the output). -/
  run : Json → List String → Nat → Except String Json

/-- The result of an exploration as JSON. -/
def resultJson {S E : Type} [ToJson S] [ToJson E] (r : Result S E) : Json :=
  Json.mkObj [
    ("states", toJson r.states), ("complete", toJson r.complete),
    ("exhausted", toJson r.exhausted), ("violations", toJson r.violations),
    ("counterexamples", Json.arr (r.counterexamples.map fun c => Json.mkObj [
      ("property", toJson c.property), ("start", toJson c.start),
      ("events", toJson c.events), ("last", toJson c.last)]).toArray),
    ("applicable", Json.mkObj (r.applicable.map fun (k, n) => (k, toJson n)))]

/-- A natural number in the bounds, or `default` when absent. -/
def boundNat (bounds : Json) (key : String) (default : Nat) : Except String Nat :=
  match bounds.getObjVal? key with
  | .error _ => pure default
  | .ok v => match v.getNat? with
    | .ok n => pure n
    | .error _ => throw s!"bounds: {key} must be a natural number"

/-- The options of `explore`. -/
structure Options where
  model : Option String := none
  bounds : Option String := none
  properties : Option String := none
  maxStates : Nat := 1000000

/-- Read the options. -/
def parseOptions : Options → List String → Except String Options
  | o, [] => pure o
  | o, "--model" :: v :: rest => parseOptions { o with model := some v } rest
  | o, "--bounds" :: v :: rest => parseOptions { o with bounds := some v } rest
  | o, "--properties" :: v :: rest => parseOptions { o with properties := some v } rest
  | o, "--max-states" :: v :: rest =>
    match v.toNat? with
    | some n => parseOptions { o with maxStates := n } rest
    | none => throw s!"--max-states: {v} is not a natural number"
  | _, [a] =>
    if a ∈ ["--model", "--bounds", "--properties", "--max-states"] then
      throw s!"{a} needs a value"
    else throw s!"unexpected argument {a}"
  | _, a :: _ => throw s!"unexpected argument {a}"

def usage : String :=
  "usage: pcmk-model explore --model M --bounds JSON [--properties P,Q] [--max-states N]"

/-- Run `explore` with its arguments, among the `models` it knows; returns the output or a
usage error. -/
def runArgs (models : List (String × Model)) (args : List String) : Except String Json := do
  let o ← parseOptions {} args
  let some name := o.model | throw "--model is required"
  let some text := o.bounds | throw "--bounds is required"
  let some m := models.lookup name
    | throw s!"unknown model {name} (known: {", ".intercalate (models.map (·.1))})"
  let bounds ← match Json.parse text with
    | .ok b@(.obj _) => pure b
    | .ok _ => throw "--bounds: a JSON object is required"
    | .error e => throw s!"--bounds: {e}"
  let props := match o.properties with
    | none => m.properties
    | some s => ((s.splitOn ",").filter (· ≠ "")).eraseDups
  if o.properties.isSome && props.isEmpty then throw "--properties: no property selected"
  if let some p := props.find? (· ∉ m.properties) then
    throw s!"unknown property {p} of {name} (known: {", ".intercalate m.properties})"
  let out ← m.run bounds props o.maxStates
  -- The bounds the model applied, defaults included, when it says; else those given.
  let used := (out.getObjVal? "bounds").toOption.getD bounds
  let head := Json.mkObj [("model", toJson name), ("bounds", used),
    ("properties", toJson props), ("max_states", toJson o.maxStates)]
  pure (head.mergeObj out)

/-- The `explore` subcommand, with the models it knows. -/
def main (models : List (String × Model)) (args : List String) : IO UInt32 := do
  match runArgs models args with
  | .ok j => IO.println j.compress; return 0
  | .error e => IO.eprintln s!"pcmk-model explore: {e}\n{usage}"; return 2

end PcmkVerif.Cli.Explore
