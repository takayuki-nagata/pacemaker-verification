-- SPDX-License-Identifier: GPL-2.0-or-later
import PcmkVerif.Cli.Request
import PcmkVerif.Model.Score

/-!
# `pcmk-model`: the requests of the differential tests

Operations (scores, `PcmkVerif.Model.Score`):

    add_scores      {"a": int, "b": int}                      -> int
    readable_score  {"score": int}                            -> string
    char2score      {"score": string|null, "health"?: H}      -> int
    parse_score     {"score": string|null, "default": int, "health"?: H}
                                                              -> {"rc": "ok"|"einval", "score": int}

where `H` is `{"red": int, "yellow": int, "green": int}` (each 0 when absent). Integers
must lie in the range of a 32-bit C `int`, and strings must be ASCII without NUL, so that
the model sees what the C harness sees; other values are `unsupported`.
-/

namespace PcmkVerif.Cli

open Lean (Json)

def intMin : Int := -(2 ^ 31)
def intMax : Int := 2 ^ 31 - 1

/-- An integer argument, which must fit a C `int`. -/
def intArg (j : Json) (k : String) : Handler Int := do
  match (← field j k).getInt? with
  | .error _ => throw (.error s!"{k}: integer expected")
  | .ok n =>
    unless intMin ≤ n ∧ n ≤ intMax do
      throw (.unsupported s!"{k}: {n} is outside the range of a C int")
    pure n

/-- An optional integer argument, 0 when absent. -/
def intArgD (j : Json) (k : String) : Handler Int :=
  match j.getObjVal? k with
  | .ok _ => intArg j k
  | .error _ => pure 0

/-- A string argument or `null`, which must be ASCII without NUL. -/
def strArg (j : Json) (k : String) : Handler (Option String) := do
  match ← field j k with
  | .null => pure none
  | .str s =>
    unless s.toList.all (fun (c : Char) => c.toNat != 0 && c.toNat < 128) do
      throw (.unsupported s!"{k}: only ASCII strings without NUL are modelled")
    pure (some s)
  | _ => throw (.error s!"{k}: string or null expected")

/-- The optional `health` argument. -/
def healthArg (j : Json) : Handler PcmkVerif.Model.HealthScores :=
  match j.getObjVal? "health" with
  | .error _ => pure {}
  | .ok h@(.obj _) => do
    pure { red := ← intArgD h "red", yellow := ← intArgD h "yellow", green := ← intArgD h "green" }
  | .ok _ => throw (.error "health: object expected")

def rcName : PcmkVerif.Model.Rc → String
  | .ok => "ok"
  | .einval => "einval"

/-- Run one score operation on its input. -/
def scoreOp (op : String) (input : Json) : Handler Json := do
  match op with
  | "add_scores" =>
    pure (Json.num (PcmkVerif.Model.addScores (← intArg input "a") (← intArg input "b")))
  | "readable_score" =>
    pure (Json.str (PcmkVerif.Model.readableScore (← intArg input "score")))
  | "char2score" =>
    let s ← strArg input "score"
    pure (Json.num (PcmkVerif.Model.char2score (← healthArg input) s))
  | "parse_score" =>
    let s ← strArg input "score"
    let d ← intArg input "default"
    let (rc, score) := PcmkVerif.Model.parseScore (← healthArg input) s d
    pure (Json.mkObj [("rc", Json.str (rcName rc)), ("score", Json.num score)])
  | _ => throw (.unsupported s!"unknown operation: {op}")

end PcmkVerif.Cli
