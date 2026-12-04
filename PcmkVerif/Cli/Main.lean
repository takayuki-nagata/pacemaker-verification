-- SPDX-License-Identifier: GPL-2.0-or-later
import Lean.Data.Json
import PcmkVerif.Model.Basic
import PcmkVerif.Model.Score

/-!
# `pcmk-model`

Command-line entry point for the differential tests. It reads one JSON request per line on
standard input and writes one JSON response per line on standard output:

    request:  {"op": "<operation>", "input": <operation-specific JSON>}
    response: {"ok": <result>} | {"unsupported": "<reason>"} | {"error": "<message>"}

`unsupported` means the request lies outside the modelled subset; the differential tests
skip such cases instead of comparing them.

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

def version : String := "pcmk-model 0.1.0 (models " ++ PcmkVerif.Model.upstreamTag ++ ")"

/-- Why a request was not answered with `ok`. -/
inductive Refusal where
  | error (msg : String)
  | unsupported (reason : String)

abbrev Handler := Except Refusal

def intMin : Int := -(2 ^ 31)
def intMax : Int := 2 ^ 31 - 1

def field (j : Json) (k : String) : Handler Json :=
  match j.getObjVal? k with
  | .ok v => pure v
  | .error e => throw (.error e)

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

/-- Run one operation on its input. -/
def run (op : String) (input : Json) : Handler Json := do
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

/-- Answer one request. -/
def handle (req : Json) : Json :=
  let result : Handler Json := do
    let op ← match req.getObjValAs? String "op" with
      | .ok op => pure op
      | .error e => throw (.error s!"bad request: {e}")
    run op (← field req "input")
  match result with
  | .ok v => Json.mkObj [("ok", v)]
  | .error (.error e) => Json.mkObj [("error", Json.str e)]
  | .error (.unsupported r) => Json.mkObj [("unsupported", Json.str r)]

partial def loop (stdin : IO.FS.Stream) (stdout : IO.FS.Stream) : IO Unit := do
  let line ← stdin.getLine
  if line.isEmpty then return
  let line := line.trimAsciiEnd.toString
  unless line.isEmpty do
    let resp := match Json.parse line with
      | .error e => Json.mkObj [("error", Json.str s!"invalid JSON: {e}")]
      | .ok req => handle req
    stdout.putStrLn resp.compress
    stdout.flush
  loop stdin stdout

end PcmkVerif.Cli

def main (args : List String) : IO UInt32 := do
  match args with
  | ["--version"] => IO.println PcmkVerif.Cli.version; return 0
  | [] => PcmkVerif.Cli.loop (← IO.getStdin) (← IO.getStdout); return 0
  | _ => IO.eprintln "usage: pcmk-model [--version]  (requests as JSON lines on stdin)"; return 2
