-- SPDX-License-Identifier: GPL-2.0-or-later
import Lean.Data.Json

/-!
# `pcmk-model`: requests as JSON lines

`pcmk-model` reads one JSON request per line on standard input and writes one JSON response
per line on standard output:

    request:  {"op": "<operation>", "input": <operation-specific JSON>}
    response: {"ok": <result>} | {"unsupported": "<reason>"} | {"error": "<message>"}

`unsupported` means the request lies outside the modelled subset; the differential tests
skip such cases instead of comparing them.
-/

namespace PcmkVerif.Cli

open Lean (Json)

/-- Why a request was not answered with `ok`. -/
inductive Refusal where
  | error (msg : String)
  | unsupported (reason : String)

abbrev Handler := Except Refusal

def field (j : Json) (k : String) : Handler Json :=
  match j.getObjVal? k with
  | .ok v => pure v
  | .error e => throw (.error e)

/-- Answer one request. -/
def handle (run : String → Json → Handler Json) (req : Json) : Json :=
  let result : Handler Json := do
    let op ← match req.getObjValAs? String "op" with
      | .ok op => pure op
      | .error e => throw (.error s!"bad request: {e}")
    run op (← field req "input")
  match result with
  | .ok v => Json.mkObj [("ok", v)]
  | .error (.error e) => Json.mkObj [("error", Json.str e)]
  | .error (.unsupported r) => Json.mkObj [("unsupported", Json.str r)]

/-- Answer the requests on `stdin` until it ends. -/
partial def loop (run : String → Json → Handler Json) (stdin stdout : IO.FS.Stream) :
    IO Unit := do
  let line ← stdin.getLine
  if line.isEmpty then return
  let line := line.trimAsciiEnd.toString
  unless line.isEmpty do
    let resp := match Json.parse line with
      | .error e => Json.mkObj [("error", Json.str s!"invalid JSON: {e}")]
      | .ok req => handle run req
    stdout.putStrLn resp.compress
    stdout.flush
  loop run stdin stdout

end PcmkVerif.Cli
