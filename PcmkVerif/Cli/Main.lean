-- SPDX-License-Identifier: GPL-2.0-or-later
import Lean.Data.Json
import PcmkVerif.Model.Basic

/-!
# `pcmk-model`

Command-line entry point for the differential tests. It reads one JSON request per line on
standard input and writes one JSON response per line on standard output:

    request:  {"op": "<operation>", "input": <operation-specific JSON>}
    response: {"ok": <result>} | {"unsupported": "<reason>"} | {"error": "<message>"}

`unsupported` means the request lies outside the modelled subset; the differential tests
skip such cases instead of comparing them. No operation is implemented yet.
-/

namespace PcmkVerif.Cli

open Lean (Json)

def version : String := "pcmk-model 0.1.0 (models " ++ PcmkVerif.Model.upstreamTag ++ ")"

/-- Answer one request. -/
def handle (req : Json) : Json :=
  match req.getObjValAs? String "op" with
  | .error e => Json.mkObj [("error", Json.str s!"bad request: {e}")]
  | .ok op => Json.mkObj [("unsupported", Json.str s!"unknown operation: {op}")]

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
