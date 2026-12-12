-- SPDX-License-Identifier: GPL-2.0-or-later
import Lean.Data.Json
import PcmkVerif.Model.Attrd
import PcmkVerif.Cli.Attrd
import PcmkVerif.Cli.Validate

/-!
# `pcmk-model validate --model attrd`

The trace (`PcmkVerif.Model.Attrd.Trace`), as the reducer of the test bed's traces writes
it:

    {"nodes": n, "attrs": a, "protocol": "5",
     "sequences": [[OBS, ...], ..., [OBS, ...]]}

with one sequence per node (node `i` is the `i`-th of the run's nodes, sorted by name) and
the driver's last. Attribute 0 is `#attrd-protocol`, and attributes `1..a` the others.
Each observation is an object with its time `t` in milliseconds and its `kind`:

    set (attr, host, old, new)       same (attr, host, value)    kept (attr, host, mine, theirs)
    processed (task, peer)           peer (node, joined)
    client (request, attr, host, value, wait, delay, writer)
    alert (request, wait)            timed-out (request)
    won    new-writer (peer)    other-writer (peer)    lost-writer (peer)    election-started
    sync-to (peer)    protocol-to (peer)    delay (attr)
    crash (node)    daemon-crash (node)    hang (node)    resume (node)
    partition (groups)    merge
    query (attr, host, values: [[host, value], ...])

Values are strings or `null` (no value); `task` is one of `update`, `update-delay`,
`sync-response` and `confirm`; `wait` is `no`, `local` or `cluster`; `writer` is a boolean,
or `null` when nothing was broadcast; `peer` of `sync-to` and `protocol-to`, and `host` of
`query`, are `null` for all. The values of the client requests must differ when case is
ignored, and from the protocol version.
-/

namespace PcmkVerif.Cli.AttrdTrace

open Lean (Json FromJson ToJson toJson fromJson?)
open PcmkVerif.Model.Attrd PcmkVerif.Model.Validate

def taskName : Task → String
  | .update => "update" | .updateDelay => "update-delay" | .syncResponse => "sync-response"
  | .confirm => "confirm"

def parseTask : String → Except String Task
  | "update" => pure .update | "update-delay" => pure .updateDelay
  | "sync-response" => pure .syncResponse | "confirm" => pure .confirm
  | t => throw s!"unknown task {t}"

def parseWait : String → Except String (Option SyncPoint)
  | "no" => pure none | "local" => pure (some .local) | "cluster" => pure (some .cluster)
  | w => throw s!"unknown wait {w}"

/-- An observation as JSON, with values written by `val`. -/
def obsJson {V : Type} (val : V → Json) : Obs V → Json
  | .set a h o n => Json.mkObj [("kind", "set"), ("attr", toJson a), ("host", toJson h),
      ("old", val o), ("new", val n)]
  | .same a h v => Json.mkObj [("kind", "same"), ("attr", toJson a), ("host", toJson h),
      ("value", val v)]
  | .kept a h m t => Json.mkObj [("kind", "kept"), ("attr", toJson a), ("host", toJson h),
      ("mine", val m), ("theirs", val t)]
  | .processed t p => Json.mkObj [("kind", "processed"), ("task", Json.str (taskName t)),
      ("peer", toJson p)]
  | .peer p j => Json.mkObj [("kind", "peer"), ("node", toJson p), ("joined", toJson j)]
  | .client r a h v w d wr => Json.mkObj [("kind", "client"), ("request", toJson r),
      ("attr", toJson a), ("host", toJson h), ("value", val v), ("wait", Attrd.syncJson w),
      ("delay", toJson d), ("writer", toJson wr)]
  | .alert r sp => Json.mkObj [("kind", "alert"), ("request", toJson r),
      ("wait", Attrd.syncJson (some sp))]
  | .timedOut r => Json.mkObj [("kind", "timed-out"), ("request", toJson r)]
  | .won => Json.mkObj [("kind", "won")]
  | .newWriter p => Json.mkObj [("kind", "new-writer"), ("peer", toJson p)]
  | .otherWriter p => Json.mkObj [("kind", "other-writer"), ("peer", toJson p)]
  | .lostWriter p => Json.mkObj [("kind", "lost-writer"), ("peer", toJson p)]
  | .electionStarted => Json.mkObj [("kind", "election-started")]
  | .syncTo p => Json.mkObj [("kind", "sync-to"), ("peer", toJson p)]
  | .protocolTo p => Json.mkObj [("kind", "protocol-to"), ("peer", toJson p)]
  | .delay a => Json.mkObj [("kind", "delay"), ("attr", toJson a)]
  | .crash n => Json.mkObj [("kind", "crash"), ("node", toJson n)]
  | .daemonCrash n => Json.mkObj [("kind", "daemon-crash"), ("node", toJson n)]
  | .hang n => Json.mkObj [("kind", "hang"), ("node", toJson n)]
  | .resume n => Json.mkObj [("kind", "resume"), ("node", toJson n)]
  | .partition g => Json.mkObj [("kind", "partition"), ("groups", toJson g)]
  | .merge => Json.mkObj [("kind", "merge")]
  | .query a h vs => Json.mkObj [("kind", "query"), ("attr", toJson a), ("host", toJson h),
      ("values", Json.arr (vs.map fun (h, v) => Json.arr #[toJson h, val v]).toArray)]

/-- A field of an object. -/
def field {α : Type} [FromJson α] (j : Json) (k : String) : Except String α :=
  match j.getObjVal? k with
  | .ok v => match fromJson? v with
    | .ok x => pure x
    | .error e => throw s!"{k}: {e}"
  | .error _ => throw s!"missing {k}"

/-- Read the observation of an object of kind `kind`. -/
def parseKind (j : Json) (kind : String) : Except String (Obs (Option String)) := do
  let v (k : String) : Except String (Option String) := field j k
  let n (k : String) : Except String Nat := field j k
  match kind with
    | "set" => return .set (← n "attr") (← n "host") (← v "old") (← v "new")
    | "same" => return .same (← n "attr") (← n "host") (← v "value")
    | "kept" => return .kept (← n "attr") (← n "host") (← v "mine") (← v "theirs")
    | "processed" => return .processed (← parseTask (← field j "task")) (← n "peer")
    | "peer" => return .peer (← n "node") (← field j "joined")
    | "client" => return (.client (← n "request") (← n "attr") (← n "host") (← v "value")
        (← parseWait (← field j "wait")) (← field j "delay") (← field j "writer"))
    | "alert" =>
      match ← parseWait (← field j "wait") with
      | some sp => return .alert (← n "request") sp
      | none => throw "alert: wait must be local or cluster"
    | "timed-out" => return .timedOut (← n "request")
    | "won" => return .won
    | "new-writer" => return .newWriter (← n "peer")
    | "other-writer" => return .otherWriter (← n "peer")
    | "lost-writer" => return .lostWriter (← n "peer")
    | "election-started" => return .electionStarted
    | "sync-to" => return .syncTo (← field j "peer")
    | "protocol-to" => return .protocolTo (← field j "peer")
    | "delay" => return .delay (← n "attr")
    | "crash" => return .crash (← n "node")
    | "daemon-crash" => return .daemonCrash (← n "node")
    | "hang" => return .hang (← n "node")
    | "resume" => return .resume (← n "node")
    | "partition" => return .partition (← field j "groups")
    | "merge" => return .merge
    | "query" =>
      let vs : List Json ← field j "values"
      let vs ← vs.mapM fun p => do
        let .arr #[h, x] := p | throw "query: a value is [host, value]"
        let h ← match fromJson? h with | .ok h => pure h | .error e => throw s!"query: {e}"
        let x ← match fromJson? x with | .ok x => pure x | .error e => throw s!"query: {e}"
        pure (h, x)
      return .query (← n "attr") (← field j "host") vs
    | k => throw s!"unknown kind {k}"

/-- Read an observation. -/
def parseObs (j : Json) : Except String Timed := do
  let t ← field j "t"
  let kind : String ← field j "kind"
  pure { t, obs := ← parseKind j kind }

/-- Read a trace and check what the model needs of it. -/
def parseTrace (j : Json) : Except String Trace := do
  let nodes ← field j "nodes"
  let attrs ← field j "attrs"
  let protocol ← field j "protocol"
  let seqs : List (List Json) ← field j "sequences"
  unless seqs.length == nodes + 1 do throw "sequences: one per node and the driver's"
  let seqs ← seqs.mapM (·.mapM parseObs)
  for s in seqs do
    unless (s.zip s.tail).all (fun (a, b) => a.t ≤ b.t) do
      throw "sequences: times must not decrease within a sequence"
  let values := protocol :: seqs.flatten.filterMap fun o => match o.obs with
    | .client _ _ _ (some v) _ _ _ => some v
    | _ => none
  let lower := values.map String.toLower
  unless lower.eraseDups.length == lower.length do
    throw "values: client requests must set values that differ ignoring case"
  pure { nodes, attrs, protocol, seqs }

def kindJson : Kind → Json
  | .deliver n => Json.mkObj [("event", "deliver"), ("node", toJson n)]
  | .update n a h set w => Json.mkObj [("event", "update"), ("node", toJson n),
      ("attr", toJson a), ("host", toJson h), ("set", toJson set), ("wait", Attrd.syncJson w)]
  | .updateDelay n a h w => Json.mkObj [("event", "update-delay"), ("node", toJson n),
      ("attr", toJson a), ("host", toJson h), ("wait", Attrd.syncJson w)]
  | .timeout n c => Json.mkObj [("event", "timeout"), ("node", toJson n), ("callid", toJson c)]
  | .win n => Json.mkObj [("event", "win"), ("node", toJson n)]
  | .lose n w => Json.mkObj [("event", "lose"), ("node", toJson n), ("to", toJson w)]
  | .revote n => Json.mkObj [("event", "revote"), ("node", toJson n)]
  | .crash n => Json.mkObj [("event", "crash"), ("node", toJson n)]
  | .boot n p => Json.mkObj [("event", "boot"), ("node", toJson n), ("part", toJson p)]
  | .connect n => Json.mkObj [("event", "connect"), ("node", toJson n)]
  | .start n => Json.mkObj [("event", "start"), ("node", toJson n)]
  | .hang n => Json.mkObj [("event", "hang"), ("node", toJson n)]
  | .resume n => Json.mkObj [("event", "resume"), ("node", toJson n)]
  | .partition p g => Json.mkObj [("event", "partition"), ("part", toJson p), ("group", toJson g)]
  | .merge a b => Json.mkObj [("event", "merge"), ("parts", toJson [a, b])]
  | .daemonCrash n => Json.mkObj [("event", "daemon-crash"), ("node", toJson n)]

/-- The events of the run a witness replays (without checking it). -/
def events (tr : Trace) : State → Config → List (Move Kind) → List Json
  | _, _, [] => []
  | s, c, .skip i :: w => match ((validator tr).skip c s)[i]? with
    | some c' => Json.mkObj [("event", "query")] :: events tr s c' w
    | none => []
  | s, c, .step k i :: w => match ((validator tr).gen s k)[i]? with
    | some (e, t) => match (validator tr).step c s e t with
      | some c' => toJson e :: events tr t c' w
      | none => []
    | none => []

def moveJson : Move Kind → Json
  | .step k i => Json.mkObj [("kind", kindJson k), ("index", toJson i)]
  | .skip i => Json.mkObj [("skip", toJson i)]

/-- Where a search stopped, for triage. -/
def furthestJson (tr : Trace) (x : State × Config) : List (String × Json) :=
  let (s, c) := x
  [("consumed", toJson ((validator tr).progress c)), ("positions", toJson c.pos),
   ("next", Json.arr ((List.range tr.seqs.length).map fun j => match c.head tr j with
      | some o => (obsJson (toJson ·) o.obs).mergeObj (Json.mkObj [("t", toJson o.t)])
      | none => Json.null).toArray),
   ("state", toJson s),
   ("enabled", toJson ((validator tr).next s |>.map (·.1)))]

/-- The attrd model for `pcmk-model validate`. -/
def model : Validate.Model where
  run j maxConfigs := do
    let tr ← parseTrace j
    let (s0, c0) := tr.start
    let total := (tr.seqs.map List.length).foldl (· + ·) 0
    let head : List (String × Json) := [("observations", toJson total)]
    match search (validator tr) s0 c0 maxConfigs with
    | .accepted w n =>
      let ok := checkWitness (validator tr) s0 c0 w
      let result := if ok then "accepted" else "replay-refused"
      pure (Json.mkObj (head ++ [("result", Json.str result), ("configs", toJson n),
        ("consumed", toJson total), ("replayed", toJson ok),
        ("witness", Json.arr (w.map moveJson).toArray),
        ("events", Json.arr (events tr s0 c0 w).toArray)]), ok)
    | .rejected x n =>
      pure (Json.mkObj (head ++ [("result", Json.str "rejected"), ("configs", toJson n)] ++
        furthestJson tr x), true)
    | .inconclusive x n =>
      pure (Json.mkObj (head ++ [("result", Json.str "inconclusive"), ("configs", toJson n)] ++
        furthestJson tr x), true)

end PcmkVerif.Cli.AttrdTrace
