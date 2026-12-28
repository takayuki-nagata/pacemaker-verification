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
the driver's last. Attribute 0 is `#attrd-protocol`, and attributes `1..a` the others. A trace
with an observation that names another node or attribute than these cannot be read.
Each observation is an object with its time `t` in milliseconds, optionally the `span` of
milliseconds after `t` within which it happened (for the driver's faults), optionally
`stopped` (true for a `daemon-crash` that is the manager stopping by itself), and its `kind`:

    set (attr, host, old, new, peer)    same (attr, host, value, peer)
    kept (attr, host, mine, theirs, peer)
    processed (task, peer)           peer (node, joined)
    client (request, attr, host, value, wait, task, delay, writer)
    alert (request, wait)            timed-out (request)         gave-up (left)
    won    new-writer (peer)    other-writer (peer)    lost-writer (peer)    lost-voter (peer)
    election-started
    vote-started (round)    counted (peer, round, no_vote, result)
    waiting (missing, members)    election-timed-out    presumed (peer)
    sync-to (peer)    protocol-to (peer)    delay (attr, delay)
    crash (node)    daemon-crash (node)    hang (node)    resume (node)
    partition (groups)    merge
    query (attr, host, values: [[host, value], ...])
    sent (to, msg, election)    delivered (peer, msg)

Values are strings or `null` (no value); `task` is one of `update`, `update-both`, `update-delay`,
`sync-response` and `confirm`; `wait` is `no`, `local` or `cluster`; `writer` is a boolean,
or `null` when nothing was broadcast; `result` is one of `recorded`, `foreign`, `ignored`,
`pass` and `lost`; `msg` is a task or `vote` or `no-vote`; `election` is `none`, `in-progress`,
`lost` or `won`, or `null` when the trace does not show it; `peer` of `sync-to` and
`protocol-to`, `to` of `sent`, and `host` of `query`, are `null` for all.
-/

namespace PcmkVerif.Cli.AttrdTrace

open Lean (Json FromJson ToJson toJson fromJson?)
open PcmkVerif.Model.Attrd PcmkVerif.Model.Validate

def taskName : Task → String
  | .update => "update" | .updateDelay => "update-delay" | .updateBoth => "update-both"
  | .syncResponse => "sync-response"
  | .confirm => "confirm"

def parseTask : String → Except String Task
  | "update" => pure .update | "update-delay" => pure .updateDelay
  | "update-both" => pure .updateBoth
  | "sync-response" => pure .syncResponse | "confirm" => pure .confirm
  | t => throw s!"unknown task {t}"

def msgKindName : MsgKind → String
  | .update => "update" | .updateDelay => "update-delay" | .updateBoth => "update-both"
  | .syncResponse => "sync-response" | .confirm => "confirm" | .vote => "vote"
  | .noVote => "no-vote"

def parseMsgKind : String → Except String MsgKind
  | "update" => pure .update | "update-delay" => pure .updateDelay
  | "update-both" => pure .updateBoth | "sync-response" => pure .syncResponse
  | "confirm" => pure .confirm | "vote" => pure .vote | "no-vote" => pure .noVote
  | t => throw s!"unknown kind of message {t}"

def opJson : ClientOp → String × Json
  | .update => ("update", Json.null) | .both d => ("update-both", toJson d)
  | .delay d => ("update-delay", toJson d)

def parseOp : String → Option Nat → Except String ClientOp
  | "update", none => pure .update
  | "update-both", some d => pure (.both d)
  | "update-delay", some d => pure (.delay d)
  | t, _ => throw s!"client: task {t} with this delay is no request of a client"

def countName : Count → String
  | .recorded => "recorded" | .foreign => "foreign" | .ignored => "ignored"
  | .pass => "pass" | .lost => "lost"

def parseCount : String → Except String Count
  | "recorded" => pure .recorded | "foreign" => pure .foreign | "ignored" => pure .ignored
  | "pass" => pure .pass | "lost" => pure .lost
  | r => throw s!"unknown result {r}"

def electionName : Election → String
  | .none => "none" | .inProgress => "in-progress" | .lost => "lost" | .won => "won"

def parseElection : String → Except String Election
  | "none" => pure .none | "in-progress" => pure .inProgress
  | "lost" => pure .lost | "won" => pure .won
  | e => throw s!"unknown state of an election {e}"

def parseWait : String → Except String (Option SyncPoint)
  | "no" => pure none | "local" => pure (some .local) | "cluster" => pure (some .cluster)
  | w => throw s!"unknown wait {w}"

/-- An observation as JSON, with values written by `val`. -/
def obsJson {V : Type} (val : V → Json) : Obs V → Json
  | .set a h o n p => Json.mkObj [("kind", "set"), ("attr", toJson a), ("host", toJson h),
      ("old", val o), ("new", val n), ("peer", toJson p)]
  | .same a h v p => Json.mkObj [("kind", "same"), ("attr", toJson a), ("host", toJson h),
      ("value", val v), ("peer", toJson p)]
  | .kept a h m t p => Json.mkObj [("kind", "kept"), ("attr", toJson a), ("host", toJson h),
      ("mine", val m), ("theirs", val t), ("peer", toJson p)]
  | .processed t p => Json.mkObj [("kind", "processed"), ("task", Json.str (taskName t)),
      ("peer", toJson p)]
  | .peer p j => Json.mkObj [("kind", "peer"), ("node", toJson p), ("joined", toJson j)]
  | .client r a h v w d wr => Json.mkObj [("kind", "client"), ("request", toJson r),
      ("attr", toJson a), ("host", toJson h), ("value", val v), ("wait", Attrd.syncJson w),
      ("task", Json.str (opJson d).1), ("delay", (opJson d).2), ("writer", toJson wr)]
  | .alert r sp => Json.mkObj [("kind", "alert"), ("request", toJson r),
      ("wait", Attrd.syncJson (some sp))]
  | .timedOut r => Json.mkObj [("kind", "timed-out"), ("request", toJson r)]
  | .gaveUp k => Json.mkObj [("kind", "gave-up"), ("left", toJson k)]
  | .won => Json.mkObj [("kind", "won")]
  | .newWriter p => Json.mkObj [("kind", "new-writer"), ("peer", toJson p)]
  | .otherWriter p => Json.mkObj [("kind", "other-writer"), ("peer", toJson p)]
  | .lostWriter p => Json.mkObj [("kind", "lost-writer"), ("peer", toJson p)]
  | .lostVoter p => Json.mkObj [("kind", "lost-voter"), ("peer", toJson p)]
  | .electionStarted => Json.mkObj [("kind", "election-started")]
  | .voteStarted r => Json.mkObj [("kind", "vote-started"), ("round", toJson r)]
  | .counted p r nv x => Json.mkObj [("kind", "counted"), ("peer", toJson p),
      ("round", toJson r), ("no_vote", toJson nv), ("result", Json.str (countName x))]
  | .waiting k m => Json.mkObj [("kind", "waiting"), ("missing", toJson k),
      ("members", toJson m)]
  | .electionTimedOut => Json.mkObj [("kind", "election-timed-out")]
  | .presumed p => Json.mkObj [("kind", "presumed"), ("peer", toJson p)]
  | .syncTo p => Json.mkObj [("kind", "sync-to"), ("peer", toJson p)]
  | .protocolTo p => Json.mkObj [("kind", "protocol-to"), ("peer", toJson p)]
  | .delay a d => Json.mkObj [("kind", "delay"), ("attr", toJson a), ("delay", toJson d)]
  | .crash n => Json.mkObj [("kind", "crash"), ("node", toJson n)]
  | .daemonCrash n => Json.mkObj [("kind", "daemon-crash"), ("node", toJson n)]
  | .hang n => Json.mkObj [("kind", "hang"), ("node", toJson n)]
  | .resume n => Json.mkObj [("kind", "resume"), ("node", toJson n)]
  | .partition g => Json.mkObj [("kind", "partition"), ("groups", toJson g)]
  | .merge => Json.mkObj [("kind", "merge")]
  | .query a h vs => Json.mkObj [("kind", "query"), ("attr", toJson a), ("host", toJson h),
      ("values", Json.arr (vs.map fun (h, v) => Json.arr #[toJson h, val v]).toArray)]
  | .sent d k e => Json.mkObj [("kind", "sent"), ("to", toJson d),
      ("msg", Json.str (msgKindName k)), ("election", toJson (e.map electionName))]
  | .delivered p k => Json.mkObj [("kind", "delivered"), ("peer", toJson p),
      ("msg", Json.str (msgKindName k))]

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
    | "set" => return .set (← n "attr") (← n "host") (← v "old") (← v "new") (← n "peer")
    | "same" => return .same (← n "attr") (← n "host") (← v "value") (← n "peer")
    | "kept" => return (.kept (← n "attr") (← n "host") (← v "mine") (← v "theirs")
        (← n "peer"))
    | "processed" => return .processed (← parseTask (← field j "task")) (← n "peer")
    | "peer" => return .peer (← n "node") (← field j "joined")
    | "client" => return (.client (← n "request") (← n "attr") (← n "host") (← v "value")
        (← parseWait (← field j "wait")) (← parseOp (← field j "task") (← field j "delay"))
        (← field j "writer"))
    | "alert" =>
      match ← parseWait (← field j "wait") with
      | some sp => return .alert (← n "request") sp
      | none => throw "alert: wait must be local or cluster"
    | "gave-up" => return .gaveUp (← n "left")
    | "timed-out" => return .timedOut (← n "request")
    | "won" => return .won
    | "new-writer" => return .newWriter (← n "peer")
    | "other-writer" => return .otherWriter (← n "peer")
    | "lost-writer" => return .lostWriter (← n "peer")
    | "lost-voter" => return .lostVoter (← n "peer")
    | "election-started" => return .electionStarted
    | "vote-started" => return .voteStarted (← n "round")
    | "counted" => return (.counted (← n "peer") (← n "round") (← field j "no_vote")
        (← parseCount (← field j "result")))
    | "waiting" => return .waiting (← n "missing") (← n "members")
    | "election-timed-out" => return .electionTimedOut
    | "presumed" => return .presumed (← n "peer")
    | "sync-to" => return .syncTo (← field j "peer")
    | "protocol-to" => return .protocolTo (← field j "peer")
    | "delay" => return .delay (← n "attr") (← n "delay")
    | "crash" => return .crash (← n "node")
    | "daemon-crash" => return .daemonCrash (← n "node")
    | "hang" => return .hang (← n "node")
    | "resume" => return .resume (← n "node")
    | "partition" => return .partition (← field j "groups")
    | "merge" => return .merge
    | "sent" =>
      let election : Option String ← field j "election"
      let msg ← parseMsgKind (← field j "msg")
      if election.isSome && (msg matches .vote | .noVote) then
        throw "sent: a vote carries no state of the election"
      return .sent (← field j "to") msg (← election.mapM parseElection)
    | "delivered" => return .delivered (← n "peer") (← parseMsgKind (← field j "msg"))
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
  let span : Nat ← match j.getObjVal? "span" with
    | .ok _ => field j "span"
    | .error _ => pure 0
  let stopped : Bool ← match j.getObjVal? "stopped" with
    | .ok _ => field j "stopped"
    | .error _ => pure false
  pure { t, span, obs := ← parseKind j kind, stopped }

/-- The nodes an observation names. -/
def obsNodes {V : Type} : Obs V → List NodeId
  | .set _ h _ _ p | .same _ h _ p | .kept _ h _ _ p => [h, p]
  | .client _ _ h _ _ _ _ => [h]
  | .processed _ p | .newWriter p | .otherWriter p | .lostWriter p | .lostVoter p | .presumed p
  | .counted p _ _ _ | .delivered p _ => [p]
  | .syncTo p | .protocolTo p | .sent p _ _ => p.toList
  | .peer n _ | .crash n | .daemonCrash n | .hang n | .resume n => [n]
  | .partition g => g.flatten
  | .query _ h vs => h.toList ++ vs.map (·.1)
  | .alert _ _ | .timedOut _ | .gaveUp _ | .won | .electionStarted | .voteStarted _
  | .waiting _ _ | .electionTimedOut | .delay _ _ | .merge => []

/-- The attribute an observation names. -/
def obsAttr {V : Type} : Obs V → Option AttrId
  | .set a _ _ _ _ | .same a _ _ _ | .kept a _ _ _ _ | .client _ a _ _ _ _ _ | .delay a _
  | .query a _ _ => some a
  | .processed _ _ | .peer _ _ | .alert _ _ | .timedOut _ | .gaveUp _ | .won | .newWriter _
  | .otherWriter _ | .lostWriter _ | .lostVoter _ | .electionStarted | .voteStarted _
  | .counted _ _ _ _ | .waiting _ _ | .electionTimedOut | .presumed _ | .syncTo _
  | .protocolTo _ | .crash _ | .daemonCrash _ | .hang _ | .resume _ | .partition _ | .merge
  | .sent _ _ _ | .delivered _ _ => none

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
  for o in seqs.flatten do
    for n in obsNodes o.obs do
      unless n < nodes do throw s!"node {n} is not one of the trace's {nodes} nodes"
    for a in obsAttr o.obs do
      unless a ≤ attrs do throw s!"attribute {a} is not one of the trace's (0 to {attrs})"
  pure { nodes, attrs, protocol, seqs }

def kindJson : Kind → Json
  | .deliver n => Json.mkObj [("event", "deliver"), ("node", toJson n)]
  | .order n => Json.mkObj [("event", "order"), ("node", toJson n)]
  | .update n a h v w => Json.mkObj [("event", "update"), ("node", toJson n),
      ("attr", toJson a), ("host", toJson h), ("value", toJson v), ("wait", Attrd.syncJson w)]
  | .updateBoth n a h v d w => Json.mkObj [("event", "update-both"), ("node", toJson n),
      ("attr", toJson a), ("host", toJson h), ("value", toJson v), ("delay", toJson d),
      ("wait", Attrd.syncJson w)]
  | .updateDelay n a h d w => Json.mkObj [("event", "update-delay"), ("node", toJson n),
      ("attr", toJson a), ("host", toJson h), ("delay", toJson d), ("wait", Attrd.syncJson w)]
  | .dampen n a => Json.mkObj [("event", "dampen"), ("node", toJson n), ("attr", toJson a)]
  | .timeout n c => Json.mkObj [("event", "timeout"), ("node", toJson n), ("callid", toJson c)]
  | .giveUp n r => Json.mkObj [("event", "give-up"), ("node", toJson n), ("request", toJson r)]
  | .electionTimeout n => Json.mkObj [("event", "election-timeout"), ("node", toJson n)]
  | .crash n => Json.mkObj [("event", "crash"), ("node", toJson n)]
  | .boot n p => Json.mkObj [("event", "boot"), ("node", toJson n), ("part", toJson p)]
  | .connect n => Json.mkObj [("event", "connect"), ("node", toJson n)]
  | .start n => Json.mkObj [("event", "start"), ("node", toJson n)]
  | .hang n => Json.mkObj [("event", "hang"), ("node", toJson n)]
  | .resume n => Json.mkObj [("event", "resume"), ("node", toJson n)]
  | .partition p g => Json.mkObj [("event", "partition"), ("part", toJson p), ("group", toJson g)]
  | .merge a b => Json.mkObj [("event", "merge"), ("parts", toJson [a, b])]
  | .daemonCrash n => Json.mkObj [("event", "daemon-crash"), ("node", toJson n)]
  | .exit n => Json.mkObj [("event", "exit"), ("node", toJson n)]

/-- One kind of event for each constructor, to name them all in the count of a witness's
transitions. -/
def everyKind : List Kind :=
  [.deliver 0, .order 0, .update 0 0 0 none none, .updateBoth 0 0 0 none 0 none,
    .updateDelay 0 0 0 0 none, .timeout 0 0, .giveUp 0 0, .electionTimeout 0, .dampen 0 0, .crash 0,
    .boot 0 [], .connect 0, .start 0, .hang 0, .resume 0, .partition [] [], .merge [] [],
    .daemonCrash 0, .exit 0]
example (k : Kind) : everyKind.any (·.ctorIdx == k.ctorIdx) := by cases k <;> rfl
-- Every kind has a name of its own, so that no two are counted as one.
#guard
  let names := everyKind.map (Validate.kindName <| kindJson ·)
  names.eraseDups.length == names.length && !names.contains "?"

/-- The events of the run a witness replays with the validator `v` (without checking it). -/
def events (v : Validator State Kind Event Config) : State → Config → List (Move Kind) → List Json
  | _, _, [] => []
  | s, c, .skip i :: w => match (v.skip c s)[i]? with
    | some c' =>
      let what := if c'.pos.getLast? == c.pos.getLast? then "query" else "idle-fault"
      Json.mkObj [("event", what), ("at", toJson c'.pos)] :: events v s c' w
    | none => []
  | s, c, .step k i :: w => match (v.gen s k)[i]? with
    | some (e, t) => match v.step c s e t with
      | some c' => (toJson e).mergeObj (Json.mkObj [("at", toJson c'.pos)]) :: events v t c' w
      | none => []
    | none => []

def moveJson : Move Kind → Json
  | .step k i => Json.mkObj [("kind", kindJson k), ("index", toJson i)]
  | .skip i => Json.mkObj [("skip", toJson i)]

/-- Where a search stopped, for triage. Of the requests of clients, the transitions enabled
there list only those that the next observations show (`Config.clients`): the bounds of a
trace allow one for every value its clients set, with every attribute, host and delay, and
listing them all, each with its next state, takes gigabytes. -/
def furthestJson (tr : Trace) (x : State × Config) : List (String × Json) :=
  let (s, c) := x
  let ix := tr.index
  [("consumed", toJson ((validator tr).progress c)), ("positions", toJson c.pos),
   ("next", Json.arr ((List.range tr.seqs.length).map fun j => match c.head ix.rests j with
      | some o => (obsJson (toJson ·) o.obs).mergeObj (Json.mkObj [("t", toJson o.t)])
      | none => Json.null).toArray),
   ("state", toJson s),
   ("enabled", toJson ((kindsWith (c.clients tr.bounds tr s) tr.bounds s).flatMap
      ((validator tr).gen s) |>.map (·.1)))]

/-- The attrd model for `pcmk-model validate`. -/
def model : Validate.Model where
  run j maxConfigs checkGuide := do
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
        ("transitions", Validate.transitionsJson kindJson everyKind w),
        ("properties", Validate.judgedJson (·.pos) ((validator tr).judge properties s0 c0 w)),
        ("witness", Json.arr (w.map moveJson).toArray),
        ("events", Json.arr (events (validator tr) s0 c0 w).toArray)] ++
        match checkGuide with
        | some every =>
          let gaps := (validator tr).guideGapsAlong every 0 s0 c0 w
          [("guide_gaps", toJson (gaps.map kindJson))]
        | none => []), ok)
    | .rejected x n =>
      pure (Json.mkObj (head ++ [("result", Json.str "rejected"), ("configs", toJson n)] ++
        furthestJson tr x), true)
    | .inconclusive x n =>
      pure (Json.mkObj (head ++ [("result", Json.str "inconclusive"), ("configs", toJson n)] ++
        furthestJson tr x), true)

end PcmkVerif.Cli.AttrdTrace
