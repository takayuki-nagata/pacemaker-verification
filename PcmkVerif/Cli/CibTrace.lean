-- SPDX-License-Identifier: GPL-2.0-or-later
import Lean.Data.Json
import PcmkVerif.Model.Cib
import PcmkVerif.Cli.CibExplore
import PcmkVerif.Cli.Validate

/-!
# Traces of the CIB managers on the command line

The trace that `pcmk-model validate --model cib` reads (`PcmkVerif.Model.Cib.Trace`):

    {"nodes": 3, "pings": 40,
     "requests": [{"op": "patch", "changes": [{"key": K, "value": 7}, ...]},
                  {"op": "transaction", "requests": [[{"key": K, "value": null}], ...]}, ...],
     "sequences": [[OBS, ...], ..., [FAULT, ...]]}

where a patch may have `"needs"`, elements `{"key": K, "value": 7}` without which it changes nothing,
and `"strict": true` if it then fails; the trace may also have `"undigested": [K, ...]`, the keys
that stand for attributes that a digest leaves out, and `"rewrites": [[ms, ...], ...]`, for each node
the times of its writes to disk that left the version there, which only guide the search;

with keys `{"section": "status" | "configuration" | "cib", "id": n}` ("cib" for an attribute of the
element `cib` itself, but for `dc-uuid`, which is of "status"), a value `null` for a removed
element, versions as strings `"admin_epoch.epoch.num_updates"`, one sequence per node and then
the driver's (the nodes are numbered from 0 in that order, and a trace with an observation that
names another node cannot be read), and each observation an object with `"t"` (milliseconds), `"span"` (optional,
for a fault) and `"kind"`:

    forwarded {"request": i}            applied {"from": n, "request": i, "version": V}
    failed {"from": n, "request": i, "version": V}
    replaced {"from": n, "old": V, "new": V}   not-applied {"from": n, "new": V, "old": V}
        (applied and replaced also with "changes", as those of a request: what the node logged that
        it changed in its CIB)
    wrote {"version": V}    demoted {}    sync-failed {"host": n}
    digested {"from": n, "version": V, "digest": d}    differs {"from": n, "own": V, "other": V}
        (the digests as numbers, the same number for equal ones)
    set-dc {"dc": n}    answered {"dc": n}    offered {"dc": n, "member": n}    finalized {"dc": n, "host": n}
    partition {"groups": [[n, ...], ...]}    merge {"part": [n, ...]}
    crash {"node": n}   boot {"node": n}
-/

namespace PcmkVerif.Cli.CibTrace

open Lean (Json FromJson ToJson toJson fromJson?)
open PcmkVerif.Model.Cib PcmkVerif.Model.Validate PcmkVerif.Cli.CibExplore

/-- A field of an object. -/
def field {α : Type} [FromJson α] (j : Json) (k : String) : Except String α :=
  match j.getObjVal? k with
  | .ok v => match fromJson? v with
    | .ok x => pure x
    | .error e => throw s!"{k}: {e}"
  | .error _ => throw s!"missing {k}"

/-- Read a version `"a.e.n"`. -/
def parseVersion (s : String) : Except String Version :=
  match s.splitOn "." |>.map String.toInt? with
  | [some a, some e, some n] => pure ⟨a, e, n⟩
  | _ => throw s!"version: {s} is not admin_epoch.epoch.num_updates"

/-- A version field of an object. -/
def versionField (j : Json) (k : String) : Except String Version := do
  parseVersion (← field j k)

/-- Read a key. -/
def parseKey (j : Json) : Except String Key := do
  let sec : String ← field j "section"
  let (status, root) ← match sec with
    | "status" => pure (true, false)
    | "configuration" => pure (false, false)
    | "cib" => pure (true, true)
    | s => throw s!"key: unknown section {s}"
  pure { status, id := ← field j "id", root }

/-- Read the changes of a request. -/
def parseChanges (cs : List Json) : Except String (List (Key × Option Val)) :=
  cs.mapM fun c => do
    let k ← parseKey (← c.getObjVal? "key")
    let v : Option Val ← match c.getObjVal? "value" with
      | .ok .null => pure none
      | .ok _ => some <$> field c "value"
      | .error _ => throw "change: missing value"
    pure (k, v)

/-- Read a request of the trace. -/
def parseRequest (j : Json) : Except String Request := do
  let op : String ← field j "op"
  match op with
  | "patch" =>
    let needs : List Json ← match j.getObjVal? "needs" with
      | .ok _ => field j "needs"
      | .error _ => pure []
    let needs ← (← parseChanges needs).mapM fun
      | (k, some v) => pure (k, v)
      | (_, none) => throw "needs: an element without a value"
    let strict : Bool ← match j.getObjVal? "strict" with
      | .ok _ => field j "strict"
      | .error _ => pure false
    pure (.patch (← parseChanges (← field j "changes")) needs strict)
  | "transaction" =>
    let subs : List (List Json) ← field j "requests"
    .transaction <$> subs.mapM parseChanges
  | o => throw s!"request: unknown op {o}"

/-- Read an observation. -/
def parseObs (j : Json) : Except String Timed := do
  let t ← field j "t"
  let span : Nat ← match j.getObjVal? "span" with
    | .ok _ => field j "span"
    | .error _ => pure 0
  let kind : String ← field j "kind"
  let obs : Obs Nat ← match kind with
    | "forwarded" => .forwarded <$> field j "request"
    | "applied" => pure (.applied (← field j "from") (← field j "request") (← versionField j "version"))
    | "failed" => pure (.failed (← field j "from") (← field j "request") (← versionField j "version"))
    | "replaced" => pure (.replaced (← field j "from") (← versionField j "old") (← versionField j "new"))
    | "not-applied" =>
      pure (.notApplied (← field j "from") (← versionField j "new") (← versionField j "old"))
    | "set-dc" => .setDc <$> field j "dc"
    | "answered" => .answered <$> field j "dc"
    | "offered" => pure (.offered (← field j "dc") (← field j "member"))
    | "finalized" => pure (.finalized (← field j "dc") (← field j "host"))
    | "wrote" => .wrote <$> versionField j "version"
    | "demoted" => pure .demoted
    | "sync-failed" => .syncFailed <$> field j "host"
    | "digested" => pure (.digested (← field j "from") (← versionField j "version"))
    | "differs" => pure (.differs (← field j "from") (← versionField j "own") (← versionField j "other"))
    | "partition" => .partition <$> field j "groups"
    | "merge" => .merge <$> field j "part"
    | "crash" => .crash <$> field j "node"
    | "boot" => .boot <$> field j "node"
    | k => throw s!"unknown kind {k}"
  let changes ← match j.getObjVal? "changes" with
    | .ok _ =>
      unless kind == "applied" || kind == "replaced" do throw s!"changes of a {kind}"
      some <$> (parseChanges =<< field j "changes")
    | .error _ => pure none
  let digest ← if kind == "digested" then some <$> field j "digest" else pure none
  pure { t, span, obs, changes, digest }

/-- The nodes an observation names. -/
def obsNodes {R : Type} : Obs R → List NodeId
  | .applied n _ _ | .failed n _ _ | .replaced n _ _ | .notApplied n _ _ => [n]
  | .setDc n | .answered n | .syncFailed n | .crash n | .boot n => [n]
  | .digested n _ | .differs n _ _ => [n]
  | .offered d n | .finalized d n => [d, n]
  | .partition g => g.flatten
  | .merge p => p
  | .forwarded _ | .wrote _ | .demoted => []

/-- Read a trace and check what the model needs of it. -/
def parseTrace (j : Json) : Except String Trace := do
  let nodes ← field j "nodes"
  let pings ← field j "pings"
  let reqs : List Json ← field j "requests"
  let requests ← reqs.mapM parseRequest
  let seqs : List (List Json) ← field j "sequences"
  unless seqs.length == nodes + 1 do throw "sequences: one per node and the driver's"
  let seqs ← seqs.mapM (·.mapM parseObs)
  for s in seqs do
    unless (s.zip s.tail).all (fun (a, b) => a.t ≤ b.t) do
      throw "sequences: times must not decrease within a sequence"
  for o in seqs.flatten do
    for n in obsNodes o.obs do
      unless n < nodes do throw s!"node {n} is not one of the trace's {nodes} nodes"
    match o.obs with
    | .forwarded i | .applied _ i _ | .failed _ i _ =>
      unless i < requests.length do throw s!"request {i} is not in the trace's requests"
    | _ => pure ()
  let undigested ← match j.getObjVal? "undigested" with
    | .ok _ => (← field (α := List Json) j "undigested").mapM parseKey
    | .error _ => pure []
  let rewrites ← match j.getObjVal? "rewrites" with
    | .ok _ => field j "rewrites"
    | .error _ => pure []
  pure { nodes, requests, pings, seqs, undigested, rewrites }

/-- An observation as JSON. -/
def obsJson {R : Type} (req : R → Json) : Obs R → Json
  | .forwarded i => Json.mkObj [("kind", "forwarded"), ("request", toJson i)]
  | .applied s r v => Json.mkObj [("kind", "applied"), ("from", toJson s), ("request", req r),
      ("version", versionJson v)]
  | .failed s r v => Json.mkObj [("kind", "failed"), ("from", toJson s), ("request", req r),
      ("version", versionJson v)]
  | .replaced s o n => Json.mkObj [("kind", "replaced"), ("from", toJson s),
      ("old", versionJson o), ("new", versionJson n)]
  | .notApplied s n o => Json.mkObj [("kind", "not-applied"), ("from", toJson s),
      ("new", versionJson n), ("old", versionJson o)]
  | .setDc d => Json.mkObj [("kind", "set-dc"), ("dc", toJson d)]
  | .answered d => Json.mkObj [("kind", "answered"), ("dc", toJson d)]
  | .offered d m => Json.mkObj [("kind", "offered"), ("dc", toJson d), ("member", toJson m)]
  | .finalized d h => Json.mkObj [("kind", "finalized"), ("dc", toJson d), ("host", toJson h)]
  | .wrote v => Json.mkObj [("kind", "wrote"), ("version", versionJson v)]
  | .demoted => Json.mkObj [("kind", "demoted")]
  | .syncFailed h => Json.mkObj [("kind", "sync-failed"), ("host", toJson h)]
  | .digested s v => Json.mkObj [("kind", "digested"), ("from", toJson s),
      ("version", versionJson v)]
  | .differs s o v => Json.mkObj [("kind", "differs"), ("from", toJson s),
      ("own", versionJson o), ("other", versionJson v)]
  | .partition g => Json.mkObj [("kind", "partition"), ("groups", toJson g)]
  | .merge p => Json.mkObj [("kind", "merge"), ("part", toJson p)]
  | .crash n => Json.mkObj [("kind", "crash"), ("node", toJson n)]
  | .boot n => Json.mkObj [("kind", "boot"), ("node", toJson n)]

/-- A kind of event as JSON. -/
def kindJson : Kind → Json
  | .deliver n => Json.mkObj [("event", "deliver"), ("node", toJson n)]
  | .order n => Json.mkObj [("event", "order"), ("node", toJson n)]
  | .modify n k v => Json.mkObj [("event", "modify"), ("node", toJson n), ("key", keyJson k),
      ("value", toJson v)]
  | .replace n k v b => Json.mkObj [("event", "replace"), ("node", toJson n),
      ("key", keyJson k), ("value", toJson v), ("admin_epoch_bump", toJson b)]
  | .daemon n i => Json.mkObj [("event", "daemon"), ("node", toJson n), ("request", toJson i)]
  | .reelect d => Json.mkObj [("event", "reelect"), ("dc", toJson d)]
  | .ping n => Json.mkObj [("event", "ping"), ("node", toJson n)]
  | .write n => Json.mkObj [("event", "write"), ("node", toJson n)]
  | .elect n => Json.mkObj [("event", "elect"), ("node", toJson n)]
  | .demote n => Json.mkObj [("event", "demote"), ("node", toJson n)]
  | .answer n d => Json.mkObj [("event", "answer"), ("node", toJson n), ("dc", toJson d)]
  | .offer d m => Json.mkObj [("event", "offer"), ("dc", toJson d), ("node", toJson m)]
  | .finalize d => Json.mkObj [("event", "finalize"), ("dc", toJson d)]
  | .reoffer d n => Json.mkObj [("event", "reoffer"), ("dc", toJson d), ("node", toJson n)]
  | .syncLate d => Json.mkObj [("event", "sync-late"), ("dc", toJson d)]
  | .crash n => Json.mkObj [("event", "crash"), ("node", toJson n)]
  | .boot n p offers => Json.mkObj ([("event", toJson "boot"), ("node", toJson n),
      ("part", toJson p)] ++
      match offers with
      | some r => [("reoffer", toJson r)]
      | none => [])
  | .partition p g => Json.mkObj [("event", "partition"), ("part", toJson p), ("group", toJson g)]
  | .merge a b offers => Json.mkObj ([("event", toJson "merge"), ("parts", toJson [a, b])] ++
      match offers with
      | some r => [("reoffer", toJson r)]
      | none => [])

def moveJson : Move Kind → Json
  | .step k i => Json.mkObj [("kind", kindJson k), ("index", toJson i)]
  | .skip i => Json.mkObj [("skip", toJson i)]

/-- One kind of event for each constructor, to name them all in the count of a witness's
transitions. -/
def everyKind : List Kind :=
  [.deliver 0, .order 0, .modify 0 ⟨true, 0, false⟩ 0, .replace 0 ⟨true, 0, false⟩ 0 false,
    .daemon 0 0, .reelect 0, .ping 0, .write 0, .elect 0, .demote 0, .answer 0 0, .offer 0 0, .finalize 0,
    .reoffer 0 0, .syncLate 0, .crash 0, .boot 0 [] none, .partition [] [], .merge [] []]
example (k : Kind) : everyKind.any (·.ctorIdx == k.ctorIdx) := by cases k <;> rfl
-- Every kind has a name of its own, so that no two are counted as one.
#guard
  let names := everyKind.map (Validate.kindName <| kindJson ·)
  names.eraseDups.length == names.length && !names.contains "?"

/-- The events of the run a witness replays with the validator `v` (without checking it). -/
def events (v : Validator State Kind Event Config) : State → Config → List (Move Kind) → List Json
  | _, _, [] => []
  | _, _, .skip _ :: _ => []  -- the validator of the CIB managers offers no skips
  | s, c, .step k i :: w => match (v.gen s k)[i]? with
    | some (e, t) => match v.step c s e t with
      | some c' => (toJson e).mergeObj (Json.mkObj [("at", toJson c'.pos)]) :: events v t c' w
      | none => []
    | none => []

/-- Where a search stopped, for triage. -/
def furthestJson (tr : Trace) (x : State × Config) : List (String × Json) :=
  let (s, c) := x
  [("consumed", toJson ((validator tr).progress c)), ("positions", toJson c.pos),
   ("next", Json.arr ((List.range tr.seqs.length).map fun j => match c.head tr j with
      | some o => (obsJson (toJson ·) o.obs).mergeObj (Json.mkObj ([("t", toJson o.t)] ++
          (o.changes.map fun cs => ("changes", changesJson cs)).toList ++
          (o.digest.map fun d => ("digest", toJson d)).toList))
      | none => Json.null).toArray),
   ("state", toJson s),
   ("enabled", toJson ((kinds tr.bounds s).map kindJson))]

/-- Whether no join is under way that only a trace's run has: no node whose controller is still to
start (`State.starting`), and none that answered a DC which has not taken the answer yet
(`Node.answers`). `State.settled` knows neither, as the runs of an exploration have none. -/
def noJoinAhead (s : State) : Bool :=
  s.starting.isEmpty && s.nodes.all fun n => n.status != .running || n.answers.isEmpty

/-- The properties to judge on the run that explains a trace. `agreement` and `converges` are about
settled states, and say nothing of those with a join ahead (`noJoinAhead`). They run the
model on from a state by rounds of digests, and for each step of these list all its events
(`next`), to take one that orders or delivers a message or fires the timer for digests. The
requests of the daemons that are still to come, thousands in a trace, are none of these, so they
are left out of the state, which changes no answer. -/
def judged (tr : Trace) : List (Model.Explore.Property State Event) :=
  let still (s : State) : State := { s with budget := { s.budget with daemon := [] } }
  (properties tr.bounds).map fun p =>
    { p with
      state := fun s => !noJoinAhead s || p.state (still s),
      applies := fun s => noJoinAhead s && p.applies (still s) }

/-- How many digests the run of a witness found to differ though the CIBs are alike in the model
(`Bounds.reorders`). -/
def reordered (tr : Trace) (s0 : State) (w : List (Move Kind)) : Nat :=
  let v := validator tr  -- once: it reads the whole trace
  let last := w.foldl (fun s m => match m with
    | .step k i => ((v.gen s k)[i]?.map (·.2)).getD s
    | .skip _ => s) s0
  s0.budget.reorders - last.budget.reorders

/-- The CIB model for `pcmk-model validate`. -/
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
        ("reordered", toJson (reordered tr s0 w)),
        ("transitions", Validate.transitionsJson kindJson everyKind w),
        ("properties", Validate.judgedJson (·.pos) ((validator tr).judge (judged tr) s0 c0 w)),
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

end PcmkVerif.Cli.CibTrace
