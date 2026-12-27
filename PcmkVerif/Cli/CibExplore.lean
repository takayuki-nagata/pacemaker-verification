-- SPDX-License-Identifier: GPL-2.0-or-later
import Lean.Data.Json
import PcmkVerif.Model.Cib
import PcmkVerif.Cli.Explore

/-!
# `pcmk-model explore --model cib`

The bounds (`coverage/README.md`) of an exploration of the copies of the CIB
(`PcmkVerif.Model.Cib.Cluster`):

    {"nodes": n, "depth": d, "config_keys": k, "status_keys": k, "modifies": m,
     "replaces": r, "pings": p, "faults": {"crash-reboot": k, "partition": k, "delay": 1}}

`nodes` (default 3), `config_keys` (1) and `status_keys` (1) size the model: the elements of
the configuration and status sections that clients set; `modifies` (2) and `replaces` (0) are
how many `cibadmin --modify` and `--replace` requests clients make, each setting a value of
its own; `pings` (1) is how many times the primaries' timers for digests may fire (the
property `agreement` takes further rounds of its own, `PcmkVerif.Model.Cib.Properties`);
`depth` (12) is the number of steps. Each fault is allowed as often as given (default 0);
merges are always possible. `delay` is not a budget: the model always interleaves deliveries
with every other step, so it may only be given as 1, to record that.

Versions are written as `"admin_epoch.epoch.num_updates"`, as Pacemaker logs them.
-/

namespace PcmkVerif.Cli.CibExplore

open Lean (Json ToJson toJson)
open PcmkVerif.Model.Cib

def versionJson (v : Version) : Json :=
  Json.str s!"{v.adminEpoch}.{v.epoch}.{v.numUpdates}"

def keyJson (k : Key) : Json :=
  let sec := if k.root then "cib" else if k.status then "status" else "configuration"
  Json.mkObj [("section", Json.str sec), ("id", toJson k.id)]

def cibJson (c : Cib) : Json :=
  Json.mkObj [("version", versionJson c.version),
    ("content", Json.arr (c.content.map fun (k, v) =>
      Json.mkObj [("key", keyJson k), ("value", toJson v)]).toArray)]

def changesJson (cs : List (Key × Option Val)) : Json :=
  Json.arr (cs.map fun (k, v) => Json.mkObj [("key", keyJson k), ("value", toJson v)]).toArray

def requestJson : Request → Json
  | .modify k v => Json.mkObj [("op", "modify"), ("key", keyJson k), ("value", toJson v)]
  | .replace c => Json.mkObj [("op", "replace"), ("cib", cibJson c)]
  | .patch cs needs strict => Json.mkObj ([("op", toJson "patch"), ("changes", changesJson cs)] ++
      (if needs.isEmpty then [] else
        [("needs", changesJson (needs.map fun (k, v) => (k, some v)))]) ++
      if strict then [("strict", toJson true)] else [])
  | .transaction subs => Json.mkObj [("op", "transaction"),
      ("requests", Json.arr (subs.map changesJson).toArray)]

def msgJson : Msg → Json
  | .request r => Json.mkObj [("task", "request"), ("request", requestJson r)]
  | .syncToAll h held => Json.mkObj [("task", "sync-to-all"), ("host", toJson h),
      ("held", Json.arr (held.map fun (m, v) =>
        Json.mkObj [("node", toJson m), ("version", versionJson v)]).toArray)]
  | .replace c => Json.mkObj [("task", "replace"), ("cib", cibJson c)]
  | .ping seq => Json.mkObj [("task", "ping"), ("seq", toJson seq)]
  | .pong seq c => Json.mkObj [("task", "pong"), ("seq", toJson seq), ("cib", cibJson c)]

def deliveryJson : Delivery → Json
  | .msg src m direct => Json.mkObj ([("from", toJson src), ("message", msgJson m)] ++
      if direct then [("direct", toJson true)] else [])
  | .change => Json.mkObj [("change", toJson true)]

def noteJson : Note → Json
  | .replaced src old new => Json.mkObj [("note", "replaced"), ("from", toJson src),
      ("old", versionJson old), ("new", versionJson new)]
  | .notApplied src new old => Json.mkObj [("note", "not-applied"), ("from", toJson src),
      ("new", versionJson new), ("old", versionJson old)]
  | .setDc dc => Json.mkObj [("note", "set-dc"), ("dc", toJson dc)]
  | .applied src ver => Json.mkObj [("note", "applied"), ("from", toJson src),
      ("version", versionJson ver)]
  | .answered dc => Json.mkObj [("note", "answered"), ("dc", toJson dc)]
  | .offered dc m => Json.mkObj [("note", "offered"), ("dc", toJson dc), ("member", toJson m)]
  | .finalized dc h => Json.mkObj [("note", "finalized"), ("dc", toJson dc), ("host", toJson h)]
  | .failed src ver => Json.mkObj [("note", "failed"), ("from", toJson src),
      ("version", versionJson ver)]
  | .wrote ver => Json.mkObj [("note", "wrote"), ("version", versionJson ver)]
  | .differs s o v => Json.mkObj [("note", "differs"), ("from", toJson s),
      ("own", versionJson o), ("other", versionJson v)]

def actionJson : Action → Json
  | .deliver n d => Json.mkObj [("event", "deliver"), ("node", toJson n),
      ("delivery", deliveryJson d)]
  | .order n => Json.mkObj [("event", "order"), ("node", toJson n)]
  | .modify n k v => Json.mkObj [("event", "modify"), ("node", toJson n), ("key", keyJson k),
      ("value", toJson v)]
  | .replace n k v b => Json.mkObj [("event", "replace"), ("node", toJson n),
      ("key", keyJson k), ("value", toJson v), ("admin_epoch_bump", toJson b)]
  | .daemon n r => Json.mkObj [("event", "daemon"), ("node", toJson n),
      ("request", requestJson r)]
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

instance : ToJson Event where
  toJson e := (actionJson e.action).mergeObj (Json.mkObj (
    (if e.dropped.isEmpty then [] else [("dropped", Json.arr (e.dropped.map
      fun (n, k) => Json.mkObj [("node", toJson n), ("messages", toJson k)]).toArray)]) ++
    (if e.notes.isEmpty then [] else [("notes", Json.arr (e.notes.map noteJson).toArray)])))

def joinJson (j : Join) : Json :=
  Json.mkObj [("members", toJson j.members),
    ("offered", Json.arr (j.offered.map fun (n, v) =>
      Json.mkObj [("node", toJson n), ("version", versionJson v)]).toArray),
    ("best", match j.best with
      | some (n, v) => Json.mkObj [("node", toJson n), ("version", versionJson v)]
      | none => Json.null),
    ("finalized", toJson j.finalized),
    ("sync_from", toJson j.syncFrom)]

instance : ToJson State where
  toJson s := Json.mkObj [
    ("nodes", Json.arr (s.nodes.map fun n => Json.mkObj [
      ("status", Json.str (match n.status with | .running => "running" | .down => "down")),
      ("cib", cibJson n.cib), ("disk", cibJson n.disk), ("dirty", toJson n.dirty),
      ("primary", toJson n.primary), ("ping_seq", toJson n.pingSeq),
      ("ping_modified", toJson n.pingModified), ("dc", toJson n.dc),
      ("join", match n.join with | some j => joinJson j | none => Json.null),
      ("late_syncs", toJson n.lateSyncs),
      ("answers", Json.arr (n.answers.map fun (d, v) =>
        Json.mkObj [("dc", toJson d), ("version", versionJson v)]).toArray),
      ("refused", toJson n.refused),
      ("inbox", Json.arr (n.inbox.map deliveryJson).toArray),
      ("outbox", Json.arr (n.outbox.map fun (d, m) =>
        Json.mkObj [("to", toJson d), ("message", msgJson m)]).toArray)]).toArray),
    ("parts", toJson s.parts), ("unjoined", toJson s.unjoined), ("starting", toJson s.starting),
    ("requests", toJson s.requests),
    ("budget", Json.mkObj [("modifies", toJson s.budget.modifies),
      ("replaces", toJson s.budget.replaces), ("pings", toJson s.budget.pings),
      ("crash-reboot", toJson s.budget.crashReboot),
      ("partition", toJson s.budget.partition)])]

/-- The faults the model knows, with their setters in the bounds. -/
def faultKeys : List (String × (Bounds → Nat → Bounds)) :=
  [("crash-reboot", fun b n => { b with crashReboot := n }),
   ("partition", fun b n => { b with partition := n })]

/-- The budget of the fault named `k` in `b`. -/
def budget (b : Bounds) : String → Nat
  | "crash-reboot" => b.crashReboot
  | "partition" => b.partition
  | _ => 0

/-- Read the bounds: the model's sizes and budgets, and the depth. -/
def parseBounds (j : Json) : Except String (Bounds × Nat) := do
  let .obj kvs := j | throw "bounds: an object is required"
  for (k, _) in kvs.toArray do
    unless k ∈ ["nodes", "depth", "config_keys", "status_keys", "modifies", "replaces", "pings",
        "faults"] do
      throw s!"bounds: unknown key {k}"
  let nodes ← Explore.boundNat j "nodes" 3
  let configKeys ← Explore.boundNat j "config_keys" 1
  let statusKeys ← Explore.boundNat j "status_keys" 1
  let modifies ← Explore.boundNat j "modifies" 2
  let replaces ← Explore.boundNat j "replaces" 0
  let pings ← Explore.boundNat j "pings" 1
  let depth ← Explore.boundNat j "depth" 12
  let mut b : Bounds := { nodes, configKeys, statusKeys, modifies, replaces, pings }
  match j.getObjVal? "faults" with
  | .error _ => pure ()
  | .ok f@(.obj fs) =>
    for (k, _) in fs.toArray do
      let n ← Explore.boundNat f k 0
      if k == "delay" then
        unless n == 1 do throw "bounds: faults.delay may only be 1 (always modelled)"
      else match faultKeys.lookup k with
        | some setter => b := setter b n
        | none => throw s!"bounds: unknown fault {k}"
  | .ok _ => throw "bounds: faults must be an object"
  pure (b, depth)

/-- The names of the properties, as `properties` names them for any bounds. -/
def propertyNames : List String := (properties {}).map (·.name)

/-- The names do not depend on the bounds, so `--properties` selects among the properties that
run. -/
theorem propertyNames_eq (b : Bounds) : (properties b).map (·.name) = propertyNames := by
  simp only [propertyNames, properties, List.map]

/-- The CIB model for `pcmk-model explore`. -/
def model : Explore.Model where
  properties := propertyNames
  run bounds selected maxStates := do
    let (b, depth) ← parseBounds bounds
    let props := (properties b).filter (selected.contains ·.name)
    -- Delay is the interleaving itself, always explored.
    let faults := ("delay", 1) :: (faultKeys.map fun (k, _) => (k, budget b k)).filter (·.2 != 0)
    let used := Json.mkObj [("nodes", toJson b.nodes), ("config_keys", toJson b.configKeys),
      ("status_keys", toJson b.statusKeys), ("modifies", toJson b.modifies),
      ("replaces", toJson b.replaces), ("pings", toJson b.pings), ("depth", toJson depth),
      ("faults", Json.mkObj (faults.map fun (k, n) => (k, toJson n)))]
    pure (Json.mkObj [("bounds", used)] |>.mergeObj
      (Explore.resultJson (Model.Explore.explore (system b) props depth maxStates)))

end PcmkVerif.Cli.CibExplore
