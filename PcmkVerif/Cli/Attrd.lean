-- SPDX-License-Identifier: GPL-2.0-or-later
import Lean.Data.Json
import PcmkVerif.Model.Attrd
import PcmkVerif.Cli.Explore

/-!
# `pcmk-model explore --model attrd`

The bounds (`coverage/README.md`) of an exploration of `PcmkVerif.Model.Attrd`:

    {"nodes": n, "depth": d, "client_ops": c, "delay_ops": k, "give_ups": g, "attrs": a,
     "faults": {"crash-reboot": k, "hang": k, "partition": k, "daemon-crash": k, "delay": 1}}

`nodes` (default 3), `client_ops` (2), `delay_ops` (requests that change only the write delay,
0) and `attrs` (1) size the model; with `delay_ops`, every request may also set a write delay,
of 0 or 1 second, and without, no attribute has one (so a change from one delay to another,
neither of them 0, is never explored); `give_ups` (0) is how many waiting clients may close
their connections without an answer; `depth` (12) is the number of steps. Each fault is
allowed as often as given (default 0). `delay` is not a budget: the model always interleaves
deliveries with every other step, so it may only be given as 1, to record that.
-/

namespace PcmkVerif.Cli.Attrd

open Lean (Json ToJson toJson)
open PcmkVerif.Model.Attrd

def syncJson : Option SyncPoint → Json
  | none => Json.str "no"
  | some .local => Json.str "local"
  | some .cluster => Json.str "cluster"

def valueXmlJson (v : ValueXml) : Json :=
  Json.mkObj [("attr", toJson v.attr), ("host", toJson v.host), ("value", toJson v.value),
    ("delay", toJson v.delay)]

def msgJson : Msg → Json
  | .update body' callid sync confirm writer =>
    let body := match body' with
      | .single v => [("value", valueXmlJson v)]
      | .children cs => [("children", Json.arr (cs.map fun (n, v) =>
          Json.mkObj [("element", toJson n), ("value", valueXmlJson v)]).toArray)]
      | .allHosts a v => [("all_hosts", Json.mkObj [("attr", toJson a), ("value", toJson v)])]
      | .both v => [("value", valueXmlJson v)]
      | .delay a h d => [("delay", Json.mkObj [("attr", toJson a), ("host", toJson h),
          ("delay", toJson d)])]
    let task := match body' with
      | .both _ => "update-both" | .delay .. => "update-delay" | _ => "update"
    Json.mkObj ([("task", Json.str task)] ++ body ++ [("callid", toJson callid),
      ("wait", syncJson sync), ("confirm", toJson confirm), ("writer", toJson writer)])
  | .syncResponse values writer =>
    Json.mkObj [("task", Json.str "sync-response"),
      ("values", Json.arr (values.map valueXmlJson).toArray), ("writer", toJson writer)]
  | .confirm callid writer =>
    Json.mkObj [("task", Json.str "confirm"), ("callid", toJson callid), ("writer", toJson writer)]
  | .vote r => Json.mkObj [("task", Json.str "vote"), ("round", toJson r)]
  | .noVote r => Json.mkObj [("task", Json.str "no-vote"), ("round", toJson r)]

def deliveryJson : Delivery → Json
  | .msg src m direct => Json.mkObj ([("from", toJson src), ("message", msgJson m)] ++
      if direct then [("direct", toJson true)] else [])
  | .joined p => Json.mkObj [("joined", toJson p)]
  | .lost p => Json.mkObj [("lost", toJson p)]

def actionJson : Action → Json
  | .deliver n d => Json.mkObj [("event", "deliver"), ("node", toJson n), ("delivery", deliveryJson d)]
  | .order n => Json.mkObj [("event", "order"), ("node", toJson n)]
  | .update n a h v w => Json.mkObj [("event", "update"), ("node", toJson n), ("attr", toJson a),
      ("host", toJson h), ("value", toJson v), ("wait", syncJson w)]
  | .updateBoth n a h v d w => Json.mkObj [("event", "update-both"), ("node", toJson n),
      ("attr", toJson a), ("host", toJson h), ("value", toJson v), ("delay", toJson d),
      ("wait", syncJson w)]
  | .updateDelay n a h d w => Json.mkObj [("event", "update-delay"), ("node", toJson n),
      ("attr", toJson a), ("host", toJson h), ("delay", toJson d), ("wait", syncJson w)]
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

instance : ToJson Event where
  toJson e := (actionJson e.action).mergeObj (Json.mkObj ([("answers", Json.arr (e.acks.map
    fun (r, ok) => Json.mkObj [("request", toJson r), ("ok", toJson ok)]).toArray)] ++
    (if e.dropped.isEmpty then [] else [("dropped", Json.arr (e.dropped.map
      fun (n, k) => Json.mkObj [("node", toJson n), ("messages", toJson k)]).toArray)]) ++
    if e.choice then [("choice", toJson true)] else []))

def electionName : Election → String
  | .none => "none" | .inProgress => "in-progress" | .lost => "lost" | .won => "won"

def statusName : Status → String
  | .running => "running" | .hung => "hung" | .down => "down" | .joining => "joining"
  | .connected => "connected" | .failed => "failed"

instance : ToJson State where
  toJson s := Json.mkObj [
    ("nodes", Json.arr (s.nodes.map fun n => Json.mkObj [
      ("status", Json.str (statusName n.status)),
      ("values", Json.arr (n.values.map fun e => Json.mkObj [("attr", toJson e.attr),
        ("host", toJson e.host), ("value", toJson e.value.current),
        ("from_peer", toJson e.value.fromPeer)]).toArray),
      ("attrs", toJson n.attrs),
      ("delays", Json.arr (n.delays.map fun (a, d) => toJson [a, d]).toArray),
      ("timers", toJson n.timers),
      ("writer", toJson n.writer), ("election", Json.str (electionName n.election)),
      ("round", toJson n.round), ("voted", toJson n.voted), ("peers", toJson n.peers),
      ("protocol_peers", toJson n.protocolPeers),
      ("waitlist", Json.arr (n.waitlist.map fun w => Json.mkObj [("key", toJson w.key),
        ("wait", syncJson (some w.syncPoint)), ("request", toJson w.request)]).toArray),
      ("expected", Json.arr (n.expected.map fun e => Json.mkObj [("callid", toJson e.callid),
        ("respondents", toJson e.respondents), ("request", toJson e.request)]).toArray),
      ("inbox", Json.arr (n.inbox.map deliveryJson).toArray),
      ("outbox", Json.arr (n.outbox.map fun (d, m) =>
        Json.mkObj [("to", toJson d), ("message", msgJson m)]).toArray)]).toArray),
    ("parts", toJson s.parts), ("views", toJson s.views),
    ("requests", Json.arr (s.requests.map fun r => Json.mkObj [("id", toJson r.id),
      ("node", toJson r.origin), ("attr", toJson r.attr), ("host", toJson r.host),
      ("value", toJson r.value), ("wait", syncJson r.wait), ("delay", toJson r.delay),
      ("stable", toJson r.stable)]).toArray),
    ("undefined_behaviour", toJson s.ub)]

/-- The faults the model knows, with their setters in the bounds. -/
def faultKeys : List (String × (Bounds → Nat → Bounds)) :=
  [("crash-reboot", fun b n => { b with crashReboot := n }),
   ("hang", fun b n => { b with hang := n }),
   ("partition", fun b n => { b with partition := n }),
   ("daemon-crash", fun b n => { b with daemonCrash := n })]

/-- The budget of the fault named `k` in `b`. -/
def budget (b : Bounds) : String → Nat
  | "crash-reboot" => b.crashReboot
  | "hang" => b.hang
  | "partition" => b.partition
  | "daemon-crash" => b.daemonCrash
  | _ => 0

/-- Read the bounds: the model's sizes and budgets, and the depth. -/
def parseBounds (j : Json) : Except String (Bounds × Nat) := do
  let .obj kvs := j | throw "bounds: an object is required"
  for (k, _) in kvs.toArray do
    unless k ∈ ["nodes", "depth", "client_ops", "delay_ops", "give_ups", "attrs", "faults"] do
      throw s!"bounds: unknown key {k}"
  let nodes ← Explore.boundNat j "nodes" 3
  let attrs ← Explore.boundNat j "attrs" 1
  let clientOps ← Explore.boundNat j "client_ops" 2
  let delayOps ← Explore.boundNat j "delay_ops" 0
  let giveUps ← Explore.boundNat j "give_ups" 0
  let depth ← Explore.boundNat j "depth" 12
  let delays := if delayOps = 0 then [] else [0, 1]
  let mut b : Bounds := { nodes, attrs, clientOps, delayOps, delays, giveUps }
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

/-- The attrd model for `pcmk-model explore`. -/
def model : Explore.Model where
  properties := properties.map (·.name)
  run bounds selected maxStates := do
    let (b, depth) ← parseBounds bounds
    let props := properties.filter (selected.contains ·.name)
    -- Delay is the interleaving itself, always explored.
    let faults := ("delay", 1) :: (faultKeys.map fun (k, _) => (k, budget b k)).filter (·.2 != 0)
    let used := Json.mkObj [("nodes", toJson b.nodes), ("attrs", toJson b.attrs),
      ("client_ops", toJson b.clientOps), ("delay_ops", toJson b.delayOps),
      ("give_ups", toJson b.giveUps), ("depth", toJson depth),
      ("faults", Json.mkObj (faults.map fun (k, n) => (k, toJson n)))]
    pure (Json.mkObj [("bounds", used)] |>.mergeObj
      (Explore.resultJson (Model.Explore.explore (system b) props depth maxStates)))

end PcmkVerif.Cli.Attrd
