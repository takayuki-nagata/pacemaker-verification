-- SPDX-License-Identifier: GPL-2.0-or-later
import Lean.Data.Json
import PcmkVerif.Model.Controld
import PcmkVerif.Cli.Explore

/-!
# `pcmk-model explore --model controld`

The bounds (`coverage/README.md`) of an exploration of a cluster of controllers
(`PcmkVerif.Model.Controld.Cluster`):

    {"nodes": n, "depth": d, "cold": 0, "joint_views": 0, "early_timers": t,
     "cib_failures": f, "transitions": r, "cpu_ticks": c, "changes": m,
     "resource": 0, "moves": v, "scheduler_restarts": w, "erases": e, "standbys": y,
     "removed": 0, "removals": q,
     "fencing": 0, "fence_attempts": 10, "two_node": 0, "fence_requests": g, "fence_failures": h,
     "late_news": l, "stays_off": 0,
     "faults": {"partition": k, "crash-reboot": k, "daemon-crash": k, "delay": 1}}

`nodes` (default 2) is the number of nodes, and `depth` (12) that of steps. The others are 0 by
default. With `cold` 1, a run begins before any controller was started, else in a cluster that has
settled. With `joint_views` 1, a change of the membership comes to a controller right after that of
the process group. With `resource` 1, there is a resource, and the transitions have contents. With
`fencing` 1, which needs that, nodes are fenced; `fence_attempts` (10 then, and else 0) is
`stonith-max-attempts`, and with `stays_off` 1 a node that was fenced does not come back. With
`two_node` 1, for two nodes, each has quorum alone (`PcmkVerif.Model.Controld.Bounds`). The other
numbers are how often each event may happen (`PcmkVerif.Model.Controld.Budget`). `delay` is always
modelled, so it may only be given as 1, to record that.
-/

namespace PcmkVerif.Cli.ControldExplore

open Lean (Json ToJson toJson)
open PcmkVerif.Model.Controld

/-- The last component of the name of a constructor, and its arguments, as `Repr` writes them. -/
def shown {α : Type} [Repr α] (a : α) : String :=
  let words := ((toString (repr a)).splitOn "\n").map (·.trimAscii.toString)
  (" ".intercalate words).replace "PcmkVerif.Model.Controld." "" |>.replace "PcmkVerif.Model." ""

instance : ToJson Event where
  toJson e := Json.mkObj ([("event", toJson (shown e.action))] ++
    (if e.lossRecent then [("loss_recent", toJson true)] else []) ++
    (if e.dropped.isEmpty then [] else [("dropped", Json.arr (e.dropped.map
      fun (n, k) => Json.mkObj [("node", toJson n), ("messages", toJson k)]).toArray)]) ++
    (if e.began.isEmpty then [] else [("began", toJson (e.began.map shown))]) ++
    (if e.ordered.isEmpty then [] else [("ordered", toJson (e.ordered.map shown))]) ++
    (if e.counted.isEmpty then [] else [("counted", toJson (e.counted.map shown))]) ++
    (if e.undefined then [("undefined", toJson true)] else []) ++
    (if e.outOfFuel then [("out_of_fuel", toJson true)] else []))

def memberJson (m : Member) : Json :=
  let c := m.ctl
  if c.exited then
    Json.mkObj [("controller", toJson "gone"), ("in_group", toJson m.joined),
      ("stays_down", toJson c.staysDown), ("dc_uuid", toJson m.dcUuid)]
  else Json.mkObj [
    ("state", toJson (shown c.state)), ("dc", toJson c.dc), ("dc_name", toJson c.dcName),
    ("peers", Json.arr (c.peers.map fun p => Json.mkObj [("member", toJson p.member),
      ("online", toJson p.online), ("join", toJson (shown p.join))]).toArray),
    ("election", toJson (shown c.election)), ("join_id", toJson c.joinId),
    ("graph", toJson (shown c.graph)), ("queue", toJson (c.queue.map shown)),
    ("actions", toJson (c.acts.map shown)), ("timers", toJson (m.timers.map shown)),
    ("query", toJson c.query), ("syncs", toJson c.syncs), ("records", toJson c.records),
    ("inbox", toJson (m.inbox.map shown)), ("views", toJson (m.views.map shown)),
    ("outbox", toJson (m.outbox.map shown)), ("epoch", toJson m.version.epoch),
    ("dc_uuid", toJson m.dcUuid), ("rank", toJson m.rank), ("cpu", toJson m.cpu)]

instance : ToJson Cluster where
  toJson s := Json.mkObj [("nodes", Json.arr (s.members.map memberJson).toArray),
    ("parts", toJson s.parts)] |>.mergeObj (match s.removal with
      | none => Json.mkObj []
      | some r => Json.mkObj [("removal", toJson (shown r)), ("listed", toJson (s.members.map (·.nodes))),
          ("known", toJson (s.members.map fun m => m.ctl.peers.map (·.known)))]) |>.mergeObj <| if !s.resource then Json.mkObj [] else
      Json.mkObj [("resource", Json.arr (s.members.map fun m => Json.mkObj
        [("engine", toJson (shown m.ctl.te)), ("executor", toJson (shown m.exec)),
         ("records", toJson (m.records.map shown)), ("graphs", toJson m.graphs)]).toArray)] |>.mergeObj <|
      if s.fences.isNone then Json.mkObj [] else
        Json.mkObj [("fencings", toJson (s.fencings.map shown)),
          ("node_states", toJson (s.members.map fun m => m.states.map shown)),
          ("downs", toJson (s.members.map (·.ctl.expectedDown)))]

/-- The budgets outside of `faults`, with their setters. -/
def budgetKeys : List (String × (Budget → Nat) × (Budget → Nat → Budget)) :=
  [("early_timers", (·.earlyTimers), fun b n => { b with earlyTimers := n }),
   ("cib_failures", (·.cibFailures), fun b n => { b with cibFailures := n }),
   ("transitions", (·.transitions), fun b n => { b with transitions := n }),
   ("cpu_ticks", (·.cpuTicks), fun b n => { b with cpuTicks := n }),
   ("changes", (·.changes), fun b n => { b with changes := n }),
   ("moves", (·.moves), fun b n => { b with moves := n }),
   ("scheduler_restarts", (·.schedulerRestarts), fun b n => { b with schedulerRestarts := n }),
   ("erases", (·.erases), fun b n => { b with erases := n }),
   ("standbys", (·.standbys), fun b n => { b with standbys := n }),
   ("removals", (·.removals), fun b n => { b with removals := n }),
   ("fence_requests", (·.fenceRequests), fun b n => { b with fenceRequests := n }),
   ("fence_failures", (·.fenceFailures), fun b n => { b with fenceFailures := n }),
   ("late_news", (·.lateNews), fun b n => { b with lateNews := n })]

/-- The faults the model knows, with their setters. -/
def faultKeys : List (String × (Budget → Nat) × (Budget → Nat → Budget)) :=
  [("partition", (·.partition), fun b n => { b with partition := n }),
   ("crash-reboot", (·.crashReboot), fun b n => { b with crashReboot := n }),
   ("daemon-crash", (·.daemonCrash), fun b n => { b with daemonCrash := n })]

/-- Read the bounds: the model's, and the depth. -/
def parseBounds (j : Json) : Except String (Bounds × Nat) := do
  let .obj kvs := j | throw "bounds: an object is required"
  for (k, _) in kvs.toArray do
    unless k ∈ ["nodes", "depth", "cold", "joint_views", "resource", "removed", "fencing",
        "fence_attempts", "stays_off", "two_node", "faults"] || (budgetKeys.lookup k).isSome do
      throw s!"bounds: unknown key {k}"
  let nodes ← Explore.boundNat j "nodes" 2
  let depth ← Explore.boundNat j "depth" 12
  let cold ← Explore.boundNat j "cold" 0
  unless cold ≤ 1 do throw "bounds: cold must be 0 or 1"
  let joint ← Explore.boundNat j "joint_views" 0
  unless joint ≤ 1 do throw "bounds: joint_views must be 0 or 1"
  let resource ← Explore.boundNat j "resource" 0
  unless resource ≤ 1 do throw "bounds: resource must be 0 or 1"
  let removed ← Explore.boundNat j "removed" 0
  unless removed ≤ 1 do throw "bounds: removed must be 0 or 1"
  unless removed = 0 || (2 ≤ nodes && cold = 0 && resource = 0) do
    throw "bounds: removed needs two nodes, and neither cold nor resource"
  let fencing ← Explore.boundNat j "fencing" 0
  unless fencing ≤ 1 do throw "bounds: fencing must be 0 or 1"
  let attempts ← Explore.boundNat j "fence_attempts" (if fencing = 1 then 10 else 0)
  unless fencing = 0 || resource = 1 do throw "bounds: fencing needs a resource"
  let staysOff ← Explore.boundNat j "stays_off" 0
  unless staysOff ≤ 1 do throw "bounds: stays_off must be 0 or 1"
  let twoNode ← Explore.boundNat j "two_node" 0
  unless twoNode ≤ 1 do throw "bounds: two_node must be 0 or 1"
  unless twoNode = 0 || (nodes = 2 && removed = 0) do throw "bounds: two_node needs two nodes, and not removed"
  let mut b : Budget := {}
  for (k, _, set) in budgetKeys do
    b := set b (← Explore.boundNat j k 0)
  unless fencing = 1 || (b.fenceRequests = 0 && b.fenceFailures = 0 && b.lateNews = 0 && attempts = 0 &&
      staysOff = 0) do
    throw "bounds: fence_requests, fence_failures, late_news, fence_attempts and stays_off need fencing"
  unless fencing = 0 || attempts ≠ 0 do throw "bounds: fence_attempts must not be 0"
  match j.getObjVal? "faults" with
  | .error _ => pure ()
  | .ok f@(.obj fs) =>
    for (k, _) in fs.toArray do
      let n ← Explore.boundNat f k 0
      if k == "delay" then
        unless n == 1 do throw "bounds: faults.delay may only be 1 (always modelled)"
      else match faultKeys.lookup k with
        | some (_, set) => b := set b n
        | none => throw s!"bounds: unknown fault {k}"
  | .ok _ => throw "bounds: faults must be an object"
  pure ({ nodes, cold := cold = 1, jointViews := joint = 1, resource := resource = 1,
          removed := removed = 1, fencing := fencing = 1, fenceAttempts := attempts, staysOff := staysOff = 1,
          twoNode := twoNode = 1, budget := b }, depth)

/-- The model of the controllers for `pcmk-model explore`. -/
def model : Explore.Model where
  properties := properties.map (·.name)
  run bounds selected maxStates := do
    let (b, depth) ← parseBounds bounds
    let props := properties.filter (selected.contains ·.name)
    let faults := ("delay", 1) :: (faultKeys.map fun (k, get, _) => (k, get b.budget)).filter (·.2 != 0)
    let used := Json.mkObj ([("nodes", toJson b.nodes), ("depth", toJson depth),
      ("cold", toJson b.cold.toNat),
      ("joint_views", toJson b.jointViews.toNat), ("resource", toJson b.resource.toNat),
      ("removed", toJson b.removed.toNat), ("fencing", toJson b.fencing.toNat),
      ("fence_attempts", toJson b.fenceAttempts), ("stays_off", toJson b.staysOff.toNat),
      ("two_node", toJson b.twoNode.toNat),
      ("faults", Json.mkObj (faults.map fun (k, n) => (k, toJson n)))] ++
      budgetKeys.map fun (k, get, _) => (k, toJson (get b.budget)))
    pure (Json.mkObj [("bounds", used)] |>.mergeObj
      (Explore.resultJson (Model.Explore.explore (system b) props depth maxStates)))

end PcmkVerif.Cli.ControldExplore
