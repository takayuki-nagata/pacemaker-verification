-- SPDX-License-Identifier: GPL-2.0-or-later
import PcmkVerif.Model.Controld.Design
import PcmkVerif.Model.Election

/-!
# The transitions: orders, results, the record and the graph

What a DC orders the nodes to do with one resource, which is meant to run on one node at a time, what
comes of it, and what the record (the history of the resource in the CIB) says of that. Here are the
data, and the functions that need nothing of a controller but its transition (`Engine`):
`PcmkVerif.Model.Controld.Transition` says what a controller does with them.

**The scheduler is ours** (`plans`). It stands for `pacemaker-schedulerd` with the default options, as far
as one resource without constraints goes, and is much simpler. So whatever is found or not found with
it holds relative to it. It gives every choice of the node on which to start the resource. Fencing is
enabled. In `plans` no fencing ever ends: while a node of the cluster has not joined, or a stop failed, the
resource is started nowhere. `fencingPlans` has nodes fenced, and starts the resource after that.

**Results.** An operation does what it is for: a start or a stop does not fail by itself, and a check
finds the state as it is. What fails is an order that the node refuses, or for which the DC gave up
waiting. Left out: repeated checks, notifications, promotion, migration, and the limits on how
many actions may be under way at once.
-/

namespace PcmkVerif.Model.Controld

open Design (State ActionName Task)
open Election (NodeId)

deriving instance BEq, Hashable for ActionName
deriving instance BEq, Hashable for Design.Task

/-- The time for which one controller acts as the DC: the controller, by the number that stands for its
random name, and how often it became the DC before. Upstream has no name for it.

upstream: none (what the expected properties are about) -/
structure Term where
  controller : Nat
  takes : Nat
  deriving BEq, Hashable, Repr, DecidableEq

/-- An operation that a DC orders: what is to be done (`other` is the check of the state, a probe), where,
and its name. The `term` in which it was ordered is not in the message upstream: no function of a
controller reads it, only the properties do.

upstream: daemons/controld/controld_te_actions.c:execute_rsc_action @ Pacemaker-2.1.11 -/
structure Order where
  task : Task
  node : NodeId
  name : ActionName
  term : Term
  deriving BEq, Hashable, Repr, DecidableEq

/-- How an operation ended: the resource runs, or does not run; or the node refused the order; or the DC
gave up waiting for the result.

upstream: include/crm/common/results.h:pcmk_exec_status @ Pacemaker-2.1.11 (with the exit status) -/
inductive Outcome where
  | running | stopped | refused | lost
  deriving BEq, Hashable, Repr, DecidableEq

/-- An operation that has ended, and how.

upstream: include/crm/lrmd_events.h:lrmd_event_data_t @ Pacemaker-2.1.11 -/
structure Done where
  order : Order
  outcome : Outcome
  deriving BEq, Hashable, Repr, DecidableEq

/-- The result that the scheduler expects of an operation; of a check, that the resource does not run,
as it only has those checked of which it knows nothing.

upstream: daemons/controld/controld_te_actions.c:get_target_rc @ Pacemaker-2.1.11 -/
def expected : Task → Outcome
  | .start => .running
  | .stop | .other => .stopped

/-! ## The record -/

/-- The record of the resource on one node, in one copy of the CIB.

* `last`: the operation in the entry `last_0`, with its outcome, or none while it is under way;
* `gaveUp`: that in `last_failure_0`: the last for whose result a DC gave up waiting.

upstream: daemons/controld/controld_cib.c:controld_add_resource_history_xml_as @ Pacemaker-2.1.11 -/
structure Record where
  last : Option (Order × Option Outcome) := none
  gaveUp : Option Order := none
  deriving BEq, Hashable, Repr, DecidableEq

/-- Whether an operation has ended after the failure in the record, or there is no failure. The failure has
the number -1 (`call-id`), so the transitions decide: the failure comes after a result of the same
transition, or of another controller, and before one of a later transition. An operation that is under way
clears nothing, whatever the order.

upstream: lib/pengine/pe_actions.c:pe__is_newer_op @ Pacemaker-2.1.11 -/
def Record.superseded (r : Record) : Bool :=
  match r.gaveUp, r.last with
  | some g, some (l, some _) => l.name.controller = g.name.controller && g.name.graph < l.name.graph
  | some _, _ => false
  | none, _ => true

/-- What the scheduler makes of a record: that it knows nothing, that the resource runs, that its start is under
way, that it does not run, that an operation failed so that it is to be stopped, or that a stop failed.

upstream: lib/pengine/unpack.c:unpack_rsc_op @ Pacemaker-2.1.11 -/
inductive Status where
  | unknown | running | starting | stopped | failed | stuck
  deriving BEq, Hashable, Repr, DecidableEq

/-- The status that a record tells, with the default `on-fail` and fencing enabled. The scheduler goes
through all entries, not only the last:

* a stop that failed has the node fenced, and nothing that ends later clears that;
* another failure has the resource stopped, until a start or a stop has ended after it, or a check has
  found that the resource does not run. A check that finds it running clears only the failure of a check;
* without a failure, a start that is under way counts as running, but is ordered again (`plans`). A stop or a
  check that is under way leaves the role unknown, as if nothing were recorded.

upstream: lib/pengine/unpack.c:update_resource_state @ Pacemaker-2.1.11 (and `unpack_rsc_op_failure`,
`process_pending_action`, `process_rsc_state`) -/
def Record.status (r : Record) : Status :=
  let clears (g : Order) : Bool := r.superseded && match r.last with
    | some (l, some .running) => l.task = .start || g.task = .other
    | some (_, some .stopped) => true
    | _ => false
  match r.gaveUp with
  | some g => if g.task = .stop then .stuck
    else if !clears g then .failed
    else if r.last.any (·.2 = some .running) then .running else .stopped
  | none => match r.last with
    | none => .unknown
    | some (o, none) => if o.task = .start then .starting else .unknown
    | some (_, some .running) => .running
    | some (_, some .stopped) => .stopped
    | some (_, some _) => .unknown

/-- The record of node `p` in a copy of the CIB; nothing if there is none.

upstream: none (access to the record) -/
def recordOf (rs : List Record) (p : NodeId) : Record := rs.getD p {}

/-! ## The nodes and their fencing -/

/-- What a controller expects of a node: nothing yet, that it joins, that it is a member, that it is down, or
that it was rejected.

upstream: include/crm/cluster.h:crm_node_t @ Pacemaker-2.1.11 (`expected`) -/
inductive Expected where
  | none | pending | member | down | nack
  deriving BEq, Hashable, Repr, DecidableEq

/-- What a copy of the CIB has of the state of a node: whether it is a member (`in_ccm`), whether its controller is
in the process group (`crmd`), whether it joined (`join`), and what is expected of it.

upstream: daemons/controld/controld_membership.c:create_node_state_update @ Pacemaker-2.1.11 -/
structure NodeState where
  member : Bool := false
  online : Bool := false
  joined : Bool := false
  expected : Expected := .none
  deriving BEq, Hashable, Repr, DecidableEq

/-- What a controller writes of the state of a node: those of its parts that are given.

upstream: daemons/controld/controld_membership.c:create_node_state_update @ Pacemaker-2.1.11 (its flags) -/
structure StateWrite where
  node : NodeId
  member : Option Bool := none
  online : Option Bool := none
  joined : Option Bool := none
  expected : Option Expected := none
  deriving BEq, Hashable, Repr, DecidableEq

/-- Change the states of the nodes in a copy of the CIB as `w` says.

upstream: daemons/controld/controld_membership.c:create_node_state_update @ Pacemaker-2.1.11 -/
def StateWrite.apply (w : StateWrite) (l : List (Option NodeState)) : List (Option NodeState) :=
  l.modify w.node fun x =>
    let x := x.getD {}
    some { member := w.member.getD x.member, online := w.online.getD x.online,
           joined := w.joined.getD x.joined, expected := w.expected.getD x.expected }

/-- What a controller has for the fencing of nodes.

* `expected`: what it expects of each node, by index;
* `cleanup`: the nodes that it remembers as fenced (the "stonith cleanup list");
* `failures`: how often each node could not be fenced, as it counts, by index; `max`: `stonith-max-attempts`;
* `writes`: what it wrote of the states of nodes in this step, only within a step.

upstream: daemons/controld/controld_fencing.c:add_stonith_cleanup @ Pacemaker-2.1.11 (`stonith_cleanup_list`,
`stonith_failures`, `stonith_max_attempts`) -/
structure FenceState where
  expected : List Expected := []
  cleanup : List NodeId := []
  failures : List Nat := []
  max : Nat := 10
  writes : List StateWrite := []
  deriving BEq, Hashable, Repr, DecidableEq

/-- What a controller that was just started has for the fencing of `nodes` nodes.

upstream: daemons/controld/controld_fencing.c:stonith_max_attempts @ Pacemaker-2.1.11 -/
def FenceState.fresh (nodes attempts : Nat) : FenceState :=
  { expected := List.replicate nodes .none, failures := List.replicate nodes 0, max := attempts }

/-! ## The graph -/

/-- An action of a transition.

* `order`: the operation; its number is its place in the graph;
* `inputs`: the numbers of the actions that have to end before it;
* `priority`: that of its synapse;
* `ordered`: the DC ordered it (`pcmk__synapse_executed`);
* `confirmed`: it has ended for the DC (`pcmk__graph_action_confirmed`);
* `failed`: it failed (`pcmk__graph_action_failed`);
* `givenUp`: the DC gave it up as its node was lost (`pcmk__synapse_failed`);
* `fence`: it is not an operation but the fencing of the node that `order` names, whose task means nothing then.

upstream: include/pcmki/pcmki_transition.h:pcmk__graph_action_t @ Pacemaker-2.1.11 -/
structure GraphAction where
  order : Order
  inputs : List Nat := []
  priority : Nat := 0
  ordered : Bool := false
  confirmed : Bool := false
  failed : Bool := false
  givenUp : Bool := false
  fence : Bool := false
  deriving BEq, Hashable, Repr, DecidableEq

/-- What a controller has for the transitions, as the DC and as a node that carries out orders.

* `uuid`: stands for its random name (`te_uuid`); `takes`: how often it became the DC;
* `graph`: the number of its transition; `actions`: the actions of that; `aborted`: the highest priority
  of its aborts, 0 for none; `restart`: one of them asks for the scheduler to run again;
* `held`: what it knows of the resource on its node: the last operation that it saw end;
* `asking`: the orders for which it waits for the metadata of the agent; `cached`: it has them from
  before;
* `waits`: clients wait to be told that the history of the resource was erased (`deletion_ops`);
* `unsure`, for the properties only: the nodes whose history had been erased as the scheduler made the
  transition, and on which no operation that began after that has ended since;
* `standby`, for the properties only: the nodes that a client had put in standby as the scheduler made the
  transition (`Cluster.asked`);
* `unfenced`, for the properties only: the nodes that had to be fenced, as far as the DC knew, as the scheduler made
  the transition, and of whose fencing nobody in its part was told since (`Cluster.toFence`);
* `fencing`: what it has for the fencing of nodes, if that is modelled.

upstream: daemons/controld/controld_globals.h:controld_globals_t @ Pacemaker-2.1.11
(`transition_graph`, `te_uuid`; daemons/controld/controld_lrm.h, `lrm_state_t`) -/
structure Engine where
  uuid : Nat
  takes : Nat := 0
  graph : Nat := 0
  actions : List GraphAction := []
  aborted : Nat := 0
  restart : Bool := false
  held : Option Done := none
  asking : List Order := []
  cached : Bool := false
  waits : Bool := false
  unsure : List NodeId := []
  standby : List NodeId := []
  unfenced : List NodeId := []
  fencing : Option FenceState := none
  deriving BEq, Hashable, Repr, DecidableEq

/-- The present term of a controller that acts as the DC.

upstream: none (what the expected properties are about) -/
def Engine.term (e : Engine) : Term := ⟨e.uuid, e.takes⟩

/-- With no transition, as when the controller becomes the DC or stops being it.

upstream: daemons/controld/controld_transition.c:create_blank_graph @ Pacemaker-2.1.11 -/
def Engine.blank (e : Engine) : Engine :=
  { e with graph := 0, actions := [], aborted := 0, restart := false, unsure := [], standby := [], unfenced := [] }

/-- The infinite priority.

upstream: include/crm/common/scores.h:PCMK_SCORE_INFINITY @ Pacemaker-2.1.11 -/
def topPriority : Nat := 1000000

/-- How many of the inputs of an action have not ended, unless they were given up.

upstream: lib/pacemaker/pcmk_graph_consumer.c:should_fire_synapse @ Pacemaker-2.1.11 -/
def Engine.waiting (e : Engine) (a : GraphAction) : Nat :=
  a.inputs.countP fun i => e.actions[i]?.any fun b => !b.confirmed && !b.givenUp

/-- How many of the inputs of an action failed or were given up.

upstream: lib/pacemaker/pcmk_graph_consumer.c:should_fire_synapse @ Pacemaker-2.1.11 (and
`pcmk__update_graph`) -/
def Engine.failures (e : Engine) (a : GraphAction) : Nat :=
  a.inputs.countP fun i => e.actions[i]?.any fun b => b.givenUp || (b.confirmed && b.failed)

/-- Whether the DC orders an action now, as it goes through the graph of a transition that runs.

upstream: lib/pacemaker/pcmk_graph_consumer.c:should_fire_synapse @ Pacemaker-2.1.11 (and
`pcmk__execute_graph`) -/
def Engine.fires (e : Engine) (a : GraphAction) : Bool :=
  !a.ordered && !a.confirmed && !a.givenUp && e.waiting a = 0 &&
    (e.failures a = 0 || a.priority = topPriority) && !decide (a.priority < e.aborted)

/-- How many actions are under way: ordered, not ended and not given up.

upstream: lib/pacemaker/pcmk_graph_consumer.c:pcmk__execute_graph @ Pacemaker-2.1.11 (`pending`) -/
def Engine.underway (e : Engine) : Nat :=
  e.actions.countP fun a => a.ordered && !a.confirmed && !a.givenUp

/-- The number of the first action that is to be ordered now, if any.

upstream: lib/pacemaker/pcmk_graph_consumer.c:pcmk__execute_graph @ Pacemaker-2.1.11 -/
def Engine.ready (e : Engine) : Option Nat := e.actions.findIdx? e.fires

/-- Whether a transition that ran is over: nothing is under way, and nothing can be ordered.

upstream: lib/pacemaker/pcmk_graph_consumer.c:pcmk__execute_graph @ Pacemaker-2.1.11 -/
def Engine.over (e : Engine) : Bool := e.underway = 0 && e.ready.isNone

/-- Whether an action is named like the operation of a result: by the controller, the transition and the
number, and nothing else.

upstream: daemons/controld/controld_te_events.c:process_graph_event @ Pacemaker-2.1.11 -/
def Engine.named (e : Engine) (name : ActionName) : Option GraphAction :=
  if name.controller = e.uuid && name.graph = e.graph then e.actions[name.action]? else none

/-- Change the action with a number.

upstream: none (access to the graph) -/
def Engine.setAction (e : Engine) (i : Nat) (f : GraphAction → GraphAction) : Engine :=
  { e with actions := e.actions.modify i f }

/-- Whether an action is one that the DC gives up as node `p` is lost: not the fencing of it.

upstream: daemons/controld/controld_te_events.c:fail_incompletable_actions @ Pacemaker-2.1.11 -/
def GraphAction.lostWith (p : NodeId) (a : GraphAction) : Bool :=
  a.order.node = p && !a.confirmed && !a.givenUp && !a.fence

/-- Give up the actions on node `p`.

upstream: daemons/controld/controld_te_events.c:fail_incompletable_actions @ Pacemaker-2.1.11 -/
def Engine.lose (e : Engine) (p : NodeId) : Engine :=
  { e with actions := e.actions.map fun a =>
      if a.lostWith p then { a with givenUp := true, failed := true } else a }

/-! ## The scheduler -/

/-- An action as the scheduler gives it: the operation, the node, and the numbers of its inputs; or the fencing
of the node (`fence`).

upstream: none (the scheduler is ours) -/
structure Planned where
  task : Task
  node : NodeId
  inputs : List Nat := []
  fence : Bool := false
  deriving BEq, Hashable, Repr, DecidableEq

/-- What the scheduler may decide, one list of actions for each choice of the node to start on, and
whether the choice is that a client had the resource moved.

* `joined`: the nodes that have joined; `all`: these are all nodes of the cluster; `quorum`: the part has
  quorum; `status p`: what the record tells of `p`; `standby p`: `p` is in standby; `moves`: a client may have
  the resource moved.

Nodes of which nothing is known are probed, before the resource is started anywhere. It is stopped
where it runs without quorum, where an operation failed, and where it runs on two nodes or more. It is
started, after all that, if it runs nowhere else. A start that is under way, by the record, is ordered again,
as Pacemaker's scheduler does (lib/pacemaker/pcmk_sched_primitive.c:create_pending_start). With fencing
enabled but never done, it is started only if all nodes have joined and no stop failed. On a node in standby it
is stopped, also where it cannot be started elsewhere, and never started.

upstream: none (the scheduler is ours, in place of lib/pacemaker/pcmk_scheduler.c) -/
def plans (joined : List NodeId) (all quorum : Bool) (status : NodeId → Status) (standby : NodeId → Bool)
    (moves : Bool) :
    List (List Planned × Bool) :=
  let probes := (joined.filter (status · = .unknown)).map fun p => { task := .other, node := p }
  let running := joined.filter fun p => status p = .running || status p = .starting
  let broken := joined.filter (status · = .failed)
  let stops (ps : List NodeId) : List Planned := ps.map fun p => { task := .stop, node := p }
  let start (before : List Planned) (p : NodeId) : List Planned :=
    before ++ [{ task := .start, node := p, inputs := List.range before.length }]
  -- On each node that may have it, or nowhere if none may.
  let anywhere (before : List Planned) : List (List Planned × Bool) :=
    match joined.filter (!standby ·) with
    | [] => [(before, false)]
    | ps => ps.map fun p => (start before p, false)
  if !quorum then [(probes ++ stops (running ++ broken), false)]
  else if !all || joined.any (status · = .stuck) then
    [(probes ++ stops (broken ++ if 1 < running.length then running else running.filter standby), false)]
  else match running, broken with
    | [p], [] => if standby p then anywhere (probes ++ stops [p]) else
      (if status p = .starting then start probes p else probes, false) :: if moves then
        (joined.filter fun q => q ≠ p && !standby q).map fun q => (start (probes ++ stops [p]) q, true) else []
    | _, _ => anywhere (probes ++ stops (running ++ broken))

/-- Whether the scheduler takes a node for one that has to be fenced, by its state in the CIB (none if there is
none) and by what the record tells of it: it was never seen; or it is not a member, or its controller is gone,
where it is expected to be up; or it is down by the CIB and the resource may run there; or a stop failed there.
`node-pending-timeout` is not set.

upstream: lib/pengine/unpack.c:determine_online_status_fencing @ Pacemaker-2.1.11 (and `handle_startup_fencing`,
`process_rsc_state`, `unpack_rsc_op_failure`) -/
def unclean (x : Option NodeState) (status : Status) : Bool :=
  status = .stuck || match x with
    | none => true
    | some x =>
      (x.expected ≠ .down && x.expected ≠ .none && !(x.member && x.online)) ||
        (!x.member && (status = .running || status = .starting || status = .failed))

/-- Whether the scheduler takes a node that is not to be fenced for one that is up but not ready to run resources.

upstream: lib/pengine/unpack.c:determine_online_status_fencing @ Pacemaker-2.1.11 (`pending`) -/
def pendingNode (x : NodeState) : Bool :=
  x.member && (x.expected = .down || x.expected = .none || !x.joined)

/-- What the scheduler may decide where nodes are fenced, as `plans` does.

* `nodes`: all nodes of the cluster; `dc`: the DC; `state p`: what the CIB has of the state of `p`; the others as
  for `plans`.

A node that has to be fenced (`unclean`) is, if the part has quorum or the node is a member; the DC itself after the
others, and these at once, as with `concurrent-fencing`. The resource is started only after all fencings of the
transition, and not at all if a node has to be fenced that cannot be. On a node that is up but not ready nothing is
done; where it is not known that the resource does not run there, it is started nowhere. A node that is down and needs
no fencing counts for nothing. The rest is as in `plans`.

These rules were read from the code, and compared with what `crm_simulate` answers for some forty states of two
nodes.

upstream: none (the scheduler is ours, in place of lib/pacemaker/pcmk_scheduler.c and
lib/pacemaker/pcmk_sched_fencing.c) -/
def fencingPlans (nodes : List NodeId) (dc : NodeId) (state : NodeId → Option NodeState) (quorum : Bool)
    (status : NodeId → Status) (standby : NodeId → Bool) (moves : Bool) : List (List Planned × Bool) :=
  let up (p : NodeId) : Bool := (state p).any (·.member)
  let unclean (p : NodeId) : Bool := Controld.unclean (state p) (status p)
  let pending (p : NodeId) : Bool := !unclean p && (state p).any pendingNode
  let ready := nodes.filter fun p => !unclean p && up p && !pending p
  let fenced := nodes.filter fun p => unclean p && (quorum || up p)
  let fences : List Planned := (fenced.filter (· ≠ dc)).map fun p => { task := .other, node := p, fence := true }
  let fences := fences ++ if fenced.contains dc then
    [{ task := .other, node := dc, inputs := List.range fences.length, fence := true }] else []
  let active (p : NodeId) : Bool := status p = .running || status p = .starting || status p = .failed
  let probes : List Planned := (ready.filter (status · = .unknown)).map fun p => { task := .other, node := p }
  let stops (ps : List NodeId) : List Planned := ps.map fun p => { task := .stop, node := p }
  let start (before : List Planned) (p : NodeId) : List Planned :=
    before ++ [{ task := .start, node := p, inputs := List.range before.length }]
  let blocked := nodes.any fun p => (unclean p && !fenced.contains p) ||
    (pending p && status p ≠ .stopped)
  let anywhere (before : List Planned) : List (List Planned × Bool) :=
    match ready.filter (!standby ·) with
    | [] => [(before, false)]
    | ps => if blocked then [(before, false)] else ps.map fun p => (start before p, false)
  let here := ready.filter active
  let first := fences ++ probes
  if !quorum then [(first ++ stops here, false)]
  else if 1 < (nodes.filter fun p => active p || status p = .stuck).length then anywhere (first ++ stops here)
  else match here with
    | [p] =>
      if status p = .failed || standby p then anywhere (first ++ stops [p]) else
      (if status p = .starting && !blocked then start first p else first, false) :: if moves && !blocked then
        (ready.filter fun q => q ≠ p && !standby q).map fun q => (start (first ++ stops [p]) q, true) else []
    | _ => anywhere (first)

/-- The actions of a transition, named and in the term of the DC.

upstream: lib/pacemaker/pcmk_graph_producer.c:pcmk__create_graph @ Pacemaker-2.1.11 (and
lib/common/actions.c:pcmk__transition_key) -/
def Engine.unpack (e : Engine) (graph : Nat) (ps : List Planned) : List GraphAction :=
  ps.zipIdx.map fun (p, i) =>
    { order := { task := p.task, node := p.node, name := ⟨e.uuid, graph, i⟩, term := e.term },
      inputs := p.inputs, fence := p.fence }

/-! ## Names -/

/-- New names for controllers, for the transitions of each, and for its terms; new numbers for the rounds of
the join, and for the votes of each node.

upstream: none (the names of the model's states) -/
structure Renaming where
  controller : Nat → Nat
  graph : Nat → Nat → Nat
  takes : Nat → Nat → Nat
  round : Nat → Nat
  vote : NodeId → Nat → Nat

/-- Numbers as low as they can be that keep the order of the numbers `l`, and whether one follows right on
another.

upstream: none (the names of the model's states) -/
def squeeze (l : List Nat) (k : Nat) : Nat :=
  let below := (l.filter (· ≤ k)).foldl (fun acc j => Election.insertVoter j acc) []
  match below with
  | [] => 0
  | first :: rest =>
    (rest.foldl (fun (n, last) j => (n + min 2 (j - last), j)) (min 1 first, first)).1

/-- Rename in a term.

upstream: none (the names of the model's states) -/
def Term.rename (r : Renaming) (t : Term) : Term := ⟨r.controller t.controller, r.takes t.controller t.takes⟩

/-- Rename in an order.

upstream: none (the names of the model's states) -/
def Order.rename (r : Renaming) (o : Order) : Order :=
  { o with
    name := ⟨r.controller o.name.controller, r.graph o.name.controller o.name.graph, o.name.action⟩,
    term := o.term.rename r }

/-- Rename in a result.

upstream: none (the names of the model's states) -/
def Done.rename (r : Renaming) (d : Done) : Done := { d with order := d.order.rename r }

/-- Rename in a record.

upstream: none (the names of the model's states) -/
def Record.rename (r : Renaming) (x : Record) : Record :=
  { last := x.last.map fun (o, d) => (o.rename r, d), gaveUp := x.gaveUp.map (·.rename r) }

/-- Rename in what a controller has.

upstream: none (the names of the model's states) -/
def Engine.rename (r : Renaming) (e : Engine) : Engine :=
  { e with
    uuid := r.controller e.uuid, takes := r.takes e.uuid e.takes, graph := r.graph e.uuid e.graph,
    actions := e.actions.map fun a => { a with order := a.order.rename r },
    held := e.held.map (·.rename r), asking := e.asking.map (·.rename r) }

/-- The orders that a record names.

upstream: none (the names of the model's states) -/
def Record.orders (x : Record) : List Order := (x.last.map (·.1)).toList ++ x.gaveUp.toList

/-- The orders that a controller names.

upstream: none (the names of the model's states) -/
def Engine.orders (e : Engine) : List Order :=
  e.actions.map (·.order) ++ (e.held.map (·.order)).toList ++ e.asking

end PcmkVerif.Model.Controld
