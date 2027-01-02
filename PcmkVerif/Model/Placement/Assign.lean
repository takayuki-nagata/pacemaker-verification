-- SPDX-License-Identifier: GPL-2.0-or-later
import PcmkVerif.Model.Placement.Location
import PcmkVerif.Model.Placement.Resource

/-!
# Placement: the scores of the nodes for a resource, and the choice of one

For a single primitive resource on cluster nodes, active on at most one of them, with no colocation, no utilization and the default
`placement-strategy`.
-/

namespace PcmkVerif.Model.Placement

open PcmkVerif.Model PcmkVerif.Model.Date PcmkVerif.Model.Rule

/-! ## What counts -/

/-- What counts of a node, once everything is read: the score that it has of its own in the configuration (`own`) and once its state is
known (`weight`), whether it can run resources, its health, and how many failures of the resource on it count.

upstream: include/crm/common/nodes.h:pe_node_s @ Pacemaker-2.1.11 (and what is computed from it) -/
structure NodeFacts where
  name : String
  own : Int := 0
  weight : Int := 0
  canRun : Bool := true
  health : Int := 0
  failures : Int := 0

/-- What counts for the placement of the resource, once everything is read. `managed` is whether it is managed while the scores are
given, `managedAtLast` when the node is chosen; `configured` are the constraints of the configuration in the order in which
they are made, and `current` is the node where the resource is active.

upstream: include/crm/common/resources.h:pe_resource_s @ Pacemaker-2.1.11 (and `pe_working_set_s`) -/
structure Facts where
  symmetric : Bool
  stopAll : Bool
  strategy : Strategy
  managed : Bool
  managedAtLast : Bool
  stopped : Bool
  stickiness : Int
  threshold : Int
  allowUnhealthy : Bool
  nodes : List NodeFacts
  configured : List Constraint
  current : Option String

/-! ## The scores -/

/-- The score that a node has of its own once its state is known.

upstream: include/crm/common/nodes.h:pe_node_s @ Pacemaker-2.1.11 (`weight`) -/
def Facts.weightOf (f : Facts) (name : String) : Int := ((f.nodes.find? (·.name = name)).map (·.weight)).getD 0

/-- The table of the nodes before the state is read.

upstream: lib/pengine/complex.c:pe__unpack_resource @ Pacemaker-2.1.11 (its `symmetric_default`) -/
def Facts.initial (f : Facts) : Allowed :=
  if f.symmetric then f.nodes.map fun n => (n.name, { score := addScores n.own 0 }) else []

/-- Prefer the node where the resource is active without limit if it is not managed.

upstream: lib/pengine/native.c:native_add_running @ Pacemaker-2.1.11 -/
def Facts.pin (f : Facts) (table : Allowed) : Allowed :=
  match f.current with
  | some n => if f.managed then table else table.give n (f.weightOf n) scoreInfinity
  | none => table

/-- The role that the resource is to have, if that is known.

upstream: lib/pengine/complex.c:get_target_role @ Pacemaker-2.1.11 (for a resource that is not promotable) -/
def Facts.nextRole (f : Facts) : Option String := if f.stopped then some "Stopped" else none

/-- The location constraints in the order in which they are applied. Those of the health are made first, and each new one is put in
front.

upstream: lib/pacemaker/pcmk_scheduler.c:pcmk__schedule_actions @ Pacemaker-2.1.11 (and `pcmk__new_location`) -/
def Facts.applied (f : Facts) : List Constraint :=
  (f.nodes.flatMap (fun n => healthConstraint f.strategy f.allowUnhealthy n.name n.health) ++ f.configured).reverse

/-- Apply the location constraints.

upstream: lib/pacemaker/pcmk_sched_location.c:pcmk__apply_locations @ Pacemaker-2.1.11 -/
def Facts.locate (f : Facts) (table : Allowed) : Allowed := f.applied.foldl (applyConstraint f.nextRole) table

/-- The node to which the stickiness is given, if any.

upstream: lib/pacemaker/pcmk_scheduler.c:apply_stickiness @ Pacemaker-2.1.11 (its conditions) -/
def Facts.stickyNode (f : Facts) (table : Allowed) : Option String :=
  f.current.filter fun n => f.managed && decide (1 ≤ f.stickiness) && (f.symmetric || (table.lookup n).isSome)

/-- Add the stickiness.

upstream: lib/pacemaker/pcmk_scheduler.c:apply_stickiness @ Pacemaker-2.1.11 -/
def Facts.stick (f : Facts) (table : Allowed) : Allowed :=
  match f.stickyNode table with
  | some n => table.give n (f.weightOf n) f.stickiness
  | none => table

/-- Whether the resource has failed as often as is allowed.

upstream: lib/pacemaker/pcmk_sched_resource.c:pcmk__threshold_reached @ Pacemaker-2.1.11 -/
def exhausted (threshold failures : Int) : Bool :=
  decide (threshold ≠ 0) && decide (0 < failures) && decide (threshold - failures ≤ 0)

/-- Ban the resource from a node where it has failed too often.

upstream: lib/pacemaker/pcmk_scheduler.c:check_failure_threshold @ Pacemaker-2.1.11 -/
def Facts.checkThreshold (f : Facts) (table : Allowed) (n : NodeFacts) : Allowed :=
  if exhausted f.threshold n.failures then table.give n.name n.weight (-scoreInfinity) else table

/-- Ban the resource from the nodes that are not among those with exclusive discovery, if the resource is marked for that. (Upstream
does so for one node after the other, each after its threshold was checked.)

upstream: lib/pacemaker/pcmk_scheduler.c:apply_exclusive_discovery @ Pacemaker-2.1.11 -/
def applyExclusive (marked : Bool) (table : Allowed) : Allowed :=
  if marked then
    table.map fun (name, e) => (name, if e.discovery = .exclusive then e else { e with score := -scoreInfinity })
  else table

/-- Ban the resource from every node if it is to be stopped.

upstream: lib/pacemaker/pcmk_sched_primitive.c:pcmk__primitive_assign @ Pacemaker-2.1.11 (and `resource_location` of utils.c) -/
def Facts.stopEverywhere (f : Facts) (table : Allowed) : Allowed :=
  if f.stopped then f.nodes.foldl (fun table n => table.give n.name n.weight (-scoreInfinity)) table else table

/-- The table when a node is chosen.

upstream: lib/pacemaker/pcmk_scheduler.c:apply_node_criteria @ Pacemaker-2.1.11 (and what comes before and after it) -/
def Facts.table (f : Facts) : Allowed :=
  let located := f.stick (f.locate (f.pin f.initial))
  f.stopEverywhere (applyExclusive (f.configured.any (·.discovery = .exclusive))
    (f.nodes.foldl f.checkThreshold located))

/-! ## The choice -/

/-- A node with its score when one is chosen.

upstream: lib/pacemaker/pcmk_sched_primitive.c:sorted_allowed_nodes @ Pacemaker-2.1.11 (its elements) -/
structure Candidate where
  name : String
  score : Int
  canRun : Bool
  deriving DecidableEq, Repr

/-- The score by which a node is compared.

upstream: lib/pacemaker/pcmk_sched_nodes.c:compare_nodes @ Pacemaker-2.1.11 -/
def Candidate.compared (c : Candidate) : Int := if c.canRun then c.score else -scoreInfinity

/-- The name `a` is before `b` or the same, byte by byte.

upstream: C library `strcmp` -/
def nameLe (a b : String) : Bool := !decide (b.toUTF8.toList < a.toUTF8.toList)

/-- Whether `a` is not after `b`. No resource is assigned to a node yet, so their number does not matter.

upstream: lib/pacemaker/pcmk_sched_nodes.c:compare_nodes @ Pacemaker-2.1.11 (its result is not positive) -/
def notAfter (current : Option String) (a b : Candidate) : Bool :=
  if a.compared ≠ b.compared then b.compared < a.compared
  else if current = some a.name then true
  else if current = some b.name then false
  else nameLe a.name b.name

/-- The first of the nodes in their order.

upstream: lib/pacemaker/pcmk_sched_nodes.c:pcmk__sort_nodes @ Pacemaker-2.1.11 (the head of its list) -/
def best (current : Option String) : List Candidate → Option Candidate
  | [] => none
  | c :: rest =>
    match best current rest with
    | none => some c
    | some d => if notAfter current c d then some c else some d

/-- Choose the best node, if it can run resources and its score is not negative. (Upstream then looks for the current node among those with
the same score, but of these it is the first already.)

upstream: lib/pacemaker/pcmk_sched_primitive.c:assign_best_node @ Pacemaker-2.1.11 (and `pcmk__assign_resource`) -/
def chooseNode (current : Option String) (candidates : List Candidate) : Option String :=
  match best current candidates with
  | some c => if c.canRun && 0 ≤ c.score then some c.name else none
  | none => none

/-- The candidates: the nodes in the table.

upstream: lib/pacemaker/pcmk_sched_primitive.c:sorted_allowed_nodes @ Pacemaker-2.1.11 -/
def Facts.candidates (f : Facts) (table : Allowed) : List Candidate :=
  table.map fun (name, e) => { name, score := e.score, canRun := f.nodes.any fun n => n.name = name && n.canRun }

/-- The node that the resource is assigned to.

upstream: lib/pacemaker/pcmk_sched_primitive.c:pcmk__primitive_assign @ Pacemaker-2.1.11 -/
def Facts.choose (f : Facts) : Option String :=
  if !f.managedAtLast then f.current
  else if f.stopAll then none
  else chooseNode f.current (f.candidates f.table)

/-! ## From the configuration -/

/-- What is given to the scheduler. `device` is whether a fence device is configured, `metaTable` are the meta-attributes of the
resource (`metaAttributes`), `parameters` its instance attributes, and `active` is the name of the node where it is
active.

upstream: include/crm/common/scheduler.h:pe_working_set_s @ Pacemaker-2.1.11 (what is read of it here) -/
structure Situation where
  clock : Int
  now : Time
  symmetric : Bool := true
  stopAll : Bool := false
  maintenance : Bool := false
  fencing : Bool := false
  device : Bool := false
  health : HealthOptions := {}
  nodes : List Node
  locations : List Location := []
  id : List Char
  parameters : Table := []
  metaTable : Table := []
  active : Option String := none

/-- What the location constraints are made with.

upstream: lib/pacemaker/pcmk_sched_constraints.c:pcmk__unpack_constraints @ Pacemaker-2.1.11 (its scheduler data) -/
def Situation.context (s : Situation) : Context :=
  { clock := s.clock, now := s.now, health := healthScores s.health, nodes := s.nodes, id := s.id,
    parameters := s.parameters, metaTable := s.metaTable }

/-- Whether a resource is managed while the scores are given.

upstream: lib/pengine/complex.c:pe__unpack_resource @ Pacemaker-2.1.11 (and `native_add_running` of native.c) -/
def managed (isManaged maintenance clusterMaintenance nodeMaintenance : Bool) : Bool :=
  isManaged && !maintenance && !clusterMaintenance && !nodeMaintenance

/-- Whether it is when the node is chosen.

upstream: lib/pacemaker/pcmk_sched_primitive.c:pcmk__primitive_assign @ Pacemaker-2.1.11 -/
def managedAtLast (managed fencing device : Bool) : Bool := managed && (!fencing || device)

/-- What counts of a node.

upstream: lib/pengine/unpack.c:unpack_nodes @ Pacemaker-2.1.11 (and what is computed from it) -/
def Situation.nodeFacts (s : Situation) (timeout : Int) (n : Node) : NodeFacts :=
  let health := healthScores s.health
  { name := n.name, own := n.own health, weight := n.weight health, canRun := n.canRun, health := nodeHealth s.health n
    failures := failcount health s.id timeout s.now n.attributes }

/-- What counts, given the constraints of the configuration.

upstream: lib/pengine/status.c:cluster_status @ Pacemaker-2.1.11 (what is computed from its data) -/
def Situation.facts (s : Situation) (configured : List Constraint) : Facts :=
  let r := readSettings (healthScores s.health) s.metaTable
  let current := s.nodes.find? fun n => s.active = some n.name
  let managed := managed r.isManaged r.maintenance s.maintenance (current.any (·.maintenance))
  { symmetric := s.symmetric, stopAll := s.stopAll, strategy := readStrategy s.health.strategy, managed
    managedAtLast := managedAtLast managed s.fencing s.device, stopped := r.stopped, stickiness := r.stickiness
    threshold := r.threshold, allowUnhealthy := r.allowUnhealthy, nodes := s.nodes.map (s.nodeFacts r.timeout), configured
    current := current.map (·.name) }

/-- What comes out: the node, the table, and the time of the re-check that was asked for, 0 if there is none.

upstream: lib/pacemaker/pcmk_scheduler.c:pcmk__schedule_actions @ Pacemaker-2.1.11 -/
structure Result where
  node : Option String
  table : Allowed
  recheck : Int

/-- Find the scores of the nodes for the resource, and choose one. `none` if the evaluation of a rule never ends. `recheck` is the
re-check that was asked for before.

upstream: lib/pacemaker/pcmk_scheduler.c:pcmk__schedule_actions @ Pacemaker-2.1.11 -/
def Situation.schedule (s : Situation) (recheck : Int) : Option Result :=
  (unpackLocations s.context s.locations recheck).map fun (configured, recheck) =>
    let f := s.facts configured
    { node := f.choose, table := f.table, recheck }

end PcmkVerif.Model.Placement
