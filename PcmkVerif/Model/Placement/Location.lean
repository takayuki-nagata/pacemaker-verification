-- SPDX-License-Identifier: GPL-2.0-or-later
import PcmkVerif.Model.Placement.Types
import PcmkVerif.Model.Rule.Blocks

/-!
# Placement: nodes, the health of nodes, and location constraints
-/

namespace PcmkVerif.Model.Placement

open PcmkVerif.Model PcmkVerif.Model.Date PcmkVerif.Model.Rule

/-- A cluster node. `score` is the XML attribute of that name, and `attributes` are its node attributes, without those that Pacemaker makes
up itself.

upstream: include/crm/common/nodes.h:pe_node_shared_s @ Pacemaker-2.1.11 (and `pe_node_s`) -/
structure Node where
  name : String
  id : String
  score : Attr := none
  online : Bool := true
  standby : Bool := false
  maintenance : Bool := false
  shutdown : Bool := false
  unclean : Bool := false
  attributes : Table := []

/-- Whether the node can run resources.

upstream: lib/pacemaker/pcmk_sched_nodes.c:pcmk__node_available @ Pacemaker-2.1.11 (without the score) -/
def Node.canRun (n : Node) : Bool := n.online && !n.shutdown && !n.unclean && !n.standby && !n.maintenance

/-- The score that the node has of its own, as configured.

upstream: lib/pengine/unpack.c:unpack_nodes @ Pacemaker-2.1.11 -/
def Node.own (health : HealthScores) (n : Node) : Int := (parseScore health (n.score.map String.ofList) 0).2

/-- The score that the node has of its own once its state was read.

upstream: lib/pengine/unpack.c:determine_online_status @ Pacemaker-2.1.11 -/
def Node.weight (health : HealthScores) (n : Node) : Int :=
  if !n.online || n.shutdown then -scoreInfinity else n.own health

/-- All attributes of a node. It is not the DC, and the cluster has no name.

upstream: lib/pengine/unpack.c:add_node_attrs @ Pacemaker-2.1.11 (and `pe_create_node`) -/
def Node.allAttributes (n : Node) : Table :=
  [("#uname".toList, n.name.toList), ("#id".toList, n.id.toList), ("#is_dc".toList, "false".toList),
    ("#kind".toList, "cluster".toList)] ++ n.attributes

/-! ## The table of allowed nodes -/

/-- What a resource has for the nodes, each node once.

upstream: include/crm/common/resources.h:pe_resource_s @ Pacemaker-2.1.11 (`allowed_nodes`) -/
abbrev Allowed := List (String × Entry)

/-- Put an entry into the table.

upstream: none (GLib's `g_hash_table_insert`) -/
def Allowed.put (table : Allowed) (name : String) (e : Entry) : Allowed := (name, e) :: table.filter (·.1 ≠ name)

/-- Add a score to that of a node, which enters the table with its own score if it is not in it.

upstream: lib/pengine/utils.c:resource_node_score @ Pacemaker-2.1.11 -/
def Allowed.give (table : Allowed) (name : String) (own score : Int) : Allowed :=
  let e := (table.lookup name).getD { score := own }
  table.put name { e with score := addScores e.score score }

/-! ## Location constraints -/

/-- A rule of a location constraint. `condition` is the rule as a condition.

upstream: lib/pacemaker/pcmk_sched_location.c:generate_location_rule @ Pacemaker-2.1.11 (what it reads) -/
structure LocationRule where
  score : Attr := none
  scoreAttribute : Attr := none
  role : Attr := none
  condition : Condition

/-- How the constraint names the resource: by its ID or by a pattern. `matched` is whether the pattern, without a `!` at its
beginning, matches the ID, and `submatches` where.

upstream: lib/pacemaker/pcmk_sched_location.c:unpack_simple_location @ Pacemaker-2.1.11 -/
inductive Target where
  | resource
  | pattern (text : List Char) (matched : Bool) (submatches : List (Int × Int))

/-- An `rsc_location` element.

upstream: lib/pacemaker/pcmk_sched_location.c:unpack_rsc_location @ Pacemaker-2.1.11 (what it reads) -/
structure Location where
  target : Target := .resource
  node : Attr := none
  score : Attr := none
  role : Attr := none
  discovery : Attr := none
  rules : List LocationRule := []

/-- A location constraint as it is kept, with the score for each node to which it applies.

upstream: include/crm/common/location_internal.h:pcmk__location_t @ Pacemaker-2.1.11 -/
structure Constraint where
  scores : List (String × Int)
  role : Option String := none
  discovery : Discovery := .always

/-- The role that a text names.

upstream: lib/common/roles.c:pcmk_parse_role @ Pacemaker-2.1.11 (`none` for `pcmk_role_unknown`) -/
def readRole (a : Attr) : Option String :=
  (([("Stopped", "Stopped"), ("Started", "Started"), ("Slave", "Unpromoted"), ("Unpromoted", "Unpromoted"),
    ("Master", "Promoted"), ("Promoted", "Promoted")] : List (String × String)).find? fun r => isNamed a r.1).map (·.2)

/-- The role that a constraint is for, and whether the text is one that it may have.

upstream: lib/pacemaker/pcmk_sched_location.c:parse_location_role @ Pacemaker-2.1.11 -/
def locationRole (a : Attr) : Bool × Option String :=
  if a = none then (true, none)
  else
    match readRole a with
    | none => (false, none)
    | some role => (true, if role = "Started" || role = "Unpromoted" then none else some role)

/-- The discovery mode that a text names; one that is not known is an error, and `always` is taken.

upstream: lib/pacemaker/pcmk_sched_location.c:pcmk__new_location @ Pacemaker-2.1.11 -/
def readDiscovery (a : Attr) : Discovery :=
  if isNamed a "never" then .never else if isNamed a "exclusive" then .exclusive else .always

/-- What the constraints for a resource are made with.

upstream: lib/pacemaker/pcmk_sched_location.c:generate_location_rule @ Pacemaker-2.1.11 (what it takes from the scheduler data and the
resource) -/
structure Context where
  clock : Int
  now : Time
  health : HealthScores
  nodes : List Node
  id : List Char
  parameters : Table
  metaTable : Table

/-- What a rule of a location constraint is evaluated with on a node. What the resource is, is not given to it.

upstream: lib/pacemaker/pcmk_sched_location.c:unpack_rsc_location @ Pacemaker-2.1.11 (its `rule_input`, and
`generate_location_rule`) -/
def Context.input (c : Context) (id : Attr) (submatches : List (Int × Int)) (n : Node) : RuleInput :=
  { now := c.now, nodeAttributes := fun name => n.allAttributes.lookup name
    parameters := fun name => c.parameters.lookup name, metaAttributes := fun name => c.metaTable.lookup name
    id, submatches }

/-- The score that a rule gives to a node on which it is satisfied.

upstream: lib/pacemaker/pcmk_sched_location.c:get_node_score @ Pacemaker-2.1.11 (and `generate_location_rule`, which replaces
submatches) -/
def ruleScore (health : HealthScores) (r : LocationRule) (id : Attr) (submatches : List (Int × Int)) (n : Node) : Int :=
  match r.score, r.scoreAttribute with
  | some text, _ => char2score health (some (String.ofList text))
  | none, some name =>
    match n.allAttributes.lookup (replaceSubmatches name id submatches) with
    | none => -scoreInfinity
    | some text => char2score health (some (String.ofList text))
  | none, none => 0

/-- Evaluate a rule on one node after the other: the nodes on which it is satisfied with their scores, and the time of the next
change. `none` if an evaluation never ends.

upstream: lib/pacemaker/pcmk_sched_location.c:generate_location_rule @ Pacemaker-2.1.11 (its loop) -/
def ruleScores (c : Context) (r : LocationRule) (id : Attr) (submatches : List (Int × Int)) :
    List Node → Option Time → Option (List (String × Int) × Option Time)
  | [], next => some ([], next)
  | n :: rest, next =>
    match evaluateCondition c.clock (c.input id submatches n) r.condition next with
    | none => none
    | some (passes, next) =>
      (ruleScores c r id submatches rest next).map fun (scores, next) =>
        (if passes then (n.name, ruleScore c.health r id submatches n) :: scores else scores, next)

/-- What is kept of the names and values of a block without rules, which the `#default` ones are not.

upstream: lib/pengine/rules.c:populate_hash @ Pacemaker-2.1.11 -/
def takeValues (pairs : Table) : Table := pairs.filter fun p => !strEqCasei p.2 "#default".toList

/-- The constraints that the rules of a location constraint make, each at most one.

upstream: lib/pacemaker/pcmk_sched_location.c:unpack_rsc_location @ Pacemaker-2.1.11 (its loop over the rules) -/
def ruleConstraints (c : Context) (discovery : Discovery) (id : Attr) (submatches : List (Int × Int)) :
    List LocationRule → Option Time → Option (List Constraint × Option Time)
  | [], next => some ([], next)
  | r :: rest, next =>
    match locationRole r.role with
    | (false, _) => ruleConstraints c discovery id submatches rest next
    | (true, role) =>
      match ruleScores c r id submatches c.nodes next with
      | none => none
      | some (scores, next) =>
        (ruleConstraints c discovery id submatches rest next).map fun (made, next) =>
          ({ scores, role, discovery } :: made, next)

/-- The ID and the submatches with which a constraint is unpacked for the resource; `none` if it is not for it. With an inverted pattern
there are no submatches.

upstream: lib/pacemaker/pcmk_sched_location.c:unpack_simple_location @ Pacemaker-2.1.11 -/
def Target.select (id : List Char) : Target → Option (Attr × List (Int × Int))
  | .resource => some (none, [])
  | .pattern text matched submatches =>
    if text.head? = some '!' then if matched then none else some (none, [])
    else if matched then some (some id, submatches) else none

/-- The constraints that an `rsc_location` makes for the resource, in the order in which they are made, and the re-check.

upstream: lib/pacemaker/pcmk_sched_location.c:unpack_rsc_location @ Pacemaker-2.1.11 (and `unpack_simple_location`) -/
def unpackLocation (c : Context) (l : Location) (recheck : Int) : Option (List Constraint × Int) :=
  match l.target.select c.id with
  | none => some ([], recheck)
  | some (id, submatches) =>
    match l.node, l.score with
    | some node, some score =>
      match c.nodes.find? fun n => strEqCasei n.name.toList node with
      | none => some ([], recheck)
      | some n =>
        some ([{ scores := [(n.name, char2score c.health (some (String.ofList score)))], role := (locationRole l.role).2
                 discovery := readDiscovery l.discovery }], recheck)
    | _, _ =>
      (ruleConstraints c (readDiscovery l.discovery) id submatches l.rules none).map fun (made, next) =>
        (made, recheckAfter c.now next recheck)

/-- Unpack the location constraints one after the other.

upstream: lib/pacemaker/pcmk_sched_constraints.c:pcmk__unpack_constraints @ Pacemaker-2.1.11 -/
def unpackLocations (c : Context) : List Location → Int → Option (List Constraint × Int)
  | [], recheck => some ([], recheck)
  | l :: rest, recheck =>
    match unpackLocation c l recheck with
    | none => none
    | some (made, recheck) => (unpackLocations c rest recheck).map fun (more, recheck) => (made ++ more, recheck)

/-- Apply one score of a constraint.

upstream: lib/pacemaker/pcmk_sched_location.c:pcmk__apply_location @ Pacemaker-2.1.11 (its loop) -/
def applyScore (discovery : Discovery) (table : Allowed) (s : String × Int) : Allowed :=
  let e : Entry := match table.lookup s.1 with
    | none => { score := s.2 }
    | some e => { e with score := addScores e.score s.2 }
  table.put s.1 { e with discovery := if e.discovery.rank < discovery.rank then discovery else e.discovery }

/-- Apply a constraint to the table, if it is for the role that the resource is to have; `next` is `none` if that is not
known.

upstream: lib/pacemaker/pcmk_sched_location.c:pcmk__apply_location @ Pacemaker-2.1.11 -/
def applyConstraint (next : Option String) (table : Allowed) (c : Constraint) : Allowed :=
  if c.role ≠ none ∧ c.role ≠ next then table else c.scores.foldl (applyScore c.discovery) table

/-! ## Health -/

/-- The options about the health of nodes, as texts.

upstream: lib/common/options.c:cluster_options @ Pacemaker-2.1.11 -/
structure HealthOptions where
  strategy : Attr := none
  base : Attr := none
  red : Attr := none
  yellow : Attr := none
  green : Attr := none

/-- The strategy that a text names, `none` by default.

upstream: lib/common/health.c:pcmk__parse_health_strategy @ Pacemaker-2.1.11 -/
def readStrategy (a : Attr) : Strategy :=
  if isNamed a "migrate-on-red" then .noRed
  else if isNamed a "only-green" then .onlyGreen
  else if isNamed a "progressive" then .progressive
  else if isNamed a "custom" then .custom
  else .none

/-- The score that an option has: its default if it is missing or no number. So `red` and the like are not taken.

upstream: lib/common/health.c:pcmk__health_score @ Pacemaker-2.1.11 (and `cluster_option_value` and `pcmk__valid_int`) -/
def optionScore (a : Attr) (default : Int) : Int :=
  match a with
  | none => default
  | some text =>
    if text = "INFINITY".toList || text = "+INFINITY".toList || text = "-INFINITY".toList
        || (match scanLL text with | .ok _ => true | _ => false) then
      char2score {} (some (String.ofList text))
    else default

/-- What the colours are worth: fixed by the strategy, or as the options say.

upstream: lib/pengine/pe_health.c:pe__unpack_node_health_scores @ Pacemaker-2.1.11 -/
def colours (strategy : Strategy) (options : HealthScores) : HealthScores :=
  match strategy with
  | .none => ⟨0, 0, 0⟩
  | .noRed => ⟨-scoreInfinity, 0, 0⟩
  | .onlyGreen => ⟨-scoreInfinity, -scoreInfinity, 0⟩
  | .progressive | .custom => options

/-- What the colours are worth with these options.

upstream: lib/pengine/pe_health.c:pe__unpack_node_health_scores @ Pacemaker-2.1.11 -/
def healthScores (o : HealthOptions) : HealthScores :=
  colours (readStrategy o.strategy)
    ⟨optionScore o.red (-scoreInfinity), optionScore o.yellow 0, optionScore o.green 0⟩

/-- The scores of the health attributes of a node, without those that cannot be read.

upstream: lib/pengine/pe_health.c:add_node_health_value @ Pacemaker-2.1.11 -/
def healthValues (health : HealthScores) (attributes : Table) : List Int :=
  attributes.filterMap fun (name, value) =>
    if "#health".toList.isPrefixOf name then
      match parseScore health (some (String.ofList value)) 0 with
      | (.ok, score) => some score
      | _ => none
    else none

/-- The health that a node has before its attributes are added.

upstream: lib/pacemaker/pcmk_sched_nodes.c:pcmk__apply_node_health @ Pacemaker-2.1.11 (its `base_health`) -/
def healthBase (strategy : Strategy) (base : Int) : Int := if strategy = .progressive then base else 0

/-- The health of a node, given the scores of its attributes. They are added in the order of the list; upstream it is that of a
hash table.

upstream: lib/pengine/pe_health.c:pe__sum_node_health_scores @ Pacemaker-2.1.11 -/
def sumHealth (strategy : Strategy) (base : Int) (values : List Int) : Int :=
  values.foldl (fun sum score => addScores score sum) (healthBase strategy base)

/-- The health of a node.

upstream: lib/pacemaker/pcmk_sched_nodes.c:pcmk__apply_node_health @ Pacemaker-2.1.11 (its `health`) -/
def nodeHealth (o : HealthOptions) (n : Node) : Int :=
  sumHealth (readStrategy o.strategy) (optionScore o.base 0) (healthValues (healthScores o) n.attributes)

/-- The constraint that the health of the node `name` makes for a resource, if any.

upstream: lib/pacemaker/pcmk_sched_nodes.c:pcmk__apply_node_health @ Pacemaker-2.1.11 -/
def healthConstraint (strategy : Strategy) (allowUnhealthy : Bool) (name : String) (health : Int) : List Constraint :=
  if strategy = .none ∨ health = 0 ∨ (health < 0 ∧ allowUnhealthy = true) then []
  else [{ scores := [(name, health)] }]

end PcmkVerif.Model.Placement
