-- SPDX-License-Identifier: GPL-2.0-or-later
import PcmkVerif.Model.Score

/-!
# Placement: design properties

Statements of what the C code does to find the scores of the nodes for a resource and to choose one of them
(`lib/pacemaker/pcmk_sched_location.c`, `pcmk_sched_nodes.c`, `pcmk_sched_primitive.c`, `pcmk_scheduler.c` and what they use of
`lib/pengine`), read from the code and written without a procedure: each relates what goes in to what comes out. They are our
reading of the implementation, **not** what Pacemaker should do ("Design properties" in `docs/METHODOLOGY.md`); some of them
say things that the specification (`PcmkVerif.Spec.Placement`) does not allow, or does not speak of.

They exist to find errors of the model of placement, which this module does not import.
`coverage/design/placement.json` lists how each property is checked. The properties are the definitions with the prefix
`design`.

They are about a single primitive resource without a parent, on cluster nodes, with no colocation, no utilization and
`placement-strategy` at its default. How scores are added and read is the matter of `PcmkVerif.Model.Score`.
-/

namespace PcmkVerif.Model.Placement.Design

/-! ## The nodes that a resource knows -/

/-- Whether a resource is looked for on a node, by `resource-discovery`.

upstream: include/crm/common/nodes.h:pe_discover_e @ Pacemaker-2.1.11 -/
inductive Discovery where
  | always
  | never
  | exclusive
  deriving DecidableEq, Repr

/-- The order in which one replaces another: `exclusive` over `never` over `always`.

upstream: lib/pacemaker/pcmk_sched_location.c:pcmk__apply_location @ Pacemaker-2.1.11 -/
def Discovery.rank : Discovery → Nat
  | .always => 0
  | .never => 1
  | .exclusive => 2

/-- What a resource has for a node in its table of allowed nodes.

upstream: include/crm/common/nodes.h:pe_node_s @ Pacemaker-2.1.11 (`weight` and `rsc_discover_mode`) -/
structure Entry where
  score : Int
  discovery : Discovery := .always
  deriving DecidableEq, Repr

/-- The table of allowed nodes: what there is for the node of a name, if anything.

upstream: include/crm/common/resources.h:pe_resource_s @ Pacemaker-2.1.11 (`allowed_nodes`) -/
abbrev Allowed := String → Option Entry

/-- **In a symmetric cluster every node is in the table from the start, with the score that the node has of its own; otherwise
none is.** `own` is the `score` attribute of each node that there is.

upstream: lib/pengine/complex.c:pe__unpack_resource @ Pacemaker-2.1.11 (and `resource_node_score` of utils.c) -/
def designStart (symmetric : Bool) (own : String → Option Int) (table : Allowed) : Prop :=
  ∀ n, table n = if symmetric then (own n).map (fun s => { score := addScores s 0 }) else none

/-- A score that is given to a node by something other than a location constraint. `own` is the node's own score at that time: its
`score` attribute, but `-INFINITY` once the node was found to be offline or shutting down.

upstream: lib/pengine/utils.c:resource_node_score @ Pacemaker-2.1.11 -/
structure Given where
  node : String
  own : Int
  score : Int
  before : Allowed
  after : Allowed

/-- **A score that is given to a node is added to what the table has for it; a node that is not in the table enters it, and
begins with its own score.** No other node is touched.

This is how the stickiness, a ban by failures, a ban of what shall be stopped and the preference for what is not managed
(`designUnmanagedGiven`) are given.

upstream: lib/pengine/utils.c:resource_node_score @ Pacemaker-2.1.11 -/
def designGiven (g : Given) : Prop :=
  (∀ n, n ≠ g.node → g.after n = g.before n) ∧
  let e := (g.before g.node).getD { score := g.own }
  g.after g.node = some { e with score := addScores e.score g.score }

/-! ## Location constraints -/

/-- A location constraint as it is kept: the nodes to which it applies, each once, with the score for each; the role it is for, `none`
for every role; and its discovery mode.

upstream: include/crm/common/location_internal.h:pcmk__location_t @ Pacemaker-2.1.11 -/
structure Constraint where
  scores : String → Option Int
  role : Option String := none
  discovery : Discovery := .always

/-- **A constraint adds its score to what the table has for a node; a node that is not in the table enters it with the score of the
constraint**, and not with its own score. The discovery mode of the node becomes that of the constraint if it ranks higher.

* `next`: the role that the resource is to have: `Stopped` if `target-role` says so, and otherwise `none`, as a `target-role` of
  `Promoted` or `Unpromoted` is ignored for a resource that is not promotable. **A constraint for another role changes
  nothing**, so that one for `Promoted` never does.

upstream: lib/pacemaker/pcmk_sched_location.c:pcmk__apply_location @ Pacemaker-2.1.11 -/
def designApplied (c : Constraint) (next : Option String) (before after : Allowed) : Prop :=
  (c.role ≠ none → c.role ≠ next → after = before) ∧
  (c.role = none ∨ c.role = next → ∀ n,
    (c.scores n = none → after n = before n) ∧
    ∀ s, c.scores n = some s → ∃ e, after n = some e ∧
      (before n = none → e.score = s ∧ e.discovery = c.discovery) ∧
      ∀ b, before n = some b → e.score = addScores b.score s ∧
        e.discovery = if b.discovery.rank < c.discovery.rank then c.discovery else b.discovery)

/-- **Constraints are applied in the reverse of their listed order, and the health of the nodes after all of them.**

* `configured`: the constraints of the configuration for the resource, in listed order, with one for each rule of a
  constraint that has rules;
* `health`: those that come from the health of the nodes, in the order of the nodes;
* `applied`: in the order in which they are applied.

upstream: lib/pacemaker/pcmk_sched_location.c:pcmk__new_location @ Pacemaker-2.1.11 (which puts each before the others; and
`unpack_cib` and `pcmk__schedule_actions` of pcmk_scheduler.c for the order of health and constraints) -/
def designApplyOrder (configured health applied : List Constraint) : Prop :=
  applied = configured.reverse ++ health.reverse

/-- **A constraint with a node and a score is for that node, if it exists, and otherwise there is none**; its rules are not looked at.

* `exists_`: whether there is such a node, upper and lower case being the same;
* `node`: the name of the node that was found, which may differ from the text in the case of letters;
* `made`: the constraints that are made of it.

upstream: lib/pacemaker/pcmk_sched_location.c:unpack_rsc_location @ Pacemaker-2.1.11 -/
def designNodeConstraint (exists_ : Bool) (node : String) (score : Int) (made : List Constraint) : Prop :=
  (exists_ = false → made = []) ∧
  (exists_ = true → ∃ c, made = [c] ∧ ∀ n, c.scores n = if n = node then some score else none)

/-- Where the score of a rule comes from.

upstream: lib/pacemaker/pcmk_sched_location.c:generate_location_rule @ Pacemaker-2.1.11 (`raw_score`) -/
inductive RuleScore where
  /-- The rule has a `score`, which is read as this; a `score-attribute` is then not looked at. -/
  | score (s : Int)
  /-- It has only a `score-attribute`: what the attribute is read as on each node, `none` where the node has no such attribute. -/
  | attribute (read : String → Option Int)
  /-- It has neither. -/
  | missing

/-- **A rule gives a score to each node on which it is satisfied.** It is the `score`, or else what the attribute of the node that
`score-attribute` names is read as; **a node without the attribute gets `-INFINITY`, and a rule without a score gives 0.**

`satisfied` is whether the rule is satisfied on the node, `none` if there is no such node.

upstream: lib/pacemaker/pcmk_sched_location.c:generate_location_rule @ Pacemaker-2.1.11 (and `get_node_score`) -/
def designRuleConstraint (satisfied : String → Option Bool) (score : RuleScore) (c : Constraint) : Prop :=
  ∀ n, (satisfied n ≠ some true → c.scores n = none) ∧
    (satisfied n = some true → c.scores n = some (match score with
      | .score s => s
      | .attribute read => (read n).getD (-scoreInfinity)
      | .missing => 0))

/-- What becomes of the text of a role.

* `known`: the role that it names, `none` if it is no role;
* `made`: whether a constraint is made, and `filter` the role it is for.

upstream: lib/pacemaker/pcmk_sched_location.c:parse_location_role @ Pacemaker-2.1.11 -/
structure RoleChoice where
  text : Option String
  known : Option String
  inRule : Bool
  made : Bool
  filter : Option String

/-- **`Started` and `Unpromoted` mean every role, as no role at all does. With a text that is no role a rule is ignored, but a
constraint with a node and a score is made for every role.**

upstream: lib/pacemaker/pcmk_sched_location.c:parse_location_role @ Pacemaker-2.1.11 (and `generate_location_rule` and
`unpack_rsc_location`) -/
def designRole (r : RoleChoice) : Prop :=
  (r.text = none → r.made = true ∧ r.filter = none) ∧
  (r.text ≠ none → r.known = none → r.filter = none ∧ (r.made = true ↔ r.inRule = false)) ∧
  ∀ role, r.text ≠ none → r.known = some role → r.made = true ∧
    r.filter = if role = "Started" ∨ role = "Unpromoted" then none else some role

/-- **If any constraint for the resource has the mode `exclusive`, each node in the table whose own mode is another one gets
`-INFINITY`**: the score is replaced, not added to. This holds also if that constraint applies to no node, or is for a role that
the resource will not have; if no other one is `exclusive`, no node is left then. A node that is not in the table stays out of it.

upstream: lib/pacemaker/pcmk_scheduler.c:apply_exclusive_discovery @ Pacemaker-2.1.11 (and `pcmk__new_location`, which
marks the resource when the constraint is made) -/
def designExclusive (constraints : List Constraint) (before after : Allowed) : Prop :=
  ((∀ c ∈ constraints, c.discovery ≠ .exclusive) → after = before) ∧
  ((∃ c ∈ constraints, c.discovery = .exclusive) → ∀ n,
    (before n = none → after n = none) ∧
    ∀ e, before n = some e →
      after n = some (if e.discovery = .exclusive then e else { e with score := -scoreInfinity }))

/-! ## Health, stickiness and failures -/

/-- The values of `node-health-strategy`.

upstream: include/crm/common/health_internal.h:pcmk__health_strategy @ Pacemaker-2.1.11 -/
inductive Strategy where
  | none
  | noRed
  | onlyGreen
  | progressive
  | custom
  deriving DecidableEq, Repr

/-- **What the colours are worth is fixed by the strategy, and only for `progressive` and `custom` by the options.**

upstream: lib/pengine/pe_health.c:pe__unpack_node_health_scores @ Pacemaker-2.1.11 -/
def designHealthValues (s : Strategy) (options used : HealthScores) : Prop :=
  (s = Strategy.none → used = ⟨0, 0, 0⟩) ∧
  (s = .noRed → used = ⟨-scoreInfinity, 0, 0⟩) ∧
  (s = .onlyGreen → used = ⟨-scoreInfinity, -scoreInfinity, 0⟩) ∧
  (s = .progressive ∨ s = .custom → used = options)

/-- **The health of a node is the sum of its health attributes, added in some order** (that of a hash table), **beginning with the base
only for `progressive`.** `values` are the scores of the attributes whose names begin with `#health`, without those that cannot be
read.

upstream: lib/pengine/pe_health.c:pe__sum_node_health_scores @ Pacemaker-2.1.11 (and `pcmk__apply_node_health`) -/
def designHealthSum (s : Strategy) (base : Int) (values : List Int) (health : Int) : Prop :=
  ∃ ordered : List Int, ordered.Perm values ∧
    health = ordered.foldl (fun sum v => addScores v sum) (if s = .progressive then base else 0)

/-- **The health of a node makes a constraint for that node, for every strategy but `none`, so also for `custom`. A sum of 0
makes none, nor does a negative one for a resource with `allow-unhealthy-nodes`.**

In a cluster that is not symmetric such a constraint brings the node into the table like any other (`designApplied`).

upstream: lib/pacemaker/pcmk_sched_nodes.c:pcmk__apply_node_health @ Pacemaker-2.1.11 -/
def designHealthConstraint (s : Strategy) (allowUnhealthy : Bool) (node : String) (health : Int)
    (made : List Constraint) : Prop :=
  ((s = .none ∨ health = 0 ∨ (health < 0 ∧ allowUnhealthy = true)) → made = []) ∧
  (s ≠ .none → health ≠ 0 → (health < 0 → allowUnhealthy = false) →
    ∃ c, made = [c] ∧ c.role = none ∧ c.discovery = .always ∧
      ∀ n, c.scores n = if n = node then some health else none)

/-- What decides about the stickiness.

upstream: lib/pacemaker/pcmk_scheduler.c:apply_stickiness @ Pacemaker-2.1.11 -/
structure Sticky where
  /-- As in `designManaged`, so without regard to fencing. -/
  managed : Bool
  symmetric : Bool
  stickiness : Int
  active : List String
  /-- The table once all constraints are applied. -/
  table : Allowed

/-- **The stickiness is given to the node where the resource is active, if it is managed and active on just one node and the
stickiness is at least 1**, so a negative one has no effect; and if the cluster is not symmetric, only if the table has the
node already. `receives` is the node that gets it, if any.

upstream: lib/pacemaker/pcmk_scheduler.c:apply_stickiness @ Pacemaker-2.1.11 -/
def designStickiness (s : Sticky) (receives : Option String) : Prop :=
  ∀ n, receives = some n ↔ s.managed = true ∧ 1 ≤ s.stickiness ∧ s.active = [n] ∧
    (s.symmetric = true ∨ s.table n ≠ none)

/-- **A node is banned when the failures reach the threshold.** A threshold of 0 bans never, and a negative one counts as 1.

* `configured`: `migration-threshold` as it is read, `INFINITY` if it is not set; `failures`: those that count.

The ban is `-INFINITY`, given as in `designGiven`: so the node is in the table afterwards.

upstream: lib/pacemaker/pcmk_sched_resource.c:pcmk__threshold_reached @ Pacemaker-2.1.11 (and `check_failure_threshold`, and
`pe__unpack_resource` for the negative one) -/
def designThreshold (configured failures : Int) (banned : Bool) : Prop :=
  banned = true ↔ configured ≠ 0 ∧ 0 < failures ∧ (if configured < 0 then 1 else configured) ≤ failures

/-- A character of the ID of a resource, put into a regular expression as it is, matches this one.

upstream: lib/pengine/failcounts.c:generate_fail_regex @ Pacemaker-2.1.11 (and the C library's `regexec`) -/
def CharMatches (pattern c : Char) : Prop := pattern = '.' ∨ pattern = c

/-- **A node attribute counts as the number of failures of an operation of the resource `id` if its name is `fail-count-`, something
that the ID matches as a regular expression, `#`, at least one character, `_` and digits.** The ID is not escaped: a `.` in it
matches any character, so that `db.1` has the failures of `db-1` as well.

`id` has only characters that an XML ID may have and that are ASCII: letters, digits, `.`, `-` and `_`.

upstream: lib/pengine/failcounts.c:generate_fail_regex @ Pacemaker-2.1.11 (for a resource that is no clone and a configuration
of feature set 3.0.13 or later) -/
def designFailureName (id name : List Char) (counts : Bool) : Prop :=
  counts = true ↔ ∃ text operation interval,
    name = "fail-count-".toList ++ text ++ '#' :: operation ++ '_' :: interval ∧
    text.length = id.length ∧ (∀ p ∈ id.zip text, CharMatches p.1 p.2) ∧ operation ≠ [] ∧ interval ≠ [] ∧ ∀ c ∈ interval, '0' ≤ c ∧ c ≤ '9'

/-- **The failures count until more than `failure-timeout` seconds have passed since the last one**: at just that time they still do.
They count for ever if the timeout is 0 or the time of the last failure is not known (0). They expire all at once.

upstream: lib/pengine/failcounts.c:pe_get_failcount @ Pacemaker-2.1.11 -/
def designExpiry (total last timeout now count : Int) : Prop :=
  count = if 0 < total ∧ 0 < last ∧ timeout ≠ 0 ∧ last + timeout < now then 0 else total

/-! ## Choosing the node -/

/-- A node that is in the table when one is chosen. `canRun` is whether it is online and neither shutting down, unclean, in standby
nor in maintenance.

upstream: lib/pacemaker/pcmk_sched_nodes.c:pcmk__node_available @ Pacemaker-2.1.11 -/
structure Candidate where
  name : String
  score : Int
  canRun : Bool
  deriving DecidableEq, Repr

/-- The score by which a node is compared: a node that cannot run resources counts as one with `-INFINITY`.

upstream: lib/pacemaker/pcmk_sched_nodes.c:compare_nodes @ Pacemaker-2.1.11 -/
def Candidate.compared (c : Candidate) : Int := if c.canRun then c.score else -scoreInfinity

/-- **Of two nodes the one with the higher score comes first; of equal ones that where the resource is active, and then the one
whose name is less**, byte by byte. Where a node is listed in the CIB does not matter.

`current` is the node where the resource is active, if any.

upstream: lib/pacemaker/pcmk_sched_nodes.c:compare_nodes @ Pacemaker-2.1.11 (with as many resources assigned to one node as to
the other) -/
def ComesFirst (current : Option String) (a b : Candidate) : Prop :=
  b.compared < a.compared ∨ a.compared = b.compared ∧
    (current = some a.name ∨ current ≠ some b.name ∧ a.name.toUTF8.toList < b.name.toUTF8.toList)

/-- What decides about where a resource is assigned.

upstream: lib/pacemaker/pcmk_sched_primitive.c:pcmk__primitive_assign @ Pacemaker-2.1.11 -/
structure Assignment where
  /-- As in `designManagedAtLast`. -/
  managed : Bool
  stopAll : Bool
  /-- `target-role` is `Stopped`. -/
  stopped : Bool
  current : Option String
  candidates : List Candidate
  chosen : Option String

/-- **A managed resource gets the first of the nodes in the order of `ComesFirst`, if that can run resources and its score is not
negative; otherwise it gets none**, and no other node is tried. The candidates have different names.

upstream: lib/pacemaker/pcmk_sched_primitive.c:assign_best_node @ Pacemaker-2.1.11 (and `pcmk__assign_resource`) -/
def designChosen (a : Assignment) : Prop :=
  a.managed = true → a.stopAll = false → a.stopped = false →
    ∀ n, a.chosen = some n ↔ ∃ c ∈ a.candidates, c.name = n ∧ c.canRun = true ∧ 0 ≤ c.score ∧
      ∀ d ∈ a.candidates, d ≠ c → ComesFirst a.current c d

/-- **A resource that is not managed is assigned to the node where it is active**, or to none, whatever the scores are, whether the
node can run resources, and also if it, or every resource, is to be stopped.

upstream: lib/pacemaker/pcmk_sched_primitive.c:pcmk__primitive_assign @ Pacemaker-2.1.11 -/
def designUnmanaged (a : Assignment) : Prop := a.managed = false → a.chosen = a.current

/-- **A managed resource that is to be stopped gets no node**, by its `target-role` or by `stop-all-resources`.

upstream: lib/pacemaker/pcmk_sched_primitive.c:pcmk__primitive_assign @ Pacemaker-2.1.11 -/
def designStopped (a : Assignment) : Prop :=
  a.managed = true → a.stopAll = true ∨ a.stopped = true → a.chosen = none

/-- **While scores are given, a resource is managed unless `is-managed` is false, it or the cluster is in maintenance, or it is
active on a node in maintenance.**

Left out are resources that are blocked (by `on-fail=block`, by a failed stop where there is no fencing, or by
`multiple-active=block`) and ones that are no longer in the configuration.

upstream: lib/pengine/complex.c:pe__unpack_resource @ Pacemaker-2.1.11 (and `native_add_running` of native.c) -/
def designManaged (isManaged maintenance clusterMaintenance nodeMaintenance managed : Bool) : Prop :=
  managed = true ↔ isManaged = true ∧ maintenance = false ∧ clusterMaintenance = false ∧ nodeMaintenance = false

/-- **When the node is chosen, a resource counts as not managed also if fencing is enabled and no fence device is configured.** By
then the scores are given: the stickiness of such a resource was added as for any other.

`managed` is that of `designManaged`, and `atLast` what counts for the choice.

upstream: lib/pacemaker/pcmk_sched_primitive.c:pcmk__primitive_assign @ Pacemaker-2.1.11 -/
def designManagedAtLast (managed fencing device atLast : Bool) : Prop :=
  atLast = true ↔ managed = true ∧ (fencing = true → device = true)

/-- **A resource that is active on one node and not managed gets `INFINITY` for that node**, given as in `designGiven`, before any
constraint is applied; so the node is in the table also if the cluster is not symmetric. `receives` is the node that gets it,
if any, and `managed` that of `designManaged`.

upstream: lib/pengine/native.c:native_add_running @ Pacemaker-2.1.11 -/
def designUnmanagedGiven (managed : Bool) (active : List String) (receives : Option String) : Prop :=
  active.length ≤ 1 → receives = if managed then none else active.head?

/-! ## Meta-attributes -/

/-- **A meta-attribute has the value that the element of the resource has as an XML attribute of that name; else that of its
own `meta_attributes` blocks; else that of `rsc_defaults`.**

Each argument is the value from one of them, if any. `#default` is left out.

upstream: lib/pengine/complex.c:get_meta_attributes @ Pacemaker-2.1.11 (for a resource without a parent) -/
def designMeta (xml own defaults value : Option String) : Prop := value = (xml.or own).or defaults

end PcmkVerif.Model.Placement.Design
