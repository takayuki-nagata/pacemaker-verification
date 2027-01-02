-- SPDX-License-Identifier: GPL-2.0-or-later
import PcmkVerif.Spec.Score

/-!
# Placement: the scores of the nodes, and where one resource runs

What *Pacemaker Explained* and *Pacemaker Administration* (2.1.11) say about where a single primitive resource runs, when
no other resource has a say in it (no colocation, no utilization).

* "Scores": "Scores are calculated per resource and node. Any node with a negative score for a resource can't run that
  resource. The cluster places a resource on the node with the highest score for it."
* "Location Properties", `score`: "Positive values indicate a preference for running the affected resource(s) on `node` --
  the higher the value, the stronger the preference. Negative values indicate the resource(s) should avoid this node (a
  value of -INFINITY changes "should" to "must")."
* "Using Rules to Determine Resource Location": "the cluster will apply the constraint to all nodes where the rule is
  satisfied. This acts as if identical location constraints without rules were defined for each of the nodes"; `score`:
  "the constraint acts as if `score` were set to this in the `rsc_location` element"; `score-attribute`: "the constraint acts as
  if `score` were set to the value of this node attribute on each node where the rule is satisfied."
* `resource-discovery`: "If a resource is marked for `exclusive` discovery on one or more nodes, that resource is only allowed
  to be placed within that subset of nodes."
* `symmetric-cluster`: "If true, resources can run on any node by default. If false, a resource is allowed to run on a node
  only if a location constraint enables it."
* "Node Health Strategy": "Pacemaker assigns a node health score to each node, as the sum of the values of all its node health
  attributes. This score will be used as a location constraint applied to this node for all resources." `none`: "Do not
  track node health attributes at all"; `migrate-on-red`: "Assign the value of -INFINITY to `red`, and 0 to `yellow` and
  `green`"; `only-green`: "Assign the value of -INFINITY to `red` and `yellow`, and 0 to `green`"; `progressive`: the values
  are those of cluster options, and "Each node is additionally assigned a score of `node-health-base`"; `custom`: "Track node
  health attributes using the same values as `progressive` for `red`, `yellow`, and `green`, but do not take them into
  account. The administrator is expected to implement a policy by defining rules referencing node health attributes."
* `allow-unhealthy-nodes`: "Whether the resource should be able to run on a node even if the node's health score would otherwise
  prevent it".
* `resource-stickiness`: "A score that will be added to the current node when a resource is already active."
* `migration-threshold`: "How many failures may occur for this resource on a node, before this node is marked ineligible to
  host this resource. A value of 0 indicates that this feature is disabled (the node will never be marked ineligible)"; "If you
  define `migration-threshold` to N for a resource, it will be banned from the original node after N failures there."
* "Failure Response": "The `migration-threshold` is per resource, even though fail counts are tracked per operation. The operation
  fail counts are added together to compare against the `migration-threshold`." And of `crm_mon --failcounts`: "This shows the fail
  counts per resource (that is, the sum of any operation fail counts for the resource)."
* `failure-timeout`: "Ignore previously failed resource actions after this much time has passed without new failures [...].
  A value of 0 indicates that failures do not expire."
* `target-role`: "`Stopped`: Force the resource to be stopped"; `stop-all-resources`: "Whether all resources should be
  disallowed from running".
* `is-managed`: "If false, the cluster will not start, stop, promote, or demote the resource on any node." The resource's
  `maintenance` and the cluster's `maintenance-mode` are described in nearly the same words, and of the node attribute `maintenance`
  it is said that the resources active on the node "become unmanaged".

## Readings of ours

* "Should avoid" and "must" seem to say that a resource may still run on a node with a score of -100 if there is no other; but "any
  node with a negative score for a resource can't run that resource" is explicit, and we follow it.
* The score of a node is the sum of what the constraints, its health and the stickiness give it. The documentation says that the
  stickiness "will be added", that a `score-attribute` has the preference "increased by" its value, and that "the node with the
  highest cumulative score for a resource will run it", but nowhere lists what is summed.
* A constraint with several rules is as many constraints. "Rule Options" says that a context "may contain a single `rule` element",
  but *Pacemaker Administration* has an example with two ("Moving Resources Due to Connectivity Changes").
* A resource that is not managed stays where it is, also if it should be stopped.

## Left open

The documentation does not say it, or says two things. In these cases the specification allows each of the results:

* in which order scores are added, which matters once a sum reaches `INFINITY` or `-INFINITY` on the way (`MaySum`);
* which of several nodes with the highest score is chosen: "Utilization and Placement Strategy" has the one with the least number of
  resources and then "the one listed first in the CIB", but "What if Two Nodes Have the Same Score" says "the cluster will choose
  one. This choice may seem random", and supposes that it goes by the name;
* whether the health of a node, which is "used as a location constraint", enables the node where `symmetric-cluster` is false;
* whether a negative health score that does not prevent a resource with `allow-unhealthy-nodes` from running counts for it.

And these it leaves out, so that it asks nothing of such an input (`Valid`), or only what does not depend on it:

* what a `score-attribute` gives on a node that satisfies the rule but does not have the attribute, or has a value that is no score,
  and what a rule gives that has neither `score` nor `score-attribute` (there is no way to write one here);
* what a constraint with `exclusive` discovery means if it applies to no node at all;
* what a negative `migration-threshold` means, and a negative `resource-stickiness`: it is "a score that will be added", but
  *Clusters from Scratch* explains stickiness as "how strongly a service prefers to stay running where it is";
* whether a threshold of 0 keeps a node eligible after a failed start: such a failure by default sets the fail count to `INFINITY`,
  and "Failure Response" says that it will "thus always cause the resource to move immediately";
* where a resource goes that is active on several nodes;
* whether failures have expired when just the time of `failure-timeout` has passed.

Outside of it are failures of operations whose `on-fail` is not `restart`, on which the threshold has no effect, and failed stops;
a cluster without quorum, `requires`, and fencing that is enabled without a fence device; tickets; and `role`, which is
"significant only for promotable clones". Whether a rule is satisfied is the matter of `PcmkVerif.Spec.Rule.IsRuleEvaluator`, and how
a score is read that of `PcmkVerif.Spec.IsScoreParser`. Whether a node can run resources at all is an input: one that is offline, in
standby or in maintenance mode cannot.
-/

namespace PcmkVerif.Spec.Placement

/-! ## Sums of scores -/

/-- The documented sum of two scores (`PcmkVerif.Spec.IsScoreAddition` has the rules and our readings in them). -/
def plus (x y : Int) : Int :=
  if x = -infinity ∨ y = -infinity then -infinity
  else if x = infinity ∨ y = infinity then infinity
  else clamp (x + y)

/-- `s` is the sum of the scores, added in some order.

Of 999999, 1 and -1 both 999999 and `INFINITY` are: once a sum is `INFINITY`, only `-INFINITY` changes it. In the same way
-999999, -1, 500000 and 600000 may come to 100000, to
`INFINITY`, or to `-INFINITY`, which bans a node. -/
def MaySum (scores : List Int) (s : Int) : Prop :=
  ∃ ordered : List Int, ordered.Perm scores ∧ s = ordered.foldl plus 0

/-! ## What the configuration and the state give -/

/-- A location constraint for the resource. One with several rules is as many of these. -/
inductive Preference where
  /-- With `node` and `score`. -/
  | node (name : String) (score : Int)
  /-- With a rule that has a `score`; `satisfied` is whether the rule is, on the node of that name. -/
  | rule (satisfied : String → Bool) (score : Int)
  /-- With a rule that has a `score-attribute`; `value` is the score that the attribute has on a node, `none` if the node
  has no such attribute or its value is no score. -/
  | ruleAttribute (satisfied : String → Bool) (value : String → Option Int)

/-- The score that the constraint gives to a node, `none` if it does not apply there. -/
def Preference.scoreOn : Preference → String → Option Int
  | .node name score, n => if n = name then some score else none
  | .rule satisfied score, n => if satisfied n then some score else none
  | .ruleAttribute satisfied value, n => if satisfied n then value n else none

/-- A location constraint, and whether its `resource-discovery` is `exclusive`. -/
structure Location where
  preference : Preference
  exclusive : Bool := false

/-- The value of a node health attribute. -/
inductive Indicator where
  | red
  | yellow
  | green
  | score (s : Int)

/-- The values of `node-health-strategy`. -/
inductive HealthStrategy where
  | none
  | migrateOnRed
  | onlyGreen
  | progressive
  | custom

/-- The options of the cluster. `health` has `node-health-red`, `-yellow` and `-green`, and `healthBase` is
`node-health-base`. -/
structure Cluster where
  symmetric : Bool := true
  stopAll : Bool := false
  strategy : HealthStrategy := .none
  health : Health := ⟨-infinity, 0, 0⟩
  healthBase : Int := 0

/-- A node: its name, whether it can run resources, and the values of its health attributes. -/
structure Node where
  name : String
  canRun : Bool := true
  indicators : List Indicator := []

/-- The resource.

* `managed`: `is-managed` is not false, and neither the resource nor the cluster is in maintenance, nor a node on which the resource is
  active;
* `stopped`: its `target-role` is `Stopped`;
* `failures`: how many failures there are on a node that have not expired (`IsFailureSum`, `IsFailureCounter`);
* `active`: the nodes on which it is active. -/
structure Resource where
  managed : Bool := true
  stopped : Bool := false
  stickiness : Int := 0
  threshold : Int := infinity
  allowUnhealthy : Bool := false
  failures : String → Int := fun _ => 0
  active : List String := []

/-! ## The score of a node -/

/-- What `red`, `yellow` and `green` are worth under the strategy. -/
def healthValues (c : Cluster) : Health :=
  match c.strategy with
  | .none => ⟨0, 0, 0⟩
  | .migrateOnRed => ⟨-infinity, 0, 0⟩
  | .onlyGreen => ⟨-infinity, -infinity, 0⟩
  | .progressive | .custom => c.health

/-- The score of an indicator. -/
def Indicator.worth (h : Health) : Indicator → Int
  | .red => h.red
  | .yellow => h.yellow
  | .green => h.green
  | .score s => s

/-- The strategy has the cluster take health into account. -/
def HealthStrategy.Applies (s : HealthStrategy) : Prop := s ≠ .none ∧ s ≠ .custom

/-- The scores of which the health score of a node is the sum, none if the strategy does not take health into account. -/
def healthScores (c : Cluster) (n : Node) : List Int :=
  let values := n.indicators.map (Indicator.worth (healthValues c))
  match c.strategy with
  | .none | .custom => []
  | .migrateOnRed | .onlyGreen => values
  | .progressive => c.healthBase :: values

/-- The scores that the constraints and the stickiness give to a node. -/
def ownScores (locations : List Location) (r : Resource) (n : Node) : List Int :=
  locations.filterMap (·.preference.scoreOn n.name) ++ if r.active = [n.name] then [r.stickiness] else []

/-- `s` is a score that the node may have for the resource. Its health counts, unless the resource may run on unhealthy nodes and
the health is negative: then it does not, or only where the resource can run all the same. -/
def MayScore (c : Cluster) (locations : List Location) (r : Resource) (n : Node) (s : Int) : Prop :=
  ∃ health, MaySum (healthScores c n) health ∧
    ((MaySum (health :: ownScores locations r n) s ∧ (r.allowUnhealthy = true → health < 0 → 0 ≤ s)) ∨
     (r.allowUnhealthy = true ∧ health < 0 ∧ MaySum (ownScores locations r n) s))

/-! ## The nodes that come into question -/

/-- A location constraint applies to the node. -/
def Named (locations : List Location) (n : Node) : Prop :=
  ∃ l ∈ locations, (l.preference.scoreOn n.name).isSome

/-- Nothing forbids the resource to run on the node, whatever the score: it can run resources, it is among those with
`exclusive` discovery if there are any, and the resource has not failed there as often as `migration-threshold` says. -/
def Open (nodes : List Node) (locations : List Location) (r : Resource) (n : Node) : Prop :=
  n.canRun = true ∧
  ((∃ m ∈ nodes, Named (locations.filter (·.exclusive)) m) → Named (locations.filter (·.exclusive)) n) ∧
  ¬ (0 < r.threshold ∧ r.threshold ≤ r.failures n.name)

/-- The resource may run on the node with the score, or, for `none`, it may not run there. -/
def MayHave (c : Cluster) (nodes : List Node) (locations : List Location) (r : Resource) (n : Node) : Option Int → Prop
  | some s => Open nodes locations r n ∧ (c.symmetric = true ∨ Named locations n ∨ c.strategy.Applies) ∧
      MayScore c locations r n s ∧ 0 ≤ s
  | none => ¬ Open nodes locations r n ∨ (c.symmetric = false ∧ ¬ Named locations n) ∨
      ∃ s, MayScore c locations r n s ∧ s < 0

/-! ## Where the resource runs -/

/-- The input is one of which the specification says something: the nodes have different names, every score is one, and nothing is in it
that is left out above. The documentation need not fix a single result for it: where it leaves open which, `IsPlacer` allows
several. -/
structure Valid (c : Cluster) (nodes : List Node) (locations : List Location) (r : Resource) : Prop where
  distinctNames : (nodes.map Node.name).Nodup
  optionsInRange : InRange c.health.red ∧ InRange c.health.yellow ∧ InRange c.health.green ∧ InRange c.healthBase
  indicatorsInRange : ∀ n ∈ nodes, ∀ s, Indicator.score s ∈ n.indicators → InRange s
  scoresInRange : ∀ l ∈ locations, ∀ n ∈ nodes, ∀ s ∈ l.preference.scoreOn n.name, InRange s
  attributesPresent : ∀ l ∈ locations, ∀ satisfied value, l.preference = .ruleAttribute satisfied value →
    ∀ n ∈ nodes, satisfied n.name = true → (value n.name).isSome
  exclusiveApplies : ∀ l ∈ locations, l.exclusive = true → ∃ n ∈ nodes, (l.preference.scoreOn n.name).isSome
  stickinessInRange : 0 ≤ r.stickiness ∧ r.stickiness ≤ infinity
  thresholdInRange : 0 ≤ r.threshold ∧ r.threshold ≤ infinity
  startsNotFatal : r.threshold = 0 → ∀ n ∈ nodes, r.failures n.name < infinity
  activeOnce : r.active.length ≤ 1 ∧ ∀ a ∈ r.active, a ∈ nodes.map Node.name

/-- `place` chooses the node for the resource as documented, `none` if it is to run nowhere.

* A resource that is not managed stays where it is active, or inactive.
* One that is to be stopped, or all are, gets no node.
* Any other gets a node with the highest score among those on which it may run, and none only if there is no such node.

Example: of nodes `a` and `b`, with a constraint of 200 for `a` and 100 for `b`, it allows `a` and forbids `b` and none. If the
resource is active on `b` with a stickiness of 150, it is `b`; with one of 100 either. If the resource is not active and `a` has a red health
attribute, the strategy `migrate-on-red` forbids `a`, but `custom` still forbids `b`. -/
def IsPlacer (place : Cluster → List Node → List Location → Resource → Option String) : Prop :=
  ∀ c nodes locations r, Valid c nodes locations r →
    (r.managed = false → place c nodes locations r = r.active.head?) ∧
    (r.managed = true → r.stopped = true ∨ c.stopAll = true → place c nodes locations r = none) ∧
    (r.managed = true → r.stopped = false → c.stopAll = false →
      ∃ score : String → Option Int, (∀ n ∈ nodes, MayHave c nodes locations r n (score n.name)) ∧
        match place c nodes locations r with
        | some chosen => chosen ∈ nodes.map Node.name ∧ ∃ s, score chosen = some s ∧
            ∀ n ∈ nodes, ∀ t, score n.name = some t → t ≤ s
        | none => ∀ n ∈ nodes, score n.name = none)

/-! ## Failures that count -/

/-- The fail count of an operation of a resource on a node. -/
structure FailCount where
  resource : String
  operation : String
  times : Int

/-- An ID of letters, digits, `.`, `-` and `_`. -/
def PlainId (id : String) : Prop := id ≠ "" ∧ ∀ ch ∈ id.toList, ch.isAlphanum = true ∨ ch ∈ ['.', '-', '_']

/-- `sum counts r` is how many failures the resource `r` has on a node, where `counts` are the fail counts there: those of its
own operations added together, at most `INFINITY`.

That the sum is bounded is our reading, as a fail count can be `INFINITY`; and that the failures of other resources do not count rests
on "for this resource" and "per resource". Meant are resources that have nothing to do with each other, not those inside of a
container.

With 2 failed monitors and 1 failed start of `db.1`, and 5 failures of `db-1`, it is 3 for `db.1`, and 8 is forbidden. -/
def IsFailureSum (sum : List FailCount → String → Int) : Prop :=
  ∀ counts r, PlainId r → (∀ f ∈ counts, PlainId f.resource ∧ 0 ≤ f.times ∧ f.times ≤ infinity) →
    sum counts r = min infinity ((counts.filter (·.resource = r)).map FailCount.times).sum

/-- `count total last timeout now` is how many of the `total` failures of a resource on a node count: all of them, or none once more
than `timeout` seconds have passed since the last one, if it is not 0. `last` and `now` are times in seconds since the epoch; a
`last` of 0 or less would be no time of a failure, and nothing is asked then.

With 3 failures, the last one at 100, and a timeout of 60 it is 3 at 159 and 0 at 161. -/
def IsFailureCounter (count : (total last timeout now : Int) → Int) : Prop :=
  ∀ total last timeout now, 0 ≤ total → 0 < last → 0 ≤ timeout →
    (timeout = 0 ∨ now < last + timeout → count total last timeout now = total) ∧
    (timeout ≠ 0 → last + timeout < now → count total last timeout now = 0)

end PcmkVerif.Spec.Placement
