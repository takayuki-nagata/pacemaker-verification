-- SPDX-License-Identifier: GPL-2.0-or-later
/-!
# The controllers and the Designated Controller

What the documentation of Pacemaker 2.1.11 says about which controller (`pacemaker-controld`) makes
the decisions of a cluster, the Designated Controller (DC):

* *Pacemaker Explained* and *Pacemaker Administration*, "Pacemaker Architecture" (a text they
  share): "Pacemaker centralizes cluster decision-making by electing one of the controller instances
  as the *Designated Controller* (*DC*). Should the elected DC process (or the node it is on)
  fail, a new one is quickly established."
* *Pacemaker Administration*, "Replaying cluster decision-making logic": "At any given time, one
  node in a Pacemaker cluster will be elected DC, and that node will run Pacemaker's scheduler to
  make decisions."
* *Pacemaker Explained*, "CIB Properties", `dc-uuid`: "Node ID of the cluster's current designated
  controller (DC). Used and maintained by the cluster."
* *Pacemaker Administration*, "Pacemaker Versioning", on the CRM feature set: "Pacemaker ensures
  that the longest-running node is the cluster's DC. This ensures new features are not enabled until
  all nodes are upgraded to support them."

The last three sections are about what the DC orders and what is recorded of it, about the fencing that
has to come before a start, and about what clients ask for, and name their own texts.

The statements below are our reading of these, not their words; each says what it reads into them.
What the texts say and no statement here does:

* that after a failure a new DC is established at all, and quickly: `OneDc` speaks only of a cluster
  that has settled, so one that holds elections for ever satisfies it;
* that the DC runs the scheduler, and that no new feature is enabled during an upgrade.

The statements are parameterized by the types of nodes, steps and actions, so that they do not
depend on a model. The environment is assumed to be correct where Pacemaker relies on it (see "Fault
model" in `docs/METHODOLOGY.md`). -/

namespace PcmkVerif.Spec.Controld

/-- The controllers at one moment, within one part of the cluster that can communicate.

* `members`: the nodes of that part whose controller runs. Only cluster nodes: "remote nodes will
  never become the DC" (*Pacemaker Remote*). Nor a node that dropped out and that the cluster may
  not take in again because its CRM feature set is older: "If the CRM feature set is changing in the
  Pacemaker version you are upgrading to", then "If one of the older nodes drops out of the cluster
  for any reason, it will not be able to rejoin until it is upgraded" (*Pacemaker Administration*,
  "Rolling (node by node)");
* `isDc n`: the controller of `n` acts as the DC;
* `recordedDc n`: the node that `dc-uuid` names in the copy of the CIB that node `n` holds, if any;
* `started n`: when the controller of `n` was started last, on one clock for all nodes;
* `settled`: no step is left that would start an election or a join, or change any of these, without
  a new request or fault: no message is on its way that would, no timer will run out that would,
  and no node is starting or stopping. A partition that lasts does not keep its sides from being
  settled, each by itself.

A statement conditioned on `settled` says nothing of a model that never settles: an
exploration that checks one must also show that it reached settled states. -/
structure Snapshot (Node : Type) where
  members : List Node
  isDc : Node → Prop
  recordedDc : Node → Option Node
  started : Node → Nat
  settled : Prop

/-- Once the cluster has settled, exactly one of the controllers that can communicate is the DC.

Read from "At any given time, one node in a Pacemaker cluster will be elected DC" and "Should the
elected DC process (or the node it is on) fail, a new one is quickly established". What this reads
into those words, beyond them:

* when: "at any given time" cannot hold while the DC has just failed, as the second sentence
  admits, and "quickly" gives no time; this says nothing while anything is still happening;
* where: "a Pacemaker cluster" is read as the nodes that can communicate, so that each side of a
  partition has a DC of its own, whether it has quorum or not. That fits what *Pacemaker
  Explained* says of fencing: "A cluster partition without quorum is allowed to fence any active
  member of that partition", and "a DC must be elected to schedule fencing";
* who: a node whose controller does not run is not counted, nor one that may not be let in again
  because its feature set is older (see `Snapshot`), and nothing is said where none runs.

Example: three nodes of which node 2 is the DC satisfy it, and so do two sides of a partition
with one DC each; a settled part with two DCs, as after a merge that left both in place, or with
none, violates it. -/
def OneDc {Node : Type} (s : Snapshot Node) : Prop :=
  s.settled → s.members ≠ [] → ∃ d ∈ s.members, ∀ n ∈ s.members, s.isDc n ↔ n = d

/-- Once the cluster has settled, the CIB of every node that can communicate with the DC names the
DC.

Read from "Node ID of the cluster's current designated controller (DC). Used and maintained by the
cluster". What this reads into those words, beyond them:

* when: once the cluster has settled, as a new DC needs time to record itself;
* where: in the copy of the CIB of each node that can communicate, as the CIB is kept
  "synchronized across the cluster" (`PcmkVerif.Spec.Cib.Agreement`).

What a controller itself takes for the DC is documented nowhere, as far as we know, and is not
stated. Neither is anything of a part without a DC, for which there is `OneDc`.

Example: three nodes of which node 2 is the DC and whose CIBs all name node 2 satisfy it; it is
violated when one of the CIBs still names node 1, which was the DC before and left, or names none.
-/
def DcRecorded {Node : Type} (s : Snapshot Node) : Prop :=
  s.settled → ∀ d ∈ s.members, s.isDc d → ∀ n ∈ s.members, s.recordedDc n = some d

/-- Once the cluster has settled, no controller that can communicate with the DC has been running
longer than the DC's.

Read from "Pacemaker ensures that the longest-running node is the cluster's DC". What this reads
into those words, beyond them:

* running since when: since the controller of the node was started last. The words may also mean
  since Pacemaker was started on the node, or since the node last joined the cluster. The readings
  differ when only the controller of the longest-running node fails and is started again (by the
  second it must still be the DC, here it must not be), and when that node was cut off and comes
  back (by the third it is not to become the DC again, here it is). We chose the controller because
  it is what is elected; the purpose that the text gives, upgrades, does not decide, as an upgrade
  restarts all of Pacemaker;
* among which nodes: those that can communicate with the DC, as in `OneDc`;
* when: once the cluster has settled, as an election takes time;
* left open: which of several controllers that were started at the same moment is the DC. The text
  gives no resolution of the time, so a check of real runs needs a tolerance.

The sentence stands in a text about upgrades, but has no condition on them, and so has this. Where
all nodes run the same version, a violation contradicts those words without harm that the
documentation names: elsewhere it says "The only significance of the choice of DC to an
administrator is the fact that its logs will have the most information about why decisions were
made" (*Pacemaker Administration*, on `crm_mon`).

It is meant together with `OneDc`: by itself it holds of a part without a DC.

Example: nodes whose controllers were started at the times 10, 20 and 30, of which the first is the
DC, satisfy it; if the controller of the first is restarted at 40, so that the times are 40, 20 and
30, a settled cluster whose DC is the second satisfies it, and one whose DC is the first or the
third violates it. -/
def LongestRunning {Node : Type} (s : Snapshot Node) : Prop :=
  s.settled → ∀ d ∈ s.members, s.isDc d → ∀ n ∈ s.members, s.started d ≤ s.started n

/-! ## What the DC orders, and the record of it

* *Pacemaker Explained*, "Cluster Options", `cluster-delay`: "If the DC requires an action to be
  executed on another node, it will consider the action failed if it does not get a response from
  the other node within this time (beyond the action's own timeout)."
* *Pacemaker Explained*, "Node History": "The cluster schedules probes for every configured resource
  on a node when the node first starts, in order to determine the resource's current state before it
  takes any further action."
* The same: "Not all actions are recorded, just enough to determine the resource's state", of the
  attribute `call-id`: "A node-specific counter used to determine the order in which actions were
  executed", and "When more than one history entry exists, it is important to first sort them by
  `call-id` before interpreting them."
* *Pacemaker Explained*, "Failure Response": "If a resource fails to stop and fencing is enabled,
  then the cluster will fence the node in order to be able to start the resource elsewhere. If
  fencing is disabled, then the cluster has no way to continue and will not try to start the
  resource elsewhere, but will try to stop it again after any failure timeout or clearing."

That a resource is not to run on two nodes is presupposed in many places (`multiple-active`: "What
should the cluster do if it ever finds the resource active on more than one node?"). How the cluster
avoids it, we found for a stop that failed, which is stated below, and for nodes that failed: with
`requires` set to `fencing`, "The cluster can start this resource only if a majority of the
configured nodes are active *and* any failed or unknown nodes have been fenced" (*Pacemaker
Explained*, "Resource Meta-Attributes"). The second is stated in the next section. -/

/-- One action on a resource that the DC required another node to execute and whose result it waits
for, at one moment while the DC still is the DC and the transition with the action still runs. Not
meant are fencing, which has timeouts of its own (`stonith-timeout`), a request that is not answered
with a result, such as the one to shut down, and a recurring action that is to begin later
(`interval-origin`). Of a recurring action, only the first result is meant.

* `timeout`: the action's own timeout; `clusterDelay`: the option `cluster-delay` as it was when the
  DC required the action;
* `waited`: how long ago the DC required the action, in the same unit;
* `answered`: the DC got a response for this action from the other node within the two together;
* `failed`: the DC considers the action failed. -/
structure Required where
  timeout : Nat
  clusterDelay : Nat
  waited : Nat
  answered : Prop
  failed : Prop

/-- The DC considers an action failed for which it got no response in time.

Read from the text on `cluster-delay` above. What this reads into those words, beyond them:

* which actions: the text says "an action"; the kinds that `Required` leaves out are our reading;
* from when: the time runs from when the DC required the action, which the text does not say;
* until when: at every moment after that time, without any allowance for the DC being slow, so a
  check of real runs needs a tolerance;
* only while the DC and the transition last: the text has no such condition, but afterwards nobody
  waits for the response.

It does not say that an action which did get a response is not failed, as the response may tell of a
failure. Nor does it say that the DC waits that long: a DC that gives up at once, for whatever
reason, satisfies it.

Example: a stop with a timeout of 20 s and a `cluster-delay` of 60 s, unanswered and considered
failed after 81 s, satisfies it, and so does one that is still waited for after 70 s; one still
waited for after 81 s, or taken for successful then, violates it. -/
def SilenceFails (a : Required) : Prop :=
  ¬ a.answered → a.timeout + a.clusterDelay < a.waited → a.failed

/-- What the cluster did with one configured resource on one node since the node first started.

* `discovery`: the cluster is to probe the resource on this node, and was since the node first
  started: `enable-startup-probes` is not false, no location constraint takes the node out of the
  resource's discovery (`resource-discovery`), and it is not so that the node is a remote node,
  fencing is enabled and the node's attribute `resource-discovery-enabled` is false;
* `steps`: the actions that the cluster executed on the resource there; not `meta-data`, which only
  describes the agent, and not what somebody runs by hand (`crm_resource --force-start`). Of a clone
  whose instances are alike, all instances there count as one resource;
* `probe s`: `s` is a probe, a check whether the resource is active, that the cluster made to find
  that out;
* `done s t`: the execution `s` had ended when `t` began. -/
structure SinceStart (Step : Type) where
  discovery : Prop
  steps : List Step
  probe : Step → Prop
  done : Step → Step → Prop

/-- On a node that first starts, a resource is probed before anything else is done with it there.

Read from "The cluster schedules probes for every configured resource on a node when the node first
starts, in order to determine the resource's current state before it takes any further action". What
this reads into those words, beyond them:

* "before": the probe has ended, not only been scheduled, as only its result determines the state;
* "any further action": on this resource on this node. The words may also mean any action of the
  cluster, or on this resource on any node. This is the weakest reading. Asking the agent for its
  `meta-data` is not meant, as it does nothing with the resource;
* "first starts": the cluster is started on the node after the node booted. Whether a restart of a
  daemon counts, or of the whole cluster on a node that stays up, is left open: the statement is
  about the time since the start that is meant;
* unless probes are turned off: the sentence has no exception, but other texts do:
  `enable-startup-probes` ("Whether the cluster should check the pre-existing state of resources
  when the cluster starts"), and "This behavior can be affected by the `resource-discovery` location
  constraint property" (*Pacemaker Explained*, "Monitoring Resources for Failure");
* a resource that is configured later, while the node is up, is meant too: "When Pacemaker first
  starts a resource, it runs one-time `monitor` operations (referred to as *probes*)" (the same).

Not said: that the probe finds the state out; that a resource with which nothing is done is probed
at all, though the sentence says "every configured resource"; nor that one is probed again after its
history was cleared (see `ErasedRechecked`).

Guest nodes and bundles are meant too, as the sentence says "a node" and we found no text that
excepts them. It can happen that the cluster starts a resource without a probe on a guest that it
has just started itself. That violates this statement. We expect no harm of it, unless the guest
starts the resource by itself as it boots.

Example: a node that starts, on which a database is probed, found stopped and then started,
satisfies it; it is violated if the database is started there first, or while its probe still runs.
-/
def ProbedFirst {Step : Type} (n : SinceStart Step) : Prop :=
  n.discovery → ∀ s ∈ n.steps, ¬ n.probe s → ∃ p ∈ n.steps, n.probe p ∧ n.done p s

/-- What the CIB has of one resource on one node, and what was executed there, at a moment when
nothing is under way: no action runs on the node, none is ordered, and no result is on its way to
the CIB.

* `executed`: the actions that the cluster executed there and that tell the state of the resource
  (probe, start, stop, promote, demote, the two of a migration, reload, recurring check; not
  `notify` or `meta-data`), since the history was last cleared, the one that began last first. A
  recurring check is one action, placed where it was executed for the first time, however often it
  is repeated and whatever it returns later. Left out are recurring checks that were cancelled
  or whose failure was cleared, and those that are to begin at a later time (`interval-origin`). The
  history also counts as cleared when a restart of the controller loses it;
* `recorded`: the entries of the history that belong to these actions, with their `call-id`. One
  action may have two entries, as a failure may be kept beside the last result. An entry that no
  execution made is left out, such as one of `crm_resource --fail` or the failure that the DC
  records as it gives up waiting. -/
structure History (Action : Type) where
  executed : List Action
  recorded : List (Action × Nat)

/-- The entry with the highest `call-id` in the history of a resource is the action that was
executed last.

Read from the three texts on the history above. What this reads into those words, beyond them:

* "just enough to determine the resource's state" is read as: the last action that tells the state
  is there, as without it the entries before tell a state that is over;
* "the order in which actions were executed" is read as: the last of them has the highest number,
  and no other entry the same;
* a recurring check is one action with one number: the text speaks of "actions" and does not say
  what a repetition is. So a check whose result changes does not become the last action;
* a cancelled check, or one whose failure was cleared, need not be recorded, as the entries before
  it still determine the state; and a check that is to begin at a later time is left out, as the
  text does not say whether its number tells when it was ordered or when it first ran;
* when: only when nothing is under way, as a result needs time to be recorded.

It does not say that the entry has the action's present result. Entries of earlier actions may be
there or missing. Nor does it speak of an entry that belongs to none of the actions in `executed`,
such as a late result of an action from before the history was cleared, even if its `call-id` is
higher. The cluster could then misjudge the state.

Example: a node that probed, started and checked a resource, whose history has the start with the
`call-id` 33 and the check with 34, satisfies it; it is violated if a stop that was executed
afterwards is missing, or is there with the `call-id` 32. -/
def HistoryTellsLast {Action : Type} (h : History Action) : Prop :=
  ∀ a, h.executed.head? = some a →
    ∃ i, (a, i) ∈ h.recorded ∧ ∀ b j, (b, j) ∈ h.recorded → j ≤ i ∧ (j = i → b = a)

/-- One start of a resource on a node by the cluster, after a stop of the resource on another node
failed. The resource is meant to run on one node at a time, so it is no clone, and it is no fence
device. Bringing it up by a live migration counts as a start. Everything is meant as it was when the
DC ordered the start.

* `asDefault`: since the stop failed, `on-fail` of the stop was not set to anything but `fence` or
  `block` (the default is "`fence` if `stonith-enabled` is true, otherwise `block`"), and `requires`
  of the resource was not set to `nothing`, nor to `quorum` while fencing was enabled;
* `fenced`: the node of the failed stop had been fenced since (for a guest node: its virtual machine
  or container had been stopped), or an administrator had confirmed that it was down;
* `stopped`: that stop turned out to have succeeded after all, a later stop there had succeeded, or
  a later check there had found that the resource was not running;
* `lost`: fencing was disabled, and at that moment the node was not in the cluster, as far as the DC
  knew: it did not respond, or it had left and not come back. -/
structure StartAfterFailedStop where
  asDefault : Prop
  fenced : Prop
  stopped : Prop
  lost : Prop

/-- A resource that failed to stop on a node is not started elsewhere before the node is fenced or
the resource is known to be stopped there; with fencing disabled, also once the node is lost. This
is for the default `on-fail` and `requires`.

Read from the text on "Failure Response" above, and from "If a resource fails to stop on a node, it
cannot be started on a different node without risking the same type of conflict as split-brain.
Fencing the original node ensures the resource can be safely started elsewhere" (*Pacemaker
Explained*, "Fencing"). What this reads into those words, beyond them:

* before: with fencing enabled, the text gives fencing as the means "to be able to start the
  resource elsewhere", which is read as: not until the fencing has succeeded;
* another way out: the text says that the cluster "will try to stop it again after any failure
  timeout or clearing", and not what follows if that succeeds. We read that the resource may then be
  started elsewhere, and also after a check that finds it stopped. The clearing or the timeout alone
  is not enough;
* a node that is lost while fencing is disabled: the text has no such exception. We take it from
  that on `stonith-enabled`, which speaks of unresponsive nodes in general and not of a stop that
  failed: "If false, unresponsive nodes are immediately assumed to be running no resources, and
  resource recovery on online nodes starts without any further protection (which can mean *data
  loss* if the unresponsive node still accesses shared storage, for example)". That a node which
  left in order counts too is our reading, and so is that the DC's view decides whether a node is
  lost, also where it is wrong. So a resource that still runs on such a node and is started
  elsewhere satisfies this;
* no fence devices: `requires` is "`quorum` for resources with a `class` of `stonith`" by default,
  so they do not wait for fencing. The connection to a remote node is meant, though the cluster may
  fence the remote node instead of the one where the stop failed, which violates this;
* that a stop which was taken for failed and turns out to have succeeded counts as a stop;
* a guest node counts as fenced when its virtual machine or container is stopped: "fencing guest
  nodes associated with a virtual machine means shutting off/rebooting the virtual machine"
  (*Pacemaker Remote*); that the same holds for the container of a bundle is our reading;
* `asDefault` leaves out what the administrator decided otherwise: for `on-fail`, for example,
  `ignore` ("Pretend the resource did not fail"), and for `requires`, `nothing` ("The cluster can
  always start this resource").

It does not say that the node is fenced at all, nor that the resource is started again.

Example: a database that failed to stop on node 1 and is started on node 2 after node 1 was fenced
satisfies it. It is violated if the database is started on node 2 while node 1 still waits to be
fenced, even if node 1 is fenced afterwards; or if fencing is disabled, node 1 is still in the
cluster, and the database is started on node 2 after no more than a clearing of the failure. -/
def FailedStopHolds (s : StartAfterFailedStop) : Prop :=
  s.asDefault → s.fenced ∨ s.stopped ∨ s.lost

/-! ## Fencing before a start

*Pacemaker Explained*, "Resource Meta-Attributes", `requires`: "Conditions under which the resource can be
started", with the value `fencing`: "The cluster can start this resource only if a majority of the configured
nodes are active *and* any failed or unknown nodes have been fenced". The value `unfencing` has the same words
and more. The default is "`quorum` for resources with a `class` of `stonith`, otherwise `unfencing` if
unfencing is active in the cluster, otherwise `fencing` if `stonith-enabled` is true, otherwise `quorum`". -/

/-- One start that the DC orders of a resource with `requires` set to `fencing` or `unfencing`, while fencing
is enabled. `quorate`, `failed` and `unknown` are meant as the DC knew the cluster when it decided on the
start, `fenced` as it knew when it ordered it, since one decision may contain both the fencing and the start
that waits for it.

* `quorumCounts`: `no-quorum-policy` is neither `ignore` nor `freeze`;
* `quorate`: the partition of the DC has quorum;
* `failed n`: the cluster node `n` is configured, and one of these holds. It left the cluster after its
  Pacemaker had joined, without shutting down in order, and has not joined again. Or a resource failed to stop
  on it, where the stop has the default `on-fail`, and since then neither is the resource known to have
  stopped there, nor was the failure cleared or has it expired (`failure-timeout`). A node that is gone
  because a fencing turned it off did not fail by that;
* `unknown n`: the cluster node `n` is configured, `startup-fencing` is true, and the DC's partition has not
  seen `n` in the membership since the cluster started;
* `fenced n`: since the last moment at which `n` became failed in this sense or, if it is unknown, since the
  cluster started, the DC was told that a fencing of `n` succeeded, or an administrator confirmed that `n` is
  down (`stonith_admin --confirm`).

The nodes of Pacemaker Remote are not meant, neither as `n` nor by the start of their connection. -/
structure StartWithFencing (Node : Type) where
  quorumCounts : Prop
  quorate : Prop
  failed : Node → Prop
  unknown : Node → Prop
  fenced : Node → Prop

/-- Before a resource that requires fencing is started, every failed or unknown node has been fenced, and the
partition has quorum.

What this reads into the words quoted above, beyond them:

* *any* failed or unknown node is taken to the letter: also one on which the resource was never active or is
  known to be stopped. So this asks for more than that the resource cannot be active twice;
* a *failed* node: the text does not say what that is. We take it from `stonith-enabled`, which has as
  examples "failed nodes and nodes with resources that can't be stopped", and from "What Is Fencing?", which
  speaks of a node that "is unresponsive to cluster commands". It is our reading that a lost node is not
  failed, or is so no longer, if it shut down in order or joined again; that a stop that failed no longer
  counts if the resource was stopped there after all or the failure was cleared or expired; and that neither
  counts for a node that was removed from the configuration. For the resource that failed to stop,
  `FailedStopHolds` says that the clearing is not enough;
* an *unknown* node: we take it for the "unseen nodes" that the cluster fences at start-up by default
  (`startup-fencing`). A node that is in the membership but whose Pacemaker never joined is not meant;
* *a majority of the configured nodes are active*: read as the quorum that corosync tells, which its options
  can give to fewer nodes (`two_node`). The text on `requires` names no exception. We take it from
  `no-quorum-policy`, of which `ignore` is to "continue all resource management" and `freeze` to "continue
  resource management, but don't recover resources from nodes not in the affected partition". The nodes have
  to be fenced under these two as well;
* *can start*: read as that the DC orders the start. What it knew when it decided counts, also where it was
  wrong, and not a failure that it learned of later; the fencing has to have succeeded by the time of the
  order. A start again on the same node is meant, and so is the start on the target of a live migration, but
  not a promotion;
* *have been fenced*: read as that the DC was told of the success. That the node was really off is not said
  here. That a confirmation by hand counts is our reading, and so is that, where a watchdog is relied on
  (`stonith-watchdog-timeout`), the DC is told of a success once that time has passed;
* *nodes*: only cluster nodes. The text has no such exception for the nodes of Pacemaker Remote, but the
  cluster finds out whether one is up by starting its connection, and may move that connection as the cluster
  node that held it is lost, without having the remote node fenced.

It does not say that the nodes are fenced at all, that the resource is started after that, or, for
`unfencing`, that the node on which it starts was unfenced.

Example: node 3 loses power. The DC has it fenced, is told that this succeeded, and then starts a database on
node 2 that ran on node 3, and a web server that never ran there: both satisfy this. So does a start after
nodes 1 and 2 of three were started, node 3 stayed off, and node 3 was fenced. It is violated if the DC starts
the web server on node 1 while the fencing of node 3 has not ended, or after it failed; or if node 1, alone of
the three, starts anything that requires fencing with the default `no-quorum-policy`. -/
def FencedFirst {Node : Type} (s : StartWithFencing Node) : Prop :=
  (s.quorumCounts → s.quorate) ∧ ∀ n, s.failed n ∨ s.unknown n → s.fenced n

/-! ## What clients ask for

What the documentation says of three requests:

* a node in standby: "When a node is put into standby, all resources will be moved away from the node"
  (*Pacemaker Administration*, "Administrative Modes"), and "A cluster node in standby mode will not run
  resources, but still contributes to quorum, and may fence or be fenced by nodes" (the same, "Moving
  Resources");
* to erase the history of a resource: "Delete resource's history (including failures) so its current state is
  rechecked" (`crm_resource`, `--refresh`); "If resource has any past failures, clear its history and fail
  count. [...] entire history is always clear, to allow current state to be rechecked" (the same,
  `--cleanup`); "This allows us to trigger a re-check of the resource's current status" (*Pacemaker
  Explained*, "Failure Counts");
* to remove a node: "(Advanced) Remove the (stopped) node with the specified name from Pacemaker's
  configuration and caches (the node must already have been removed from the underlying cluster stack
  configuration" (`crm_node`, `--remove`; the closing parenthesis is missing there).

All three are stated for cluster nodes only, though some texts speak of Pacemaker Remote nodes and guest
nodes too: "put them in standby, or do whatever else you'd expect to be able to do with cluster nodes"
(*Pacemaker Remote*, on guest nodes), and "Removing Remote Nodes and Guest Nodes" there. What the texts say
and no statement here does: that a node in standby contributes to quorum and takes part in fencing, that its
repeated checks stop, and that the fail count is cleared.

A part of the cluster has *nothing left to do* when no transition runs and none is due, no message is on its
way that would bring one about, and no action is under way. Repeated checks and the regular look at the
cluster (`cluster-recheck-interval`) do not count as long as they bring nothing new, nor does a time that is
still to come, at which a failure expires or a rule changes. -/

/-- One cluster node at one moment, in the part of the cluster in which it is.

* `standby`: its node attribute `standby` is true in the CIB by which the DC of the part decides;
* `settled`: the part has a DC and nothing left to do;
* `mustFence`: the DC takes the node for one that has to be fenced, and no fencing has succeeded since;
* `active r`: the resource `r`, also one instance of a clone, is active on the node, as far as the history
  of operations tells by which the DC decides;
* `unmanaged r`: `r` is unmanaged there for a reason that *Pacemaker Administration* lists in "Unmanaged
  Resources", such as `is-managed` or maintenance mode, or it is not in the configuration any more and
  `stop-orphan-resources` is false;
* `stopFailed r`: a stop of `r` there failed, and since then neither a later stop nor the fencing of the
  node has succeeded, and the failure was not cleared and has not expired;
* `held r`: `r` may stop only after an action on another resource, by an ordering constraint, a group or as
  what runs inside of it, and that action is the stop of a resource that is itself unmanaged, held or failed
  to stop, or the start or promotion of one that no node may run now. -/
structure InStandby (Resource : Type) where
  standby : Prop
  settled : Prop
  mustFence : Prop
  active : Resource → Prop
  unmanaged : Resource → Prop
  stopFailed : Resource → Prop
  held : Resource → Prop

/-- Once the cluster has nothing left to do, the only resources that are active on a node in standby are those
that it must leave there, unless the node still has to be fenced.

Read from the texts on standby above. What this reads into those words, beyond them:

* from when: the texts say "will be moved away" and "will not run", and no moment. That a resource is
  started on such a node and stopped again is not excluded;
* which resources: the texts say "all". That an unmanaged one may stay is read from "An unmanaged resource
  will not be started or stopped by the cluster" and "Maintenance mode, at any level, overrides other
  administrative modes". That one may stay whose stop failed is read from "If fencing is disabled, then the
  cluster has no way to continue" (*Pacemaker Explained*, "Failure Response"). For one that has to wait, the
  text is that on `Mandatory` orderings: "`then-action` will never be initiated for the `then` resource
  unless and until `first-action` successfully completes for the `first` resource" (*Pacemaker
  Explained*);
* a node that has to be fenced: `stonith-max-attempts` says "How many times fencing can fail for a target before
  the cluster will no longer immediately re-attempt it". That the cluster then waits with all resources of
  the node, not only with one that failed, is our reading;
* what is active: what the DC knows of. A resource may run there without its knowledge, for one where
  `resource-discovery` "removes Pacemaker's ability to detect and stop unwanted instances", or where a failed
  stop is to be ignored (`on-fail`);
* that the resource runs elsewhere afterwards is not said here: "moved away" may be read so, but perhaps no
  other node may run it.

A node that a failure put in standby (`on-fail` set to `standby`) has no such attribute, and is not meant.

"If true, at least one fence device must be configured before resources are allowed to run" (*Pacemaker
Explained*, on `stonith-enabled`). The text does not say what becomes of resources that run without one; by
this statement, a node in standby has to be rid of them too.

Example: a database that was stopped on the node in standby and started on another one, or nowhere as no
other node may run it, satisfies it, and so does one in maintenance mode that is still active there. If
the node does not have to be fenced, a database that is managed, waits for nothing and never failed to stop, and
that is still active there when nothing is left to do, violates it. -/
def StandbyEmpty {Resource : Type} (s : InStandby Resource) : Prop :=
  s.standby → s.settled → ¬ s.mustFence → ∀ r, s.active r → s.unmanaged r ∨ s.stopFailed r ∨ s.held r

/-- The history of one resource on one cluster node, which was erased at the request of a client that was
told that this succeeded, at one moment after that. For a clone whose instances are alike, all instances there
count as one resource.

* `settled`: the part of the cluster in which the node is has a DC and nothing left to do;
* `able`: since the request, the node has stayed a member with its controller running, and was not taken
  for one that has to be fenced; the resource has stayed in the configuration; no location constraint takes
  the node out of the resource's discovery (`resource-discovery`); and `enable-startup-probes` is not false;
* `rechecked`: an operation on the resource there that began after the history was erased has ended, be it a
  check, a start or a stop, and the DC has its result, also if that is a failure. -/
structure Rechecked where
  settled : Prop
  able : Prop
  rechecked : Prop

/-- After the history of a resource on a node was erased, the cluster has looked at the resource there again by
the time it has nothing left to do.

Read from the texts on erasing above. What this reads into those words, beyond them:

* that it happens: the texts give it as the purpose ("so", "to allow"), which is read as a promise;
* from when: they name no moment. **It does not say that the resource is not started elsewhere before
  that**; the texts do not say it either;
* what counts: a start or a stop too, as its result tells of the state. So a cluster that starts the
  resource there without a check before satisfies this;
* when it need not happen: the texts name no exception. For `resource-discovery`, `able` rests on "Never
  perform resource discovery for the specified resource on this node" and "only on this node (and other
  nodes similarly marked as `exclusive`)". The text on `enable-startup-probes` speaks only of "when the
  cluster starts"; that it may turn off the check after an erasure too is our reading. So is the rest;
* where: `--refresh` is documented also as the way to clear a lock of a node that was shut down
  (`shutdown-lock`). A node that is down is not meant.

A clean-up of a resource without failures erases nothing, and is not meant.

Example: a database runs, its history is erased, and the cluster checks it, finds it running and leaves it
alone: that satisfies it. If the node stays up and nothing forbids a check, and the cluster has nothing left
to do although no operation on the database has ended there since the erasure, it is violated. -/
def ErasedRechecked (e : Rechecked) : Prop :=
  e.settled → e.able → e.rechecked

/-- A cluster node that a client had removed, in the part of the cluster in which the client asked.

* `due`: the client was told that the removal succeeded, and the conditions of the text were met as it
  asked: the node was stopped, as the controllers of the part knew, and had been removed from the
  configuration of the cluster stack (Corosync) on every node that was up. Nobody has added it again
  since, and it has not come back;
* `configured`: at the moment when the client is told, the node is among the nodes of the configuration, in
  the CIB of the node on which the client asked;
* `cached`: once the messages that were sent for the request are handled, a controller of the part still
  takes it for a node of the cluster. -/
structure NodeRemoved where
  due : Prop
  configured : Prop
  cached : Prop

/-- A node whose removal succeeded is neither in the configuration nor in the caches.

Read from the text on `--remove` above. What this reads into those words, beyond them:

* that a removal of which the client is told that it succeeded was done: the text says only what the command
  does;
* "configuration" is read as the list of nodes, and "caches" as what the controllers know. What else refers
  to the node, such as a constraint, its state in the CIB, or what other daemons know, is not meant here;
* where: in the part in which the client asked. The text does not mention a node that is parted from it or
  down, which the request does not reach;
* **it does not say that the node stays away**, as when another controller becomes the DC later. If a DC
  writes it into the CIB again before the client is told, that violates this;
* it does not say either that the other nodes are left alone.

Example: a stopped node is taken out of Corosync's configuration and removed, and is then not among the
nodes of the CIB: that satisfies it. If the client is told that the removal succeeded, but the change of the
CIB was refused and the node is still there, it is violated. -/
def RemovedGone (r : NodeRemoved) : Prop :=
  r.due → ¬ r.configured ∧ ¬ r.cached

end PcmkVerif.Spec.Controld
