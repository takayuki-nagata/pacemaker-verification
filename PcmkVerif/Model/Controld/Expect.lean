-- SPDX-License-Identifier: GPL-2.0-or-later
/-!
# The controllers: expected properties of the election, the join, the transitions and the clients

The controllers (`pacemaker-controld`) of the nodes elect one of them, the DC, which decides for the
cluster, and the DC takes the nodes into the cluster one join at a time. These are statements of
what somebody who runs a cluster would take for granted of that. They are **this project's
expectations**: they rest on general reasons, have no authority, and were not approved by the
maintainer. That Pacemaker violates one is an observation, and no proof of a bug.

Those of the election and the join were written before the specification, the design properties and a
model of the controllers, and before the documentation and the C code were read for them, as
`AGENTS.md` ("Order of writing") asks. The authors knew the outline of the election and the join from
the model of the copies of the CIB (`PcmkVerif.Model.Cib.Cluster`), so they were not written in
ignorance of the code. The documentation was read afterwards: each docstring says what it supports,
which is stated in `PcmkVerif.Spec.Controld` where it is definite enough, and what the property adds.
One case was then left out as documented: a node whose CRM feature set is too old to be let in again
(`Part.members`). `PcmkVerif.Model.Controld.Properties` decides them on the states of a model of a
cluster, `expectRecordMatches` and those on the transitions where that has a resource.

That a join does not bring back an older CIB is not repeated here: see
`PcmkVerif.Spec.Cib.JoinHighest` and `PcmkVerif.Model.Cib.Expect`.

Five more are about the *transitions*: what a DC orders the nodes to do with the resources, who
carries it out, and what the DC makes of the results. Two nodes may act as the DC for a while, before
the part settles; the five say what must not happen meanwhile. They were drafted in words when, of the
C code of the transitions, only `daemons/controld/controld_te_events.c` had been read (how the DC takes
up a result), and before the documentation was searched for them. They were put in this form after the
rest had been read. The cases that the docstrings and the fields leave out were named then, each
because nothing goes wrong in it, the cluster cannot know better, or something else answers for it
(fencing, the administrator, the configuration): among them clones and live migration, nodes that were
parted, a resource that somebody starts by hand, and a check that is repeated without a new result. The
documentation was searched for them last: each docstring says what the documentation supports, and what
is definite enough is in four statements of `PcmkVerif.Spec.Controld`.

The last seven are about what an administrator asks of the cluster with the *clients*: to erase the
history of a resource (`crm_resource --cleanup`, which does it where there is a failure, and
`--refresh`), to remove a node (`crm_node --remove`), and to keep a node free of resources (standby).
They were drafted in words before the documentation and the C code were read for these requests, though
with the outline of the transitions known, and put in this form after both had been read. The cases that
the docstrings leave out were named then, each with its reason; none is left out because Pacemaker seems
to violate it. What the documentation supports of three of them is in `PcmkVerif.Spec.Controld`, written
last. The three on the erasure of a history and the two on standby are decided
(`PcmkVerif.Model.Controld.Properties`); those on the removal of a node are not, as no model has that
request. They are not about how the
attribute manager counts failures, which `--cleanup` and `--refresh` also reset.

The properties are the definitions with the prefix `expect`.
-/

namespace PcmkVerif.Model.Controld.Expect

/-- One part of the cluster at one moment: nodes that can all communicate with each other, and with
no other node. `Node` has only nodes that are meant to run a controller of their own.

* `members`: its nodes that are up, on which the cluster was started since they last booted and
  nobody has asked it to stop. A node whose controller gave up is one of them, though it names no
  DC, but not one that dropped out and that the cluster may not take in again because its CRM
  feature set is older: "If the CRM feature set is changing in the Pacemaker version you are
  upgrading to", then "If one of the older nodes drops out of the cluster for any reason, it will
  not be able to rejoin until it is upgraded" (*Pacemaker Administration*, "Rolling (node by
  node)");
* `settled`: no step is left that would start an election or a join or change any of the following,
  without a new request or fault: no message is on its way that would, no timer will run out that
  would, and no node is starting or stopping. A node that waits for something that will never come
  does not keep the part from being settled;
* `isDc n`: the controller of `n` runs and acts as the DC;
* `namesDc n`: the node that the controller of `n` takes for the DC, if it runs and takes any;
* `counted n`: a node that acts as the DC counts `n` as a node of the cluster that it can use,
  whether `n` is one of the part or not. A node that an administrator keeps free of resources
  is counted.

upstream: none (what our expectations are about) -/
structure Part (Node : Type) where
  members : List Node
  settled : Prop
  isDc : Node → Prop
  namesDc : Node → Option Node
  counted : Node → Prop

/-- **A settled part has one DC, and all its nodes agree which.**

Expected after any faults, once they are over, in each part, also in one without quorum: that part
too needs a node that decides, if only to stop what must not run there. The harm: with two DCs a
resource may get contradicting orders, with none nothing is recovered any more, and a node that
takes another for the DC sends its results to the wrong one. A node whose controller gave up
is out of the cluster though nobody took it out.

It says nothing of a part that never settles, for which there is `expectSettles`.

The documentation says that "one node in a Pacemaker cluster will be elected DC": see
`PcmkVerif.Spec.Controld.OneDc`, and `DcRecorded` there for what the CIB says of it. This adds that
every controller agrees, and that every node which should have one has one that runs.

Example: three nodes that all take node 2 for the DC, which acts as one, satisfy it. Three nodes
of which 1 and 2 both act as the DC violate it, and so do three without a DC, three of which one
names a DC that has left, and three of which one has no running controller.

upstream: none (an expectation of ours) -/
def expectOneDc {Node : Type} (p : Part Node) : Prop :=
  p.settled → p.members ≠ [] →
    ∃ d ∈ p.members, ∀ n ∈ p.members, (p.isDc n ↔ n = d) ∧ p.namesDc n = some d

/-- **In a settled part the DC counts exactly the nodes that are there.**

Expected after any faults, once they are over, of nodes that run the same version of Pacemaker. The
harm: a node that is there and not counted stays unused, or is fenced though it is healthy; one that
is counted and gone is given resources that then run nowhere.

The documentation comes near it, and does not say it: the controller maintains "a consistent view of
the cluster membership" (*Pacemaker Explained*, "Pacemaker Architecture"), and the join state of a
node tells "whether it is eligible to run resources" ("Node State"). It does not say that every node
which is there gets that far, and for one whose controller never appears among the others, it has
the cluster wait without end unless told otherwise (`node-pending-timeout` in *Pacemaker Explained*,
"Cluster Options", 0 by default: "A value of 0 means never fence pending nodes").

Example: a node that restarts, joins and is counted again satisfies it; one whose join the DC
dropped halfway, and that waits for an offer that never comes, violates it.

upstream: none (an expectation of ours) -/
def expectAllCounted {Node : Type} (p : Part Node) : Prop :=
  p.settled → p.members ≠ [] → ∀ n, p.counted n ↔ n ∈ p.members

/-- What happens in one part after the last request and the last fault, step by step.

* `settled k`: the part is settled after `k` steps, in the sense of `Part.settled`;
* `fair`: every message sent is delivered, every running node goes on taking steps, every timer that
  is set and not stopped runs out, and from some time on no timer runs out while what it waits
  for can still come (a request or its answer is on its way, or a running node has yet to
  handle one).

A part in which nothing more happens goes on with steps that change nothing.

upstream: none (what our expectations are about) -/
structure Aftermath where
  settled : Nat → Prop
  fair : Prop

/-- **A part settles by itself**: once no request and no fault comes any more, there is a time after
which no election and no join is started, and the DC and the nodes it counts stay the same.

Expected after any faults. The harm: while the nodes elect a DC or join, the DC may start nothing,
so that resources that failed stay down as long as it goes on.

It does not say how soon, though a user minds that too. Without it the statements about a settled
part would say nothing of a cluster that elects a DC again and again. An election that starts again
because its timer is shorter than an answer takes is not meant (`fair`): in a model whose timers run
out at any time, such a run is no violation.

The documentation says of a DC that failed that "a new one is quickly established" (*Pacemaker
Explained*, "Pacemaker Architecture"), and of an election without a winner that "the node that
initiated the election will declare itself the winner" after `election-timeout` (*Pacemaker
Explained*, "Cluster Options"; the option's own description says instead: "Declare an election
failed if it is not decided within this much time"). By either an election ends. That none follows
it without a cause, and that the joins end, is added here.

Example: a part that holds two elections, as two nodes called for one at the same time, then a
join, and then rests satisfies it; two nodes that each start a new election whenever the other wins
violate it.

upstream: none (an expectation of ours) -/
def expectSettles (a : Aftermath) : Prop :=
  a.fair → ∃ k, ∀ j, k ≤ j → a.settled j

/-- One node taken into the cluster by one join, up to the first decision of the DC after it to
start, stop or place a resource that relies on the record of this node. Having the node find out
what runs on it is no such decision.

* `actual r`: the state in which resource `r` was active on that node when the node reported to the
  DC in this join, as it was and not only as the node knew it; none if `r` was not active there;
* `recorded r`: the state in which `r` is active on that node by the record from which the DC makes
  that decision; none if the record has nothing of `r` or says that it is not active;
* `changed r`: something happened to `r` on the node after its report, or its record was changed by
  a later request.

upstream: none (what our expectations are about) -/
structure Admission (Resource State : Type) where
  actual : Resource → Option State
  recorded : Resource → Option State
  changed : Resource → Prop

/-- **When a node has joined, the DC decides from what really runs there**: from a record that has
the resources that were active on the node when it reported, in their states, and no others.

Expected under every fault, for every join that completes, also when a daemon of the node was
restarted and has to find out again what runs. The harm: a resource that runs there and is not in
the record is started on a second node, which may destroy its data; one that is in the record and
does not run is not started anywhere.

The documentation says how the cluster learns what runs on a node that starts: it probes every
resource there "in order to determine the resource's current state before it takes any further
action" (*Pacemaker Explained*, "Node History"). That the record is right for a node that was
running all the time and joins again is added here.

Example: a node that lost contact, went on running a database, and came back with the database in
the DC's record satisfies it; if the record is the one from before, in which the database was
stopped, it is violated, and so it is if the node reports nothing, having lost what it knew, and the
DC decides without finding out.

upstream: none (an expectation of ours) -/
def expectRecordMatches {Resource State : Type} (a : Admission Resource State) : Prop :=
  ∀ r, ¬ a.changed r → a.recorded r = a.actual r

/-! ## The transitions -/

/-- One operation on a resource (a start, a stop, a check of its state), as it begins on a node: as the
node first has the resource agent called for it. That a check which is repeated at an interval runs
once more is no beginning.

A *term* is the time for which one node acts as the DC, from when it becomes the DC until it stops
being it; a node that becomes the DC again begins another.

* `orderedIn`: the term in which a DC ordered the operation;
* `joined`: the terms whose DC has taken the node into the cluster, by a join that the node completed
  before the operation begins, the latest first.

upstream: none (what our expectations are about) -/
structure Begun (Term : Type) where
  orderedIn : Term
  joined : List Term

/-- **A node does not begin what an earlier DC ordered once it has joined a new one.**

Expected under every fault, also when messages or the node are slow. The harm: the new DC decides from
what the node reported as it joined, and does not know of the order. A resource that then starts there
may be started on another node too, and one that then stops there is down though the DC takes it for
running.

An operation that began before the node joined the new DC is not meant, though it may end afterwards.
No property here says that the new DC has to know of it at once (`expectRecordMatches` leaves out what
changes after the node's report); what must not come of it is said by `expectNotActiveTwice` and
`expectRecordCurrent`. Nor is the order of a DC that the node never joined meant, as a DC orders
only nodes that it has taken in.

Example: a node that gets an order to start a database, joins a new DC before it has begun, and drops
the order satisfies it; if it starts the database after all, it violates it. A node that joins the same
DC twice in one term, and carries out what that ordered in between, satisfies it.

We found nothing in the documentation on what becomes of an order when the DC changes.

upstream: none (an expectation of ours) -/
def expectOrdersCurrent {Term : Type} (b : Begun Term) : Prop :=
  ∀ t earlier, b.joined = t :: earlier → b.orderedIn ∈ earlier → b.orderedIn = t

/-- Where the resources are active at one moment.

* `single r`: `r` is meant to be active on one node at a time: no clone, and not in the middle of a
  live migration;
* `connected r n m`: the nodes `n` and `m` can communicate, and have been able to since `r` was last
  inactive on one of them;
* `active r n`: `r` is active on `n`, from when its start begins there until a stop of it has
  succeeded, a check has found that it is not running, or the node is down.

upstream: none (what our expectations are about) -/
structure Placement (Node Resource : Type) where
  single : Resource → Prop
  connected : Resource → Node → Node → Prop
  active : Resource → Node → Prop

/-- **A resource that is meant to run once does not run on two nodes that can communicate.**

Expected under every fault of the nodes, the daemons and the network, also while the DC changes. The
harm: two instances that write to the same storage may destroy the data.

Nodes that were parted are not meant, also after the partition is over, until the resource has stopped
on one of them: what keeps a resource from running on both sides is fencing, which this says nothing
of. Neither is a resource that somebody starts by hand, nor one whose agent says that it has stopped,
or does not run, when it does, nor one whose failure to stop the configuration has the cluster ignore.

Example: a database whose start is still going on on node 1 as the DC fails, and that the next DC
starts on node 2 meanwhile, violates it; so does one that is started on node 2 before its stop on
node 1 is over.

The documentation presupposes it, and does not say when it holds: `multiple-active` is "What should the
cluster do if it ever finds the resource active on more than one node?" (*Pacemaker Explained*). What
it says of a stop that failed is stated in `PcmkVerif.Spec.Controld.FailedStopHolds`, and that a
resource is probed first on a node that starts in `ProbedFirst` there. This adds every other way to run
a resource twice, and that it matters at every moment. Where fencing is disabled, the documentation
lets a resource be started elsewhere as soon as its node does not respond (`stonith-enabled`). If the
two nodes can still communicate, as when only the controller of one failed, that violates this property
though it is documented.

upstream: none (an expectation of ours) -/
def expectNotActiveTwice {Node Resource : Type} (p : Placement Node Resource) : Prop :=
  ∀ r n m, p.single r → p.connected r n m → p.active r n → p.active r m → n = m

/-- One operation that a DC ordered as a part of a transition, at one moment while that runs.

* `ended`: the result with which this very order has ended on its node: that of the operation carried
  out for it, or the failure with which the node answers that it cannot or will not carry it out; none
  if there is neither yet;
* `counted`: the result with which the DC counts it as ended; none if it does not yet, or if it has
  given up waiting for it, as when the node is lost or does not answer in time, and lets nothing go on
  that waits for its success. If it does let that go on, it counts the operation as a success.

upstream: none (what our expectations are about) -/
structure Awaited (Result : Type) where
  ended : Option Result
  counted : Option Result

/-- **The DC takes no other result for that of an operation it ordered**: neither that of another
operation, nor that of the same operation ordered in an earlier transition or by an earlier DC.

Expected under every fault, however late a result arrives. The harm: what waits for the operation
goes on too early, so that a resource is started on one node before it has stopped on another.

A DC may give up on an operation, but then has to take it for failed. Operations for whose result the
DC is not meant to wait are left out: one that is ordered to be so, and a repeated check whose first
run is put off for long.

Example: a DC that orders a stop, gets the late result of a stop that was ordered before, and still
waits satisfies it; one that then orders the start elsewhere violates it, and so does one that orders
it since no answer to the stop came in time, while that still runs.

The documentation says only when the DC considers an action failed for want of an answer
(`PcmkVerif.Spec.Controld.SilenceFails`), and that an entry of the history has a `transition-key` of,
among others, the numbers of the action and the transition and the UUID of the controller that
scheduled it (*Pacemaker Explained*, "Node History"), but not what the DC does with a result that comes
later or belongs to another operation.

upstream: none (an expectation of ours) -/
def expectResultOwn {Result : Type} (a : Awaited Result) : Prop :=
  ∀ v, a.counted = some v → a.ended = some v

/-- What the nodes of one part did with the resources, and what the record says of it, at one moment.

* `members`: as in `Part`;
* `settled`: as in `Part`, and no operation is ordered, runs, or has a result on its way, but for
  repeated checks whose result stays the same;
* `last n r`: the operation on `r` that ended last on the node `n` since that was booted, with its
  result, among those that tell in which state `r` is; none if there was none. A repeated check counts
  only the first time and when its result is another than the time before, and not once it is no longer
  to be repeated;
* `recorded n r`: the operation, with its result, that the record from which the DC decides has as the
  last on `r` on `n`, among the same operations;
* `erased n r`: the record of `r` on `n` was removed on request, or as `r` is no longer configured,
  and no operation on `r` ended there since;
* `givenUp n r`: what the record has as the last on `r` on `n` is the failure that the DC recorded as
  it gave up waiting for an operation, and neither that operation nor a later one on
  `r` has ended on `n`.

upstream: none (what our expectations are about) -/
structure Records (Node Resource Result : Type) where
  members : List Node
  settled : Prop
  last : Node → Resource → Option Result
  recorded : Node → Resource → Option Result
  erased : Node → Resource → Prop
  givenUp : Node → Resource → Prop

/-- **Once a part has settled, the record of each resource is that of the last operation on it.** No
result is lost, and none that arrives late replaces a newer one.

Expected after any faults, once they are over. The harm: a resource that runs is taken for stopped and
started on a second node, or one that is down is taken for running and not started.

It is about the operations of the cluster; whether the resource is still in the state in which the last
of them left it is for the next check to find out. For a node that has just joined there is
`expectRecordMatches`. A failure that the DC recorded for an operation that never ended is not meant
(`givenUp`): the DC cannot know better, and takes the resource for failed, not for stopped. If the
operation did end, or a later one, its result has to replace that failure.

Example: a node that stops a resource and starts it again, whose record ends with the start, satisfies
it; if the result of the stop is written after that of the start, and stays, it is violated.

The documentation says that the record is "just enough to determine the resource's state" and is
ordered by `call-id` (*Pacemaker Explained*, "Node History"): see
`PcmkVerif.Spec.Controld.HistoryTellsLast`. This adds the result of the operation, also a new one of a
repeated check, and that no late result of an operation from before the history was cleared is taken
for the last once another operation has ended there since.

upstream: none (an expectation of ours) -/
def expectRecordCurrent {Node Resource Result : Type} (s : Records Node Resource Result) : Prop :=
  s.settled → ∀ n ∈ s.members, ∀ r, ¬ s.erased n r → ¬ s.givenUp n r →
    s.recorded n r = s.last n r

/-- A transition that runs at some time after the last request and the last fault, step by step from
then on. It may have begun before them or since.

* `over k`: after `k` steps it no longer runs: it was completed, or given up;
* `fair`: as in `Aftermath`, and every operation that runs ends, if only as its timeout runs out.

upstream: none (what our expectations are about) -/
structure Remaining where
  over : Nat → Prop
  fair : Prop

/-- **A transition ends**, once no request and no fault comes any more.

Expected after any faults, whatever became of the operations that were ordered, for the transition that
ran as the last fault came and for every later one, such as the one that recovers from it. The harm: a
DC does not decide anew while a transition runs, so that nothing is recovered any more.

It does not say how soon.

Example: a transition whose DC waits for the result of a start on a node that has crashed, and gives
up on it, satisfies it; one whose DC waits for that result for ever violates it.

The documentation supports it for an operation without an answer, which the DC considers failed after
some time (`PcmkVerif.Spec.Controld.SilenceFails`). It does not say that the transition then ends.

upstream: none (an expectation of ours) -/
def expectTransitionEnds (t : Remaining) : Prop :=
  t.fair → ∃ k, t.over k

/-! ## What clients ask for -/

/-- One start that a DC orders of a resource which is meant to run on one node at a time (for one that
may run on several, a second start does no harm), as a part of a transition for which it asked its
scheduler at some moment.

* `erased n`: before that moment, the history of the resource on the node `n` was erased on request, the
  client was told that this succeeded, and the erasure had reached the CIB of the node that is the DC; and
  the configuration lets the cluster check the resource there;
* `checked n`: an operation on the resource that began on `n` after the latest such erasure has ended and
  told in which state the resource is there: a check, or a start or a stop;
* `gone n`: `n` is not, or no longer, in the part of the DC.

upstream: none (what our expectations are about) -/
structure StartAfterErase (Node : Type) where
  erased : Node → Prop
  checked : Node → Prop
  gone : Node → Prop

/-- **After the history of a resource was erased, the DC finds out its state before it starts it**, on
whatever node it starts it.

Expected under every fault, also when the DC changes after the request. The harm: a resource that runs
is taken for stopped, as nothing is recorded of it, and started on a second node, which may destroy its
data.

A node that is gone is not meant: what keeps the resource from running there as well is fencing. Nor is a
start of a transition that was decided before the erasure, or before the DC's CIB had it, as that rests on
what was still recorded. And where the administrator had the cluster not look for the resource
(`resource-discovery`: "Never perform resource discovery for the specified resource on this node",
*Pacemaker Explained*), it is for them to see that it does not run there.

The documentation says why the history is erased: "Delete resource's history (including failures) so its
current state is rechecked" (`crm_resource`, `--refresh`), and of `--cleanup`, "entire history is always
clear, to allow current state to be rechecked". That it is rechecked at all is
`PcmkVerif.Spec.Controld.ErasedRechecked`. That nothing is started before that is added here.

Example: a database that runs on node 1, whose history there is erased, and that is checked there and
found running, with no start ordered, satisfies it; if the DC orders its start on node 2 before the check
on node 1 has ended, it is violated.

upstream: none (an expectation of ours) -/
def expectCheckedAfterErase {Node : Type} (s : StartAfterErase Node) : Prop :=
  ∀ n, s.erased n → s.checked n ∨ s.gone n

/-- One resource on one node, from when a client asks to erase its history there until the part has
settled after that.

* `healthy`: at the request, the resource was active there and worked: the last operation on it had
  succeeded, whatever had failed before;
* `stopped`: the cluster stopped it there since, if only to start it again;
* `otherCause`: something besides the erasure gave the cluster reason to: another request or a change of
  the configuration, a fault, a new failure of the resource, or that failures which were erased, on
  whatever node, of it or of one that it is placed with, had kept it from a node that it prefers.

upstream: none (what our expectations are about) -/
structure Erasure where
  healthy : Prop
  stopped : Prop
  otherCause : Prop

/-- **To erase the history of a resource does not disturb the resource**: one that runs well goes on
running.

Expected whenever the request comes, also while a transition runs or the nodes elect a DC. The harm: a
request that is meant to tidy up interrupts a service.

That checks which are repeated stop for a while is not meant, nor what the erasure of a failure brings
about by design, such as the return of a resource to a node on which it had failed.

The documentation says only that the state is rechecked (see `expectCheckedAfterErase`), not that nothing
else happens.

Example: a database that runs, whose history is erased, and that is checked and left alone satisfies it;
one that is stopped and started again because the cluster no longer knew that it ran violates it.

upstream: none (an expectation of ours) -/
def expectEraseHarmless (e : Erasure) : Prop :=
  e.healthy → e.stopped → e.otherCause

/-- What the record says of failures that were erased, in one part at one moment.

* `members`, `settled`: as in `Records`;
* `erased n f`: the failure `f` of an operation on the node `n` came about (the operation ended with it, or a
  DC gave up waiting), and after that the history of the resource on `n` was erased on request, and the
  client was told that this succeeded. If the same operation fails once more, as a check that is repeated
  or one that a DC had given up may do, that is another failure;
* `tells n f`: the history from which the DC decides has the failure `f` on `n`.

upstream: none (what our expectations are about) -/
structure ErasedFailures (Node Failure : Type) where
  members : List Node
  settled : Prop
  erased : Node → Failure → Prop
  tells : Node → Failure → Prop

/-- **A failure that was erased does not come back** once the part has settled: neither by a result that
arrives late, nor by what a node reports as it joins, nor with another DC.

Expected after any faults, once they are over. The harm: the cluster still acts on trouble that was mended,
though the administrator was told that the failure is gone: it has a node fenced for a stop that failed,
or keeps a resource from a node for an error that bans it there. (How often a resource failed is counted
elsewhere, by the attribute manager, and not meant.)

A failure that happens after the erasure is a new one, also if the operation had begun before. An erasure
that was made in a part whose changes of the CIB were replaced as it met another part is not meant: those
are lost by design (`PcmkVerif.Model.Cib.Expect`).

`expectRecordCurrent` leaves out a resource whose history was erased until another operation has ended
there. This one is about that time too.

The documentation says that the entire history is cleared and that "all failed operations will disappear
from the status display" (*Pacemaker Explained*, "Failure Counts"), but not that they stay away.

Example: a failed start whose history is erased, and that is no longer recorded after the DC has changed,
satisfies it; if the next DC takes it from the report of the node, which had kept it, it is violated.

upstream: none (an expectation of ours) -/
def expectFailureErased {Node Failure : Type} (s : ErasedFailures Node Failure) : Prop :=
  s.settled → ∀ n ∈ s.members, ∀ f, s.erased n f → ¬ s.tells n f

/-- What one part makes of nodes that were removed, at one moment.

* `members`, `settled`: as in `Part`;
* `removed p`: a client asked to remove the node `p` and was told that this succeeded; `p` had been
  stopped, and taken out of the configuration of corosync, before; and since then nobody has added it
  again and its controller has not joined;
* `takes n p`: the controller of `n` still takes `p` for a node of the cluster, be it as one that is
  down: it would wait for it, have it fenced, or write it into the CIB;
* `recorded n p`: the copy of the CIB on `n` has `p` among the nodes, or has a state of it.

upstream: none (what our expectations are about) -/
structure Removed (Node : Type) where
  members : List Node
  settled : Prop
  removed : Node → Prop
  takes : Node → Node → Prop
  recorded : Node → Node → Prop

/-- **A node that was removed stays removed**: once the part has settled, none of its nodes takes it
for a node of the cluster, and no copy of the CIB has it, until it joins again.

Expected after any faults, once they are over, also when the DC or the membership changes after the
request. The harm: the cluster waits for a node that does not exist any more, or has it fenced, and shows
it to the administrator, who was told that it is gone.

A removal that was made in a part whose changes of the CIB were replaced as it met another part is not
meant, as for `expectFailureErased`. But a node that was not in the part at the request, and so missed
it, is meant: the administrator cannot see that it still knows the removed node.

The documentation says what the request does, "Remove the (stopped) node with the specified name from
Pacemaker's configuration and caches", and its condition, "the node must already have been removed from
the underlying cluster stack configuration" (`crm_node`, `--remove`), which `removed` takes over.
`PcmkVerif.Spec.Controld.RemovedGone` states that it is gone right after the request. That the node does not
come back is added here.

Example: a cluster of three nodes from which node 3 is removed, and that goes on with two satisfies it; if
a new DC writes node 3 into the CIB again, as its controller still knew it, it is violated.

upstream: none (an expectation of ours) -/
def expectRemovedStaysOut {Node : Type} (s : Removed Node) : Prop :=
  s.settled → ∀ p, s.removed p → ∀ n ∈ s.members, ¬ s.takes n p ∧ ¬ s.recorded n p

/-- One request to remove a node, whether it succeeds or not.

* `named`: the node that it names;
* `before q`, `after q`: how the cluster stands to the node `q` right before the request, and once that has
  ended and all messages about it have been handled: whether it knows it and counts it, what the CIB
  has of it, and what runs there;
* `changed q`: something else happened meanwhile that changes this.

upstream: none (what our expectations are about) -/
structure Removal (Node Standing : Type) where
  named : Node
  before : Node → Standing
  after : Node → Standing
  changed : Node → Prop

/-- **To remove a node leaves the others as they are.**

Expected whenever the request comes, and also of other nodes that are down at the time. The harm: a node
that is down for maintenance is forgotten with the one that was removed, and with it what is configured
and recorded of it.

That the part gains or loses quorum as there are fewer nodes is a matter of corosync and counts as another
change.

The documentation speaks of "the (stopped) node with the specified name" (`crm_node`, `--remove`), and
does not say that nothing happens to the others.

Example: node 3 is removed while node 2 is down, and node 2 is still known as a node that is down: that
satisfies it. If all nodes that are down are forgotten, it is violated.

upstream: none (an expectation of ours) -/
def expectRemovesOnlyNamed {Node Standing : Type} (r : Removal Node Standing) : Prop :=
  ∀ q, q ≠ r.named → ¬ r.changed q → r.after q = r.before q

/-- Nodes in standby in one part, at one moment.

* `members`: as in `Part`; `settled`: as in `Records`;
* `standby n`: a client put `n` in standby and was told that this succeeded, and nobody has taken it out
  of standby since;
* `active r n`: the resource `r`, also an instance of a clone, is active on `n`;
* `kept r n`: a stop of `r` on `n` failed, or the configuration keeps the cluster from stopping it (it is
  not managed, or in maintenance), or it may stop only after another resource that is kept there.

upstream: none (what our expectations are about) -/
structure Standby (Node Resource : Type) where
  members : List Node
  settled : Prop
  standby : Node → Prop
  active : Resource → Node → Prop
  kept : Resource → Node → Prop

/-- **No resource runs on a node in standby** once the part has settled.

Expected after any faults, once they are over, also when the DC changed after the request. The harm: an
administrator who takes the node down for maintenance interrupts a service that was to have moved away.

A request that was made in a part whose changes of the CIB were replaced as it met another part is not
meant, as for `expectFailureErased`; nor is standby that is set only until the node restarts, once it
has.

The documentation says it: "When a node is put into standby, all resources will be moved away from the
node" (*Pacemaker Administration*, "Administrative Modes"), and "A cluster node in standby mode will not run
resources" (the same, "Moving Resources"). `PcmkVerif.Spec.Controld.StandbyEmpty` states it
for the attribute in the CIB by which the DC decides, as far as the DC knows what is active, and unless the
node has to be fenced. This starts from what the client was told, so it is violated also if the request is
lost, and is about what really runs there, on every member of the part.

Where the cluster has given up fencing the node (`stonith-max-attempts`), resources that never failed may
stay there too, by design; such a violation is to be read as that.

Example: a database that is stopped on the node put in standby, and started elsewhere or nowhere,
satisfies it; one that still runs there after a new DC was elected violates it.

upstream: none (an expectation of ours) -/
def expectStandbyEmpty {Node Resource : Type} (s : Standby Node Resource) : Prop :=
  s.settled → ∀ n ∈ s.members, s.standby n → ∀ r, s.active r n → s.kept r n

/-- One start of a resource that a DC orders as a part of a transition.

* `node`: the node on which it is to start;
* `standby n`: a client had put `n` in standby and been told that this succeeded, and before the DC
  asked its scheduler for this transition, the change had reached the CIB of a node while
  that was the DC of this part, be it the one that asks or one before it; and nobody had taken `n` out of
  standby by then. It counts also if the DC that asks never got the change, or lost it.

upstream: none (what our expectations are about) -/
structure StartOrdered (Node : Type) where
  node : Node
  standby : Node → Prop

/-- **Nothing is started on a node in standby** by a transition that was decided after the node was put
there.

Expected under every fault, also right after the DC changed. The harm: a service moves to a node that is
about to be taken down. `expectStandbyEmpty` does not see that if the cluster corrects it later.

A start of a transition that was decided before any DC of the part knew of the request is not meant: what
a client is told may be ahead of the CIB of another node. Left out are the same requests as in
`expectStandbyEmpty`.

The documentation calls standby a node attribute "which tells the cluster 'don't let anything run
here'" (*Pacemaker Administration*, "Moving Resources"), but not from which moment on.

Example: a DC that is computing a transition as node 2 is put in standby, orders a start there, and then
stops the resource again satisfies it; one that decides anew after the request and orders a start on node
2 violates it.

upstream: none (an expectation of ours) -/
def expectNoStartInStandby {Node : Type} (s : StartOrdered Node) : Prop :=
  ¬ s.standby s.node

end PcmkVerif.Model.Controld.Expect
