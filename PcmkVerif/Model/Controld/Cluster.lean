-- SPDX-License-Identifier: GPL-2.0-or-later
import PcmkVerif.Model.Cib.Cluster
import PcmkVerif.Model.Controld.Transition

/-!
# The controllers: the cluster

The global state of a cluster of controllers (`PcmkVerif.Model.Controld.Node`) and its events, as a
transition system for `PcmkVerif.Model.Explore`. One event is one step of one controller (a message,
a change of the process group or of the membership, a timer, an answer of its CIB manager) or of the
environment (a fault, a controller that is started).

**Delivery** is as in the model of the copies of the CIB (`PcmkVerif.Model.Cib.Cluster`): what a
controller sends waits in its outbox until corosync puts it in the total order (`order`), a change of
the process group is ordered with the messages, and as a part splits, the nodes that stay together
may miss the latest broadcasts of those they part from, alike (`Cluster.cuts`). A controller learns of
corosync's *membership* and quorum from another connection, so those changes wait in a list of their
own (`Member.views`) and may come before or after what the process group brings. With
`Bounds.jointViews` they come right after it instead, which leaves out runs but makes the states of a
cluster of two nodes few enough to explore them all.

**A step and its messages.** The first message of a step is ordered in that step, and a controller
with messages left in its outbox does nothing until they are ordered (`Member.work`); what others
send may come between them. That leaves out no order of the messages: a step that upstream takes
before its first message is ordered may as well be taken just then, and what the controller does
before its last message is ordered, just after that. What it leaves out is a fault, an early timer or
a step of the CIB between a step and its first message: a DC that wrote its name to the CIB and
crashed, or was cut off, before anything that it sent was delivered. Nor does a controller that dies
alone (`kill`) take messages with it that it has not sent yet.

**The CIB** is only its version, the DC that it names (`dc-uuid`), and what is said below of a resource, of
standby and of a node that is gone. What a DC writes reaches the
copies of its part at once, and a synchronization copies the CIB of the node asked to its part, but
for copies that are newer, in the step in which the DC learns that it ended. Versions change only by
a client (`change`, within its budget): upstream almost every write of the DC counts one, which would
leave no end to the states.

**Timers** run out only when nothing else is left to do in the part of the node, so that a timeout is
longer than whatever it waits for; `Budget.earlyTimers` allows as many that run out before. Which of
several timers runs out first is open, whatever their lengths.

**Processor time** is a number per controller, compared by the elections. The initial states have
every order of them; a controller that is started again has 0, and `Budget.cpuTicks` allows as many
steps in which one uses more. The order in which the controllers were started (`Member.rank`) is
kept apart from it.

**Loose runs** (`Cluster.loose`) are for the validation of traces, not for the explorations. They have
what upstream does and the explorations leave out: a message is ordered some time after the step
that sent it, and the node goes on meanwhile; a controller joins the process group some time after
it was started (`Kind.join`); the state machine runs in a step of its own (`Kind.resume`,
`Node.deferred`), also when something that is not modelled wakes it (`Kind.wake`); a client changes
the nodes or the status in the CIB, so that the DC calls for an election (`Kind.edited`); and no
budget applies (`looseKinds`). As the scheduler answers (`Kind.graphStarts`) or is asked to run again
(`Kind.recalculate`), the state machine still runs at once (`atOnce`): upstream another event may come
in between.

**Faults**, each within its budget: a part splits (`partition`), a node crashes and boots again
(`crash`, `boot`), a controller dies alone (`kill`), and a synchronization or the update of a record
fails though nothing is in its way (`Budget.cibFailures`). Parts may always merge, and a controller
that is gone is always started again, unless it asked not to be (`Node.staysDown`).

**The transitions** of the DC start as the scheduler answers. That something has the scheduler run again
is within a budget (`Budget.transitions`). Without a resource, they have no contents and may end at any
time.

**A resource** (`Bounds.resource`) gives them contents (`PcmkVerif.Model.Controld.Graph`): it is meant to
run on one node at a time, and in a settled cluster it runs on one at the start. A node carries out the
operations on it one after another (`Exec.queue`), also when its controller is gone. How one ends is told to
the controller that runs then, also if an earlier one gave it, and lost if none does. An operation ends in
one step with the record of it in the CIBs of the part and with what the DC makes of that; its beginning is
recorded as it is given to the executor. The time for a result is a timer like the others.

As the scheduler runs, a client may have the resource moved, within a budget (`Budget.moves`). A client may
also have the history of the resource on a node erased (`Budget.erases`). The executor then drops the
resource, but goes on with an operation that is under way (`Exec.loose`), and what is ordered after that waits
until it has ended (`Design.designInTurn`). The deletion of the record is one step with what the controller does.
The result of an operation that was dropped goes to the DC as a message, which it may also take before it sees
the deletion (`early`). Or a client puts a node in standby, or takes it out again (`Budget.standbys`): that is
a change of the CIBs of a part, which a synchronization of the CIB copies. Loose runs have no resource.

**A node that is gone** (`Bounds.removed`): without a resource, the last node may be down and out of Corosync's
configuration from the start. A client removes it (`Budget.removals`) in two steps: the controllers of the part
are told to forget it, and then it is deleted from the CIBs of the part (`Removal`).

**Fencing** (`Bounds.fencing`): the scheduler then has nodes fenced (`fencingPlans`), and a client may ask for it
(`Budget.fenceRequests`). The device turns the node off, which is a crash outside of the budget for crashes; it may
boot at once. After that the fencing ends, and then the DC that asked is answered and each controller of the
executor's part gets the news (`Fencing`). That follows at once (`Cluster.urgent`), or within a budget
(`Budget.lateNews`) at any time, to each controller in the order in which its fencer sent it, also after the node has
booted. A fencing may fail, or the answer
that it failed may come because it took too long, while its success comes to the controllers later
(`Budget.fenceFailures`). The CIBs then have the states of the nodes (`Member.states`), and keep the records of all
nodes.

Left out: nodes that hang (a message may wait as long as one likes, but no timer runs out meanwhile,
unless early), an orderly shutdown, and nodes with different feature sets.
-/

namespace PcmkVerif.Model.Controld

open Election (NodeId Reading)
open Cib (Version sortNodes insertNode normParts splits)

deriving instance ReflBEq, LawfulBEq for Timer

/-- How many events of each kind may still happen.

* `partition`, `crashReboot`, `daemonCrash`: the faults;
* `earlyTimers`: timers that run out while something is left to do in the part;
* `cibFailures`: synchronizations and updates of records that fail for no reason in the model;
* `transitions`: how often the scheduler of a DC is to run again;
* `cpuTicks`: how often a controller uses more processor time;
* `changes`: how often a client changes the CIB of a part;
* `moves`: how often a client has the resource moved to another node;
* `schedulerRestarts`: how often the scheduler of a node that is not the DC is started again;
* `erases`: how often a client has the history of the resource on a node erased;
* `standbys`: how often a client puts a node in standby, or takes it out;
* `removals`: how often a client removes the node that is out of Corosync's configuration (`Bounds.removed`);
* `fenceRequests`: how often a client asks for the fencing of a node;
* `fenceFailures`: fencings that fail, or whose success comes too late for the DC that asked;
* `lateNews`: nodes turned off of which the controllers hear only some time later, each at its own.

upstream: none (the bounds of coverage/README.md) -/
structure Budget where
  partition : Nat := 0
  crashReboot : Nat := 0
  daemonCrash : Nat := 0
  earlyTimers : Nat := 0
  cibFailures : Nat := 0
  transitions : Nat := 0
  cpuTicks : Nat := 0
  changes : Nat := 0
  moves : Nat := 0
  schedulerRestarts : Nat := 0
  erases : Nat := 0
  standbys : Nat := 0
  removals : Nat := 0
  fenceRequests : Nat := 0
  fenceFailures : Nat := 0
  lateNews : Nat := 0
  deriving BEq, Hashable, Repr, DecidableEq

/-- The bounds of an exploration: the number of nodes, whether it begins before any controller was
started (`cold`) or in a cluster that has settled, whether a change of the membership comes to a
controller right after that of the process group (`jointViews`) or on its own, whether there is a
resource, whether the last node was stopped and taken out of Corosync's configuration before (`removed`, only
in a cluster that has settled, without a resource), whether nodes are fenced (`fencing`, only with a resource)
and `stonith-max-attempts` (`fenceAttempts`), whether a node that was fenced stays off (`staysOff`, as with the
`stonith-action` `off`), whether Corosync has `two_node` set (`twoNode`, only with two nodes:
each then has quorum alone, once it has seen the other since it booted, as `wait_for_all` goes with it), and the
budgets.

upstream: none (the bounds of coverage/README.md) -/
structure Bounds where
  nodes : Nat := 2
  cold : Bool := false
  jointViews : Bool := false
  resource : Bool := false
  removed : Bool := false
  fencing : Bool := false
  fenceAttempts : Nat := 10
  staysOff : Bool := false
  twoNode : Bool := false
  budget : Budget := {}
  deriving BEq, Repr, DecidableEq

/-- A membership of corosync: its number, its nodes, and whether it has quorum.

upstream: none (corosync's membership, assumed correct) -/
structure View where
  seq : Nat
  members : List NodeId
  quorum : Bool
  deriving BEq, Hashable, Repr, DecidableEq

/-- What the process group delivers: a message, to all or to this node only (`direct`), or a change:
these nodes left, and these are its members now. Where the bounds have the changes of the membership
come in one order with these (`Bounds.jointViews`), also such a change.

upstream: none (corosync's delivery, assumed correct) -/
inductive Delivery where
  | msg (src : NodeId) (m : Msg) (direct : Bool)
  | group (left members : List NodeId)
  | view (v : View)
  deriving BEq, Hashable, Repr, DecidableEq

/-- What there is of the resource on a node, whatever its controller knows.

* `queue`: the operations that the executor has yet to end, in the order in which it carries them out;
* `loose`: those that are still to end though the resource was dropped since, also in that order; they come
  before those of `queue`, and the first of all is the one that is carried out;
* `dropped`: the resource was dropped, and has not been registered since;
* `active`: the resource is active: from when a start begins until a stop has ended;
* `last`: the operation that ended last since the node booted.

The rest is for the properties only:

* `apart`: the nodes on which the resource was active too, as this node met them again after they had been
  parted, while it has not stopped here since. Two nodes have been able to communicate since the resource
  was last inactive on one of them if they are in one part, and not each in the other's list;
* `unchanged`: nothing began or ended here since the node reported what it knows as it joined;
* `probed`: a check has ended here since the node booted;
* `stopFailed`: a DC gave up waiting for a stop here while the resource was active, and it has been since
  (once it stops, or the node crashes, this is false at once, though the DC learns of it later);
* `joined`: the term of the DC that took the node into the cluster last, since the node booted;
* `cleared`: the history was erased, and no operation has ended here since;
* `unchecked`: a client was told that the history was erased, and no operation that began after that has
  ended: the nodes whose CIBs had the erasure; empty if there is nothing of the kind;
* `able`: a client was told so, and since the last time the node has not been parted from another, nor its
  controller died;
* `forgiven`: the failure that the record had as it was erased, as a client was told, the last one if it was
  erased more than once;
* `calm`: a client asked for the erasure while the resource ran well and nothing was to stop it, and no
  other request and no fault came since (`Cluster.runsWell`).

upstream: daemons/execd/pacemaker-execd.h:lrmd_rsc_t @ Pacemaker-2.1.11 (`queue`) -/
structure Exec where
  queue : List Order := []
  loose : List Order := []
  dropped : Bool := false
  active : Bool := false
  last : Option Done := none
  apart : List NodeId := []
  unchanged : Bool := false
  probed : Bool := false
  stopFailed : Bool := false
  joined : Option Term := none
  cleared : Bool := false
  unchecked : List NodeId := []
  able : Bool := false
  forgiven : Option Order := none
  calm : Bool := false
  deriving BEq, Hashable, Repr, DecidableEq

/-- What the properties of fencing need to know of a node and of what its part knows; empty unless nodes are fenced.

* `lost`: the nodes that left the part of this node after they had joined, or were parted from it, without having been
  turned off by a fencing, or that its part never saw; until they join again, or somebody in its part is told that
  they were fenced;
* `strange`: those of `lost` that had not been let in since they booted, as they were parted from it. One
  that the part had never seen before, as a node booted alone, is not among them, though it was seen then;
* `alive`: those that gave a reason to fence them while they were up, as they were parted from this node, their
  controller died or the resource could not be stopped there, and that were not off since, nor joined again;
* `told`: those of whose last fencing somebody in the part of this node was told;
* `off`: this node was fenced, and has not booted since; `rested`: it has booted since it was fenced, and nobody has
  asked for its fencing and nothing has given a reason for it since. A partition counts as a reason for every node, also
  for those that stay together.

upstream: none (what the expected properties are about) -/
structure Watch where
  lost : List NodeId := []
  strange : List NodeId := []
  alive : List NodeId := []
  told : List NodeId := []
  off : Bool := false
  rested : Bool := false
  deriving BEq, Hashable, Repr, DecidableEq

/-- A node with its controller.

* `ctl`: the controller; `ctl.exited` also before it is started first;
* `joined`: it is in the process group, which a controller that is gone leaves a moment later;
* `inbox`, `views`, `outbox`: what it has yet to process, and to send;
* `version`, `dcUuid`: the version of the node's CIB, and the DC that this names. With `Bounds.fencing`, its
  `num_updates` is 1, and 0 after the node went down: it starts then from its copy on the disk, which is written only as
  the configuration changes and read without the status section (the writes to that section are not counted here, so it
  stays 0 until the node gets the CIB of another, or a change; upstream the CIB of a node that booted alone may win over
  that of the others all the same, if it wrote to that section often enough);
* `rank`: its place in the order in which the running controllers were started, from 1; 0 if it is
  gone;
* `cpu`: the processor time that it used;
* `exec`: the resource on the node; `records`: the record of it, by node, in the node's CIB;
* `graphs`: how many transitions the scheduler of the node has made since it was started;
* `standby`: the nodes that are in standby by the node's CIB;
* `nodes`: the nodes that the node's CIB has, among the nodes or with a state, kept only if a node was taken out
  of Corosync's configuration (`Cluster.removal`); `purged`, for the properties only: a client has deleted that
  node from this CIB, or from the one that it is a copy of;
* `states`: what the node's CIB has of the state of each node, by index; empty unless nodes are fenced;
* `alone`: with `Bounds.twoNode`, the node has not seen the other since it booted;
* `off`: the node was fenced and does not come back (`Bounds.staysOff`);
* `watch`: for the properties only, of fencing.

upstream: none (one node of the transition system) -/
structure Member where
  ctl : Node
  joined : Bool := true
  inbox : List Delivery := []
  views : List View := []
  outbox : List (Option NodeId × Msg) := []
  version : Version := ⟨0, 1, 0⟩
  dcUuid : Option NodeId := none
  rank : Nat := 0
  cpu : Nat := 0
  exec : Exec := {}
  records : List Record := []
  graphs : Nat := 0
  standby : List NodeId := []
  nodes : List NodeId := []
  purged : Bool := false
  states : List (Option NodeState) := []
  alone : Bool := false
  off : Bool := false
  watch : Watch := {}
  deriving BEq, Hashable, Repr, DecidableEq

/-- A request for the fencing of a node, as the fencers have it. Their own working is left out, but for that a
request is merged with one of another client for the same node that is under way, and ends with it. The fencer of
the node that asked carries it out, or that of another node of its part if it is that node which is to be fenced. The
device is honest: a fencing succeeds only once the node was off.

* `target`: the node; `asker`: the node on which it was asked for; `executor`: the node whose fencer carries it out,
  or that with which it is merged; `order`: the action of a DC's transition that asked for it, or none for a client's
  request;
* `merged`: it ends with another; `off`: the device has turned the node off;
* `waits`: the DC waits for the answer; `answer`: the answer that is on the way to it;
* `ended`: whether it succeeded, once it has ended; `untold`: the nodes whose controllers are still to get the news;
* `late`: other things may happen between that the node goes off and that the last controller hears of it;
* `knew`, for the properties only: as it was asked for, somebody in the part had been told of the last fencing of the
  node.

upstream: daemons/fenced/pacemaker-fenced.h:remote_fencing_op_t @ Pacemaker-2.1.11 -/
structure Fencing where
  target : NodeId
  asker : NodeId
  executor : NodeId
  order : Option Order := none
  merged : Bool := false
  off : Bool := false
  waits : Bool := false
  answer : Option Bool := none
  ended : Option Bool := none
  untold : List NodeId := []
  late : Bool := false
  knew : Bool := false
  deriving BEq, Hashable, Repr, DecidableEq

/-- A node that is down, and was taken out of Corosync's configuration on all nodes. It does not come back. A
client removes it with `crm_node --remove`: it has the controllers forget the node, and then, without
waiting for them, deletes it from the CIB.

* `node`: the node; `asker`: where the client runs, or ran last;
* `pending`: the client has yet to delete it from the CIB.

The rest is for the properties only:

* `told`: the client was told that the removal succeeded, and no copy of the CIB from which the node had been
  deleted, and to which no DC had added it again, has been replaced since by one in which it was not deleted;
* `reach`: the nodes to which the request went, but for those that have been parted from the client or have gone
  down since.

upstream: none (the global state of the transition system; tools/crm_node.c, `remove_node`) -/
structure Removal where
  node : NodeId
  asker : NodeId := 0
  pending : Bool := false
  told : Bool := false
  reach : List NodeId := []
  deriving BEq, Hashable, Repr, DecidableEq

/-- The global state: the nodes by index, the parts of the membership (each sorted, and sorted by
their least node; a node that is down is in none), the membership that each part has (`rings`, by
node), the number of the latest one, `Bounds.jointViews`, whether the runs are loose (see above),
`Bounds.resource`, and the budgets left. `asked` is for the properties only: the nodes that a client had put in
standby, by the last request for each. A request counts only if all nodes were up and in one part as it was
made, so that it reached every CIB. One that did not takes its node off the list: it may be lost as parts meet,
and is left out also where a node was only down, which the expected properties would count.
`removal` is the node that was taken out of Corosync's configuration, if one was. `fences` is
`Bounds.fenceAttempts` if nodes are fenced, `fencings` are the requests for that under way, and `staysOff` and
`twoNode` are those of `Bounds`.

upstream: none (the global state of the transition system) -/
structure Cluster where
  members : List Member
  parts : List (List NodeId)
  rings : List Nat
  ring : Nat := 1
  jointViews : Bool := false
  loose : Bool := false
  resource : Bool := false
  asked : List NodeId := []
  removal : Option Removal := none
  fences : Option Nat := none
  fencings : List Fencing := []
  staysOff : Bool := false
  twoNode : Bool := false
  budget : Budget
  deriving BEq, Hashable, Repr, DecidableEq

/-- What the environment gives a node in a loose run, as a trace shows it: the processor time that the
controller used, in microseconds, as it reads it; the version of the node's CIB; and the order in
which the controller goes through the nodes (`Node.table`); the nodes that its transition is having
fenced (`Node.expectedDown`); and that a node was fenced, whose join is forgotten then
(controld_utils.c:crmd_peer_down).

upstream: none (the environment of the transition system) -/
inductive Given where
  | cpu (us : Nat) | version (v : Version) | table (l : List NodeId)
  | downs (l : List NodeId) | fenced (p : NodeId)
  deriving BEq, Hashable, Repr, DecidableEq

/-- An event.

upstream: none (the events of the transition system) -/
inductive Move where
  | deliver (node : NodeId) (d : Delivery)
  | view (node : NodeId) (v : View)
  | order (node : NodeId)
  | timer (node : NodeId) (t : Timer) (early : Bool)
  | query (node : NodeId)
  | sync (node : NodeId) (index : Nat) (result : SyncEnd)
  | record (node : NodeId) (ok : Bool)
  | start (node : NodeId)
  | graphStarts (node : NodeId)
  | graphEnds (node : NodeId) (again : Bool)
  | recalculate (node : NodeId)
  | tick (node : NodeId)
  | change (part : List NodeId)
  | leave (node : NodeId)
  | spawn (node : NodeId)
  | kill (node : NodeId)
  | crash (node : NodeId)
  | boot (node : NodeId) (part : List NodeId)
  | partition (part group : List NodeId)
  | merge (a b : List NodeId)
  | join (node : NodeId)
  | resume (node : NodeId)
  | wake (node : NodeId)
  | edited (node : NodeId)
  | given (node : NodeId) (g : Given)
  | reform (part : List NodeId)
  | skipView (node : NodeId)
  | operationEnds (node : NodeId) (d : Done)
  | looseEnds (node : NodeId) (d : Done) (early : Bool)
  | erase (node : NodeId) (early : Bool)
  | standby (part : List NodeId) (node : NodeId) (on : Bool)
  | remove (node : NodeId)
  | purge (node : NodeId) (ok : Bool)
  | metadata (node : NodeId) (index : Nat)
  | restartScheduler (node : NodeId)
  | plan (node : NodeId) (actions : List Planned) (moved : Bool)
  | fenceAsk (node target : NodeId)
  | fenceOff (index : Nat) (target : NodeId) (late : Bool)
  | fenceReport (index : Nat) (target : NodeId) (ok : Bool)
  | fenceLate (index : Nat) (target : NodeId)
  | fenceAnswer (node target : NodeId) (ok : Bool)
  | fenceTell (node target : NodeId) (ok : Bool)
  deriving BEq, Hashable, Repr, DecidableEq

/-- An event with what the exploration is to see of its step: whether the last loss of the node was
recent, where that made a difference; the nodes that missed the latest messages of those they parted
from, and how many; and whether the controller read a graph that is not there, or did not finish. In a
loose run, also the lines that the node logs (`notes`).

Of the resource: the operations that nodes began, those that the DC ordered, and the results that it
took, each with the operation that it took it for.

upstream: none (the events of the transition system) -/
structure Event where
  action : Move
  lossRecent : Bool := false
  dropped : List (NodeId × Nat) := []
  undefined : Bool := false
  outOfFuel : Bool := false
  notes : List Note := []
  began : List Order := []
  ordered : List Order := []
  counted : List (Done × Order) := []
  fenced : List (NodeId × NodeId) := []
  deriving BEq, Repr, DecidableEq

/-! ## Access to the state -/

/-- A node whose controller does not run.

upstream: none (the model's initial state of a node) -/
def Member.idle (n : NodeId) (nodes : Nat) : Member :=
  { ctl := { self := n, exited := true, peers := List.replicate nodes {} }, joined := false }

/-- The node with index `n`.

upstream: none (access to the global state) -/
def Cluster.member (s : Cluster) (n : NodeId) : Member := s.members.getD n (.idle n 0)

/-- Change the node with index `n`.

upstream: none (access to the global state) -/
def Cluster.modify (s : Cluster) (n : NodeId) (f : Member → Member) : Cluster :=
  { s with members := s.members.modify n f }

/-- Change the nodes `ns`.

upstream: none (access to the global state) -/
def Cluster.modifyAll (s : Cluster) (ns : List NodeId) (f : Member → Member) : Cluster :=
  ns.foldl (·.modify · f) s

/-- The part that `n` belongs to, if any.

upstream: none (access to the global state) -/
def Cluster.partOf (s : Cluster) (n : NodeId) : List NodeId :=
  (s.parts.find? (·.contains n)).getD []

/-- Whether the controller of `n` runs.

upstream: none (access to the global state) -/
def Cluster.running (s : Cluster) (n : NodeId) : Bool := !(s.member n).ctl.exited

/-- The nodes of a part whose controllers are in the process group.

upstream: none (corosync's process group, assumed correct) -/
def Cluster.group (s : Cluster) (part : List NodeId) : List NodeId :=
  part.filter fun n => (s.member n).joined

/-- Append a delivery to the inbox of each of `ns` whose controller runs and is in the group.

upstream: none (corosync's delivery, assumed correct) -/
def Cluster.enqueue (s : Cluster) (ns : List NodeId) (d : Delivery) : Cluster :=
  s.modifyAll (ns.filter fun n => s.running n && (s.member n).joined)
    fun m => { m with inbox := m.inbox ++ [d] }

/-- The nodes that Corosync's configuration has.

upstream: lib/cluster/corosync.c:pcmk__corosync_add_nodes @ Pacemaker-2.1.11 (what it reads) -/
def Cluster.configured (s : Cluster) : List NodeId :=
  (List.range s.members.length).filter fun p => !s.removal.any (·.node = p)

/-- Whether a part has quorum: more than half of the nodes that Corosync's configuration has; or with `two_node`,
any node that is not alone since it booted.

upstream: none (corosync's quorum, assumed correct) -/
def Cluster.quorate (s : Cluster) (part : List NodeId) : Bool :=
  s.members.length - s.removal.toList.length < 2 * part.length ||
    (s.twoNode && part.any fun n => !(s.member n).alone)

/-- The version of a CIB that is newer than every other.

upstream: none (the versions as the model keeps them: `Member.version`) -/
def Cluster.newVersion (s : Cluster) : Version :=
  ⟨0, 1 + (s.members.map (·.version.epoch)).foldl max 0, if s.fences.isSome then 1 else 0⟩

/-- The nodes `ps` are written into the CIBs of the part of `n`, if they are to be kept there. An entry that is
new makes the CIB a newer one.

upstream: daemons/controld/controld_membership.c:populate_cib_nodes @ Pacemaker-2.1.11 -/
def Cluster.addNodes (s : Cluster) (n : NodeId) (ps : List NodeId) : Cluster :=
  if s.removal.isNone then s else
    let part := s.partOf n
    if part.all fun q => ps.all (s.member q).nodes.contains then s else
      let version := s.newVersion
      s.modifyAll part fun m => { m with version, nodes := ps.foldl (fun l p => insertNode p l) m.nodes }

/-- The nodes of `part` get a new membership, numbered anew.

upstream: none (corosync's membership, assumed correct) -/
def Cluster.newRing (s : Cluster) (part : List NodeId) : Cluster :=
  let seq := s.ring + 1
  let v : View := { seq, members := part, quorum := s.quorate part }
  let s := { s with ring := seq, rings := part.foldl (fun r n => r.set n seq) s.rings }
  let s := if s.twoNode && part.length = s.members.length then
    s.modifyAll part ({ · with alone := false }) else s
  if s.jointViews then s.enqueue part (.view v) else
  s.modifyAll (part.filter s.running) fun m => { m with views := m.views ++ [v] }

/-- Number the running controllers in the order in which they were started, without gaps, so that
the states are finitely many.

upstream: none (canonical form of the model's order) -/
def Cluster.normRanks (s : Cluster) : Cluster :=
  let ranks := (s.members.map (·.rank)).filter (· ≠ 0)
  { s with members := s.members.map fun m =>
      if m.rank = 0 then m else { m with rank := 1 + (ranks.filter (· < m.rank)).length } }

/-! ## Steps -/

/-- corosync puts the first message of `n`'s outbox in its total order: it reaches the members of
the process group in `n`'s part.

upstream: none (corosync's delivery, assumed correct) -/
def Cluster.order (s : Cluster) (n : NodeId) : Cluster :=
  match (s.member n).outbox with
  | [] => s
  | (dest, m) :: rest =>
    let part := s.partOf n
    let s := s.modify n ({ · with outbox := rest })
    match dest with
    | none => s.enqueue part (.msg n m false)
    | some p => if part.contains p then s.enqueue [p] (.msg n m true) else s

/-- The lines that a step logs, in order: its notes, and one for each message that it sends.

upstream: lib/cluster/cpg.c:send_cpg_text @ Pacemaker-2.1.11 (its log message) -/
def Step.lines (st : Step) : List Note :=
  let sends := (st.out.zip st.marks).filterMap fun
    | (.send to m, k) =>
      some (k, { kind := "sent", args := [match to with
        | some p => .num p
        | none => .word "all", .word m.op] : Note })
    | _ => none
  let (out, rest, _) := sends.foldl (fun (out, rest, at_) (k, note) =>
    (out ++ rest.take (k - at_) ++ [note], rest.drop (k - at_), k)) ([], st.n.notes, 0)
  out ++ rest

/-- What a node logs as it takes what the process group delivers, before it acts on that.

upstream: lib/cluster/cpg.c:check_message_sanity @ Pacemaker-2.1.11 (and `pcmk__cpg_confchg_cb`;
their log messages) -/
def Move.taken : Move → List Note
  | .deliver _ (.msg src m _) => [{ kind := "got", args := [.num src, .word m.op] }]
  | .deliver _ (.group left members) => [{ kind := "group", args := [.nodes left, .nodes members] }]
  | _ => []

/-- Carry out what the controller of `n` did in a step.

upstream: none (the effects of a step on the others) -/
def Cluster.apply (s : Cluster) (n : NodeId) (st : Step) : Cluster :=
  let sends := st.out.filterMap fun | .send to m => some (to, m) | _ => none
  let s := s.modify n fun m =>
    { m with ctl := { st.n with notes := [], writes := none }.onFencing ({ · with writes := [] }),
             outbox := m.outbox ++ sends }
  let states := ((st.n.te.bind (·.fencing)).map (·.writes)).getD []
  let s := if states.isEmpty then s else s.modifyAll (s.partOf n) fun m =>
    { m with states := states.foldl (fun l w => w.apply l) m.states }
  let s := match st.n.writes with
    | some ps => s.addNodes n ps
    | none => s
  let s := if st.out.contains .writeDc then
    s.modifyAll (s.partOf n) ({ · with dcUuid := some n }) else s
  if s.loose then s else s.order n

/-! ## The resource -/

/-- The number that the scheduler of a node gives its next transition: it counts from 1.

upstream: lib/pacemaker/pcmk_graph_producer.c:pcmk__create_graph @ Pacemaker-2.1.11 (`transition_id`) -/
def Member.nextGraph (m : Member) : Nat := m.graphs + 1

/-- A name for a controller that is started, which nothing in the cluster has.

upstream: daemons/controld/controld_transition.c:do_te_control @ Pacemaker-2.1.11 (`te_uuid`) -/
def freshName (names : List Nat) : Nat := 1 + names.foldl max 0

/-- The operations on the resource that are still to end, in the order in which they are carried out: also those
that were given before the resource was dropped.

upstream: lib/services/services.c:is_op_blocked @ Pacemaker-2.1.11 (`inflight_ops`, `blocked_ops`) -/
def Exec.held (e : Exec) : List Order := e.loose ++ e.queue

/-- The executor of a node begins with the first of the operations that are still to end: a start makes the
resource active, whatever comes of it.

upstream: daemons/execd/execd_commands.c:execute_resource_action @ Pacemaker-2.1.11 (and
lib/services/services.c:handle_blocked_ops) -/
def Exec.beginNext (e : Exec) : Exec × List Order :=
  match e.held with
  | [] => (e, [])
  | o :: _ => ({ e with active := e.active || o.task = .start, unchanged := false }, [o])

/-- The executor gets an operation, and begins it if no other is to end first.

upstream: daemons/execd/execd_commands.c:schedule_lrmd_cmd @ Pacemaker-2.1.11 (and
lib/services/services.c:services_action_async_fork_notify) -/
def Exec.push (e : Exec) (o : Order) : Exec × List Order :=
  let e' := { e with queue := e.queue ++ [o] }
  if e.held.isEmpty then e'.beginNext else (e', [])

/-- The operation `o` ends. Returns also how: a start and a stop do what they are for, and a check finds the
state as it is.

upstream: daemons/execd/execd_commands.c:action_complete @ Pacemaker-2.1.11 -/
def Exec.finish (e : Exec) (o : Order) : Exec × Done :=
  let active := match o.task with
    | .start => true
    | .stop => false
    | .other => e.active
  let d : Done := ⟨o, if active then .running else .stopped⟩
  ({ e with
      active, last := some d, unchanged := false,
      apart := if active then e.apart else [], probed := e.probed || o.task == Design.Task.other,
      stopFailed := e.stopFailed && active, cleared := false }, d)

/-- The operation that the executor carries out ends, and the next begins. Returns also how it ended. Nothing
ends so while one is under way whose resource was dropped (`Exec.popLoose`).

upstream: daemons/execd/execd_commands.c:action_complete @ Pacemaker-2.1.11 -/
def Exec.pop (e : Exec) : Exec × Option Done × List Order :=
  match e.loose, e.queue with
  | _ :: _, _ | [], [] => (e, none, [])
  | [], o :: queue =>
    let (e, d) := { e with queue }.finish o
    -- The resource was registered, so the operation was given after the history was erased last.
    let (e, began) := { e with unchecked := [] }.beginNext
    (e, some d, began)

/-- The operation that is carried out ends, whose resource was dropped, and the next begins, which may have been
given since. Returns also how it ended.

upstream: daemons/execd/execd_commands.c:action_complete @ Pacemaker-2.1.11 (and `cmd_finalize`;
lib/services/services.c:handle_blocked_ops) -/
def Exec.popLoose (e : Exec) : Exec × Option Done × List Order :=
  match e.loose with
  | [] => (e, none, [])
  | o :: loose =>
    let (e, d) := { e with loose }.finish o
    let (e, began) := e.beginNext
    (e, some d, began)

/-- The executor drops the resource: it goes on with the operation that it carries out, or that waits only for
one from before an earlier erasure, and not with those behind it.

upstream: daemons/execd/execd_commands.c:process_lrmd_rsc_unregister @ Pacemaker-2.1.11 (and `free_rsc`) -/
def Exec.unregister (e : Exec) : Exec :=
  { e with loose := e.loose ++ e.queue.take 1, queue := [], dropped := true }

/-- Whether a controller of node `n` learns of an operation that ends there: if one runs, also if another one
began the operation. That it is connected to the executor as soon as it was started is an approximation:
upstream it joins the process group first.

upstream: daemons/execd/execd_commands.c:send_cmd_complete_notify @ Pacemaker-2.1.11 -/
def Cluster.hearsEnd (s : Cluster) (n : NodeId) : Bool := s.running n

/-- Change the record of node `p` in the CIBs of the nodes `ns`.

upstream: none (access to the record) -/
def Cluster.setRecord (s : Cluster) (ns : List NodeId) (p : NodeId) (f : Record → Record) : Cluster :=
  s.modifyAll ns fun m =>
    let records := (List.range s.members.length).map fun q =>
      let r := recordOf m.records q
      if q = p then f r else r
    { m with records }

/-- What the controllers of a part see of what another does, besides its messages: in the CIB, that an operation
ended, or that a record was deleted, or the operations on a node that was fenced; and a result that is taken
before that.

upstream: daemons/controld/controld_te_callbacks.c:te_update_diff @ Pacemaker-2.1.11 (and
`process_te_message`) -/
inductive Seen where
  | ended (d : Done)
  | erased
  | direct (d : Done)
  | fenced (p : NodeId)
  deriving BEq, Repr, DecidableEq

/-- What a DC does as it sees something.

upstream: daemons/controld/controld_te_callbacks.c:te_update_diff @ Pacemaker-2.1.11 (and
`process_te_message`) -/
def Seen.step (r : Reading) : Seen → Node → Step
  | .ended d => sees r d
  | .erased => seesErased r
  | .direct d => takes r d
  | .fenced p => seesFenced r p

/-- Change what the properties of fencing need of the nodes `ns`, where nodes are fenced.

upstream: none (what the expected properties are about) -/
def Cluster.watched (s : Cluster) (ns : List NodeId) (f : Watch → Watch) : Cluster :=
  if s.fences.isNone then s else s.modifyAll ns fun m => { m with watch := f m.watch }

/-- The node `p`, which is up, has given the nodes `ns` a reason to fence it.

upstream: none (what the expected properties are about) -/
def Cluster.needsFencing (s : Cluster) (ns : List NodeId) (p : NodeId) : Cluster :=
  (s.watched ns fun w => { w with alive := insertNode p w.alive }).watched [p] ({ · with rested := false })

/-- The nodes `gone`, which are up, leave those of `rest`.

upstream: none (what the expected properties are about) -/
def Cluster.departs (s : Cluster) (rest gone : List NodeId) : Cluster :=
  gone.foldl (init := s) fun s p =>
    let known := (s.member p).exec.joined.isSome
    (s.needsFencing rest p).watched rest fun w =>
      { w with lost := insertNode p w.lost, strange :=
          if known then w.strange.erase p else if w.lost.contains p then w.strange else insertNode p w.strange }

/-- The node `n`, if it was let in since it booted, by whatever DC. One that was not runs nothing, and that its
controller ends or it goes down is no reason to fence it; if it is parted from others, it may yet start something.

upstream: none (what the expected properties are about) -/
def Cluster.letIn (s : Cluster) (n : NodeId) : List NodeId :=
  if (s.member n).exec.joined.isSome then [n] else []

/-- The node `p` is off; `fenced`: by a fencing, which is told to nobody yet.

upstream: none (what the expected properties are about) -/
def Cluster.turnsOff (s : Cluster) (p : NodeId) (fenced : Bool) : Cluster :=
  (s.watched (List.range s.members.length) fun w =>
    { w with alive := w.alive.erase p, told := if fenced then w.told.erase p else w.told }).watched [p]
      fun _ => { off := fenced }

/-- What a node that boots and joins the nodes of `part` knows with them; alone, it has seen nobody.

upstream: none (what the expected properties are about) -/
def Cluster.wakes (s : Cluster) (n : NodeId) (part : List NodeId) : Cluster :=
  s.watched [n] fun w =>
    let others := (List.range s.members.length).erase n
    let known : Watch := match part.head? with
      | some q => (s.member q).watch
      | none => { lost := others }
    { lost := known.lost.erase n, strange := known.strange.erase n, alive := known.alive.erase n,
      told := known.told.erase n, rested := w.off }

/-- Whether the controller of `d` has yet to hear of a change of the membership or of the process group.

upstream: none (access to the messages) -/
def Cluster.hears (s : Cluster) (d : NodeId) : Bool :=
  !(s.member d).views.isEmpty || (s.member d).inbox.any fun | .msg .. => false | _ => true

/-- Whether the DC `d` has lost the node `p` and has seen that: it does not count it as joined, and has no change of the
membership or of the process group left to hear of.

upstream: none (what the properties are about) -/
def Cluster.hasLost (s : Cluster) (d p : NodeId) : Bool :=
  (s.member d).watch.lost.contains p && (s.member d).ctl.phase p ≠ .confirmed && !s.hears d

/-- The nodes that the DC `d` has to have fenced before it starts a resource, as far as it knows: those that were
lost, unless they had never been let in since they booted, and those on which a stop failed by its record.

upstream: none (what the properties are about) -/
def Cluster.toFence (s : Cluster) (d : NodeId) : List NodeId :=
  if s.fences.isNone then [] else
  (List.range s.members.length).filter fun p =>
    (s.hasLost d p && !(s.member d).watch.strange.contains p) || (recordOf (s.member d).records p).status = .stuck

/-- A request for a fencing comes to the fencer of node `n`, which carries it out, unless it is to be fenced itself
and another is there. It is merged with one of another client for the same node that is under way in the part, unless
the target itself asked for that one. All clients but the controllers count as one here, so their requests are not
merged with each other.

upstream: daemons/fenced/fenced_remote.c:initiate_remote_stonith_op @ Pacemaker-2.1.11 (and
`merge_duplicates`) -/
def Cluster.askFencing (s : Cluster) (n target : NodeId) (order : Option Order) : Cluster :=
  let other := s.fencings.find? fun f => f.target = target && f.asker ≠ target && f.ended.isNone && !f.merged &&
    (s.partOf n).contains f.executor && f.order.map (·.name.controller) ≠ order.map (·.name.controller)
  let executor := match other with
    | some f => f.executor
    | none => if target ≠ n then n else (((s.partOf n).filter (· ≠ n)).head?).getD n
  let merged := other.isSome
  let knew := (s.member n).watch.told.contains target
  let s := if order.isNone then s.watched [target] ({ · with rested := false }) else s
  { s with fencings := s.fencings ++ [{
      target, asker := n, executor, order, merged, waits := order.isSome, knew }] }

/-- Whether the DC sees an erasure in the CIB: for the entry, if there was one, or for the mark that the node's
controller sets in the configuration as it tells a client.

upstream: daemons/controld/controld_te_callbacks.c:process_delete_diff @ Pacemaker-2.1.11 (and
daemons/controld/controld_execd.c:controld_trigger_delete_refresh) -/
def erasureShows (told entry : Bool) : Bool := told || entry

/-- What a step of the controller of `n` does to the resource and its record. What it writes reaches the CIBs
of all nodes of its part, also where it asks for `cib_scope_local`, which is looked at only in legacy mode.
Returns also the operations that began, and what the DC is to see.

upstream: none (the effects of a step on the others) -/
def Cluster.perform (s : Cluster) (n : NodeId) (out : List Effect) :
    Cluster × List Order × List Seen :=
  let part := s.partOf n
  out.foldl (init := (s, [], [])) fun (s, began, ended) e => match e with
    | .begin o =>
      let (x, b) := (s.member n).exec.push o
      let s := s.modify n ({ · with exec := x })
      (s.setRecord part n ({ · with last := some (o, none) }), began ++ b, ended)
    | .wrote d =>
      (s.setRecord part n ({ · with last := some (d.order, some d.outcome) }), began, ended ++ [.ended d])
    | .gaveUp o =>
      let s := if o.task = .stop then
        (s.needsFencing part o.node).modify o.node fun m =>
          { m with exec := { m.exec with stopFailed := m.exec.active } } else s
      -- If the DC gives up on it once more, that is another failure.
      let s := s.modify o.node fun m =>
        { m with exec := { m.exec with forgiven := m.exec.forgiven.filter (· ≠ o) } }
      (s.setRecord part o.node fun _ => { last := some (o, some .lost), gaveUp := some o }, began, ended)
    | .replaced p held =>
      let term := (s.member n).ctl.te.map Engine.term
      let s := s.modify p fun m => { m with exec := { m.exec with
        joined := term, unchanged := m.exec.unchanged || p = n } }
      (s.setRecord part p fun _ => { last := held.map fun d => (d.order, some d.outcome) }, began, ended)
    | .send _ (.confirm ..) =>
      (s.modify n fun m => { m with exec := { m.exec with unchanged := true } }, began, ended)
    | .registers => (s.modify n fun m => { m with exec := { m.exec with dropped := false } }, began, ended)
    | .unregisters => (s.modify n fun m => { m with exec := m.exec.unregister }, began, ended)
    | .notBegun o => (s.setRecord part n ({ · with last := some (o, none) }), began, ended)
    | .erased told =>
      let had := part.map fun p => recordOf (s.member p).records n
      let s := s.modify n fun m => { m with exec := if !told then { m.exec with cleared := true } else
        { m.exec with cleared := true, unchecked := part, able := true,
                      forgiven := (had.filterMap (·.gaveUp)).head?.or m.exec.forgiven } }
      (s.setRecord part n fun _ => {}, began,
        if erasureShows told (had.any (· ≠ {})) then ended ++ [.erased] else ended)
    | .direct d => (s, began, ended ++ [.direct d])
    | .fences o => (s.askFencing n o.node (some o), began, ended)
    | .fenced p =>
      let had := part.any fun q => recordOf (s.member q).records p ≠ {}
      (s.setRecord part p fun _ => {}, began, if had then ended ++ [.fenced p] else ended)
    | _ => (s, began, ended)

/-- Carry out a step of the controller of `n` with the transition that follows it, what it does to the
resource, and, where the CIB of a DC tells that an operation ended or that a record was deleted, what that DC
makes of it. If there is
another DC in the part, as after two parts met, it does nothing on what this one writes of a node that joined
or of a result that did not come, where upstream that may abort its transition, or end an action of it.
Returns also the operations that began, and all effects.

upstream: none (the effects of a step on the others) -/
def Cluster.applyAll (s : Cluster) (n : NodeId) (st : Step) : Cluster × List Order × List Effect :=
  let one (s : Cluster) (n : NodeId) (st : Step) :=
    let st := drive {} driveFuel st
    let (s, began, ended) := (s.apply n st).perform n st.out
    (s, began, st.out, ended)
  let (s, began, out, ended) := one s n st
  ended.foldl (init := (s, began, out)) fun acc d =>
    ((s.partOf n).filter fun p => s.running p && (s.member p).ctl.dc).foldl (init := acc)
      fun (s, began, out) p =>
        let m := s.member p
        let (s, b, o, _) := one s p (d.step { cpu := m.cpu } m.ctl)
        (s, began ++ b, out ++ o)

/-- An event of the resource, from the operations that began and the effects of its steps.

upstream: none (the events of the transition system) -/
def Event.ofEffects (a : Move) (lossRecent : Bool) (began : List Order) (out : List Effect)
    (n : NodeId := 0) : Event :=
  { action := a, lossRecent, undefined := out.contains .undefined,
    outOfFuel := out.contains .outOfFuel, began,
    ordered := out.filterMap fun | .ordered o => some o | _ => none,
    counted := out.filterMap fun | .counted d o => some (d, o) | _ => none,
    fenced := out.filterMap fun | .fenced p => some (n, p) | _ => none }

/-- The transitions of a step `f` of the controller of `n` in `s`, after which the state is changed
by `g`: one for each answer to whether its last loss is recent, where that matters.

upstream: none (the transition relation of the model) -/
def Cluster.steps (s : Cluster) (n : NodeId) (a : Move) (f : Reading → Node → Step)
    (g : Cluster → Cluster := id) : List (Event × Cluster) :=
  let m := s.member n
  let one (recent : Bool) : Event × Cluster :=
    let st := f { cpu := m.cpu, lossRecent := recent } m.ctl
    if s.resource then
      let (t, began, out) := s.applyAll n st
      (Event.ofEffects a recent began out n, g t)
    else
    ({ action := a, lossRecent := recent, undefined := st.out.contains .undefined,
       outOfFuel := st.out.contains .outOfFuel,
       notes := if s.loose then a.taken ++ st.lines else [] }, g (s.apply n st))
  let first := one false
  if !m.ctl.election.lossSet then [first] else
    let second := one true
    if second.2 == first.2 then [first] else [first, second]

/-- Drop the last `j` deliveries of `inbox` that satisfy `p`.

upstream: none (corosync's delivery at a membership change) -/
def dropLast (p : Delivery → Bool) (j : Nat) (inbox : List Delivery) : List Delivery :=
  (inbox.reverse.foldl (fun (acc, j) d => if j > 0 && p d then (acc, j - 1) else (d :: acc, j))
    ([], j)).1

/-- The broadcasts from the nodes `src` that `inbox` may miss at a change of the membership: those
after the last change of the group and after the last message from `src` to this node only, which
would follow them in the total order and is kept. With `purged`, also only those after a message that has a node
forgotten: the change of the CIB that the client made after it has come, and would follow it. (This is so too
if that change failed or was never made, which leaves out a few losses.)

upstream: none (corosync's delivery at a membership change) -/
def droppable (src : List NodeId) (inbox : List Delivery) (purged : Bool := false) : Nat :=
  inbox.foldl (fun k d => if purged && d matches .msg _ (.forget _) _ then 0 else match d with
    | .msg p _ false => if src.contains p then k + 1 else k
    | .msg p _ true => if src.contains p then 0 else k
    | _ => 0) 0

/-- The ways in which the nodes of `group` may miss the latest broadcasts from the nodes `src` that
they part from: the same number at each controller that runs.

upstream: none (corosync's delivery at a membership change) -/
def Cluster.cuts (s : Cluster) (group src : List NodeId) : List (Cluster × List (NodeId × Nat)) :=
  let isFrom : Delivery → Bool := fun
    | .msg p _ false => src.contains p
    | _ => false
  let group := (s.group group).filter s.running
  let purged := s.removal.any (!·.pending)
  let k := (group.map fun n => droppable src (s.member n).inbox purged).min?.getD 0
  (List.range (k + 1)).map fun j =>
    (s.modifyAll group fun m => { m with inbox := dropLast isFrom j m.inbox },
     if j = 0 then [] else group.map (·, j))

/-- The nodes `gone` leave the process group, as the nodes of `rest` see it.

upstream: none (corosync's process group, assumed correct) -/
def Cluster.lose (s : Cluster) (rest gone : List NodeId) : Cluster :=
  let left := s.group gone
  if left.isEmpty then s else s.enqueue rest (.group left (s.group rest))

/-- The controller of `n` is no more: what it knew and had to do is gone.

upstream: none (the end of a process) -/
def Member.gone (m : Member) : Member :=
  { m with ctl := { (Member.idle m.ctl.self m.ctl.peers.length).ctl with
                      staysDown := m.ctl.staysDown, deferred := m.ctl.deferred },
           joined := false, inbox := [], views := [], outbox := [], rank := 0, cpu := 0,
           exec := { m.exec with able := false } }

/-- The nodes of the parts `a` and `b` meet: where the resource is active on both sides, it is so by no fault
of the cluster's, until it stops on one of the two nodes.

upstream: none (what the expected properties are about) -/
def Cluster.meet (s : Cluster) (a b : List NodeId) : Cluster :=
  let active (ns : List NodeId) := ns.filter fun n => (s.member n).exec.active
  let mark (s : Cluster) (ns others : List NodeId) := s.modifyAll ns fun m =>
    { m with exec := { m.exec with apart := sortNodes (m.exec.apart ++ others).eraseDups } }
  if (active a).isEmpty || (active b).isEmpty then s
  else mark (mark s (active a) (active b)) (active b) (active a)

/-! ## What is left to do -/

/-- Whether the controller of `n` has something to do that needs no timer, no fault and no client.

upstream: none (the model's notion of a node at rest) -/
def Member.busy (m : Member) : Bool :=
  !m.exec.queue.isEmpty || !m.exec.loose.isEmpty || if m.ctl.exited then m.joined || !m.ctl.staysDown
  else !m.inbox.isEmpty || !m.views.isEmpty || !m.outbox.isEmpty || m.ctl.state = .starting ||
    m.ctl.query.isSome || !m.ctl.syncs.isEmpty || m.ctl.records ≠ 0 ||
    -- With a resource, a transition that runs only waits for what others do, or a timer.
    (m.ctl.graph = .running && m.ctl.te.isNone) || (m.ctl.te.any fun e => !e.asking.isEmpty) ||
    (m.ctl.dc && m.ctl.state = .policyEngine && (m.ctl.te.isNone || m.ctl.graph ≠ .running)) ||
    -- In a loose run: it has not joined the process group yet, or the state machine is to run or stopped.
    (m.ctl.deferred && (!m.joined || m.ctl.woken || !m.ctl.queue.isEmpty || !m.ctl.acts.isEmpty))

/-- Whether nothing is left to do in a part but by a timer, a fault or a client. A fencing that has not ended, or
that was not told to all, is something left to do.

upstream: none (the model's notion of a part at rest) -/
def Cluster.quiet (s : Cluster) (part : List NodeId) : Bool :=
  (part.all fun n => !(s.member n).busy) &&
    s.fencings.all fun f => !part.contains f.executor && !f.untold.any part.contains

/-- The timers, the shortest first by their defaults: 20 seconds, 2, 3 and 30 minutes.

upstream: lib/common/options.c:cluster_options @ Pacemaker-2.1.11 -/
def timers : List Timer := [.dc, .election, .integration, .finalization]

/-- The timers of `n` that run.

upstream: none (access to the timers) -/
def Member.timers (m : Member) : List Timer :=
  if m.ctl.exited then [] else (Controld.timers ++ match m.ctl.te with
    | none => []
    | some e => (List.range e.actions.length).map .action).filter m.ctl.runs

/-! ## States that differ in nothing that matters -/

/-- The messages in the state of node `n`, each with its sender.

upstream: none (the names of the model's states) -/
def Member.messages (n : NodeId) (m : Member) : List (NodeId × Msg) :=
  m.outbox.map (fun (_, x) => (n, x)) ++
    (m.inbox.filterMap fun | .msg src x _ => some (src, x) | _ => none) ++
    m.ctl.queue.filterMap (·.data)

/-- The orders that the state of a node names.

upstream: none (the names of the model's states) -/
def Member.orders (m : Member) : List Order :=
  ((m.ctl.te.map (·.orders)).getD []) ++ m.exec.queue ++ m.exec.loose ++ m.exec.forgiven.toList ++
    (m.exec.last.map (·.order)).toList ++ m.records.flatMap (·.orders) ++
    (m.messages 0).flatMap (·.2.orders)

/-- The terms that the state of a node names.

upstream: none (the names of the model's states) -/
def Member.terms (m : Member) : List Term :=
  (m.ctl.te.map Engine.term).toList ++ m.exec.joined.toList ++ m.orders.map (·.term)

/-- The numbers of the controllers that a state names, first of those that are there.

upstream: none (the names of the model's states) -/
def Cluster.controllers (s : Cluster) : List Nat :=
  (s.members.filterMap (·.ctl.te.map (·.uuid)) ++ s.members.flatMap (fun m =>
    (m.exec.joined.map (·.controller)).toList ++
      m.orders.flatMap (fun o => [o.name.controller, o.term.controller])) ++
    (s.fencings.filterMap (·.order)).flatMap fun o => [o.name.controller, o.term.controller]).eraseDups

/-- Rename in the state of node `n`.

upstream: none (the names of the model's states) -/
def Member.rename (r : Renaming) (n : NodeId) (m : Member) : Member :=
  { m with
    ctl := { m.ctl with
      te := m.ctl.te.map (·.rename r),
      joinId := r.round m.ctl.joinId, query := m.ctl.query.map r.round,
      election := { m.ctl.election with count := r.vote n m.ctl.election.count },
      queue := m.ctl.queue.map fun e =>
        { e with data := e.data.map fun (p, x) => (p, x.rename r p) } },
    exec := { m.exec with
      queue := m.exec.queue.map (·.rename r), loose := m.exec.loose.map (·.rename r),
      forgiven := m.exec.forgiven.map (·.rename r),
      last := m.exec.last.map (·.rename r), joined := m.exec.joined.map (·.rename r) },
    records := m.records.map (·.rename r),
    graphs := (m.ctl.te.map fun e => r.graph e.uuid m.graphs).getD 0,
    inbox := m.inbox.map fun
      | .msg src x direct => .msg src (x.rename r src) direct
      | d => d,
    outbox := m.outbox.map fun (to, x) => (to, x.rename r n) }

/-- Leave out of the state of a node what nothing reads any more: what a controller had that is gone,
the actions of a transition that is over, and the record in the CIB of a node that is not the DC: when it
becomes the DC, every node joins, which replaces its record there. Where nodes are fenced, the records are kept: those
of nodes that do not join count then. That the resource was dropped matters only
to an operation that is still under way, or that waits for the metadata.

upstream: none (the states of the exploration) -/
def Member.tidy (m : Member) : Member :=
  let te := if m.ctl.exited then none else m.ctl.te.map fun e =>
    if m.ctl.graph = .running then e else e.blank
  let dropped := m.exec.dropped && (!m.exec.loose.isEmpty || te.any (!·.asking.isEmpty))
  { m with
    exec := { m.exec with dropped }, ctl := { m.ctl with te },
    records := if !m.states.isEmpty || (m.ctl.dc && !m.ctl.exited) then m.records else [] }

/-- A state in which the numbers are as low as they can be: those of the controllers, those of the
transitions of each, those of its terms, those of the rounds of the join, and those of the votes of each
node, all but the first in the same order as before. So there may have been more of each than the numbers
say, and one that starts from the beginning again, or falls behind another, may come to a number that
is still in use sooner than upstream. (Of the rounds and the votes, it is kept whether a number is the
next after another, so that it may also pass by it.)

upstream: none (the states of the exploration) -/
def Cluster.tidy (s : Cluster) : Cluster :=
  let ms := s.members.map (·.tidy)
  -- Of the nodes that a node met with the resource active on both, those on which it stopped since.
  let ms := ms.mapIdx fun n m => { m with exec := { m.exec with
    apart := m.exec.apart.filter fun p => (s.member p).exec.apart.contains n } }
  let controllers := ({ s with members := ms } : Cluster).controllers
  let asked := s.fencings.filterMap (·.order)
  let orders := ms.flatMap (·.orders) ++ asked
  let graphs := (orders.map fun o => (o.name.controller, o.name.graph)).eraseDups
  let takes := ((ms.flatMap (·.terms) ++ asked.map (·.term)).map fun t => (t.controller, t.takes)).eraseDups
  let msgs := (ms.mapIdx fun n m => m.messages n).flatten
  let rounds := (ms.flatMap fun m => m.ctl.joinId :: m.ctl.query.toList) ++
    msgs.flatMap (·.2.rounds)
  let votes := (ms.mapIdx fun n m => (n, m.ctl.election.count)) ++
    msgs.flatMap fun (src, x) => x.votes src
  let rank (l : List (Nat × Nat)) (c k : Nat) : Nat :=
    l.countP fun (d, j) => d == c && 0 < j && j ≤ k
  let r : Renaming :=
    { controller := fun c => controllers.idxOf c + 1, graph := rank graphs, takes := rank takes,
      round := squeeze rounds, vote := fun p => squeeze ((votes.filter (·.1 == p)).map (·.2)) }
  { s with members := ms.mapIdx fun n m => m.rename r n,
           fencings := s.fencings.map fun f => { f with order := f.order.map (·.rename r) } }

/-- The state as the exploration keeps it: tidy where there is a resource, as only then it has numbers.

upstream: none (the states of the exploration) -/
def Cluster.tidied (s : Cluster) : Cluster := if s.resource then s.tidy else s

/-! ## The transition system -/

/-- A kind of event, with the choices that `next` enumerates fixed, but for the messages missed at a
split and whether a loss is recent.

upstream: none (the events of the transition system) -/
inductive Kind where
  | deliver (node : NodeId)
  | view (node : NodeId)
  | order (node : NodeId)
  | timer (node : NodeId) (t : Timer) (early : Bool)
  | query (node : NodeId)
  | sync (node : NodeId) (index : Nat) (forced : Option SyncEnd)
  | record (node : NodeId) (ok : Bool)
  | start (node : NodeId)
  | graphStarts (node : NodeId)
  | graphEnds (node : NodeId) (again : Bool)
  | recalculate (node : NodeId)
  | tick (node : NodeId)
  | change (part : List NodeId)
  | leave (node : NodeId)
  | spawn (node : NodeId)
  | kill (node : NodeId)
  | crash (node : NodeId)
  | boot (node : NodeId) (part : List NodeId)
  | partition (part group : List NodeId)
  | merge (a b : List NodeId)
  | join (node : NodeId)
  | resume (node : NodeId)
  | wake (node : NodeId)
  | edited (node : NodeId)
  | given (node : NodeId) (g : Given)
  | reform (part : List NodeId)
  | skipView (node : NodeId)
  | operationEnds (node : NodeId)
  | metadata (node : NodeId) (index : Nat)
  | restartScheduler (node : NodeId)
  | looseEnds (node : NodeId)
  | erase (node : NodeId)
  | standby (part : List NodeId) (node : NodeId)
  | remove (node : NodeId)
  | purge (ok : Bool)
  | fenceAsk (node target : NodeId)
  | fenceOff (index : Nat) (late : Bool)
  | fenceReport (index : Nat) (ok : Bool)
  | fenceLate (index : Nat)
  | fenceAnswer (index : Nat)
  | fenceTell (index : Nat) (node : NodeId)
  deriving BEq, Hashable, Repr, DecidableEq

/-- How a synchronization that `n` asked `from_` for ends if nothing else goes wrong: it fails if
that node is not in the part, and the copy is refused if it is older than the CIB of the DC.

upstream: lib/cib/cib_ops.c:cib_process_replace @ Pacemaker-2.1.11 (`pcmk_err_old_data`) -/
def Cluster.syncEnd (s : Cluster) (n from_ : NodeId) : SyncEnd :=
  if !(s.partOf n).contains from_ then .failed
  else if Cib.compareVersions (s.member from_).version (s.member n).version == .lt then .old
  else .ok

/-- What a controller may do next that needs no timer, no fault and no client.

upstream: none (the transition relation of the model) -/
def Member.work (m : Member) (n : NodeId) : List Kind :=
  let when (b : Bool) (k : Kind) : List Kind := if b then [k] else []
  when (!m.exec.held.isEmpty) (if m.exec.loose.isEmpty then .operationEnds n else .looseEnds n) ++
  if m.joined && !m.outbox.isEmpty then [.order n]
  else if m.ctl.exited then when m.joined (.leave n) ++ when (!m.joined && !m.ctl.staysDown) (.spawn n)
  else
    when (!m.inbox.isEmpty) (.deliver n) ++ when (!m.views.isEmpty) (.view n) ++
    -- It starts when it knows the membership (`R_MEMBERSHIP`, `R_PEER_DATA`).
    when (m.ctl.state = .starting && m.ctl.peerSeq ≠ 0) (.start n) ++
    when m.ctl.query.isSome (.query n) ++
    (List.range m.ctl.syncs.length).map (.sync n · none) ++
    when (m.ctl.records ≠ 0) (.record n true) ++
    when (m.ctl.dc && m.ctl.state = .policyEngine && (m.ctl.te.isNone || m.ctl.graph ≠ .running))
      (.graphStarts n) ++
    when (m.ctl.graph = .running && m.ctl.te.isNone) (.graphEnds n false) ++
    (List.range ((m.ctl.te.map (·.asking.length)).getD 0)).map (.metadata n)

/-- The node whose controller waits for the answer to a request for a fencing, if it runs still.

upstream: none (access to the requests) -/
def Cluster.askerOf (s : Cluster) (f : Fencing) : Option NodeId := f.order.bind fun o =>
  (List.range s.members.length).find? fun n =>
    s.running n && (s.member n).ctl.te.any (·.uuid = o.name.controller)

/-- What the fencer tells the controller of `n` next: the answers and the news of the requests that have ended, which
come over one connection, in the order in which these ended (`Cluster.endedFirst`), each answer before the news. The
answer that a request took too long is the controller's own, and waits for nothing until the request ends.

upstream: daemons/fenced/fenced_remote.c:handle_local_reply_and_notify @ Pacemaker-2.1.11 (and
lib/fencing/st_client.c:stonith_dispatch_internal) -/
def Cluster.toldNext (s : Cluster) (n : NodeId) : Option Kind :=
  (s.fencings.zipIdx.filter (·.1.ended.isSome)).findSome? fun (f, i) =>
    if f.answer.isSome && s.askerOf f = some n then some (.fenceAnswer i)
    else if f.untold.contains n then some (.fenceTell i n) else none

/-- What the fencers and the fence device may do next that needs no fault: turn a node off, end a request, and tell
the controllers. A controller with messages left in its outbox is told later.

upstream: none (the transition relation of the model) -/
def Cluster.fenceWork (s : Cluster) : List Kind :=
  let free (n : NodeId) : Bool := (s.member n).outbox.isEmpty
  (s.fencings.zipIdx.flatMap fun (f, i) => if f.ended.isSome then [] else
    (if f.merged then [] else [if f.off then .fenceReport i true else .fenceOff i false]) ++
    (if f.answer.isSome && (s.askerOf f).any free then [.fenceAnswer i] else [])) ++
  if s.fencings.isEmpty then [] else ((List.range s.members.length).filter free).filterMap s.toldNext

/-- What comes before anything else, if there is such a thing: the end of a fencing whose device has turned the node
off, the answer to the DC that asked and then the news to each controller, where these are not late. Late ones that
were sent to the same controller before come first.

upstream: daemons/fenced/fenced_remote.c:handle_local_reply_and_notify @ Pacemaker-2.1.11 (the order; that nothing
comes between is a bound of the explorations, `Budget.lateNews`) -/
def Cluster.urgent (s : Cluster) : List Kind :=
  let told (n : NodeId) : List Kind :=
    if (s.member n).outbox.isEmpty then (s.toldNext n).toList else [.order n]
  ((s.fencings.zipIdx.filter (!·.1.late)).findSome? fun (f, i) =>
    if f.ended.isNone && !f.merged && f.off then some [.fenceReport i true]
    else if f.ended.isNone then none
    else ((if f.answer.isSome then s.askerOf f else none).or f.untold.head?).map told).getD []

/-- Whether a message that has a node forgotten waits somewhere.

upstream: none (access to the messages) -/
def Cluster.forgetting (s : Cluster) : Bool :=
  (List.range s.members.length).any fun n => ((s.member n).messages n).any (·.2 matches .forget _)

/-- The kinds of events that are enabled in `s`. A client removes a node again only once the messages about the
first time have been handled.

upstream: none (the transition relation of the model) -/
def kinds (s : Cluster) : List Kind :=
  let ids := List.range s.members.length
  let b := s.budget
  let up := s.parts.flatten
  let run := up.filter s.running
  let free := run.filter fun n => (s.member n).outbox.isEmpty
  let dcs := free.filter fun n => (s.member n).ctl.dc
  let within (k : Nat) (l : List Kind) : List Kind := if k = 0 then [] else l
  if !s.urgent.isEmpty then s.urgent else
  up.flatMap (fun n => (s.member n).work n) ++ s.fenceWork ++
  s.parts.flatMap (fun p =>
    let early := !s.quiet p
    if early && b.earlyTimers = 0 then [] else
      (p.filter fun n => (s.member n).outbox.isEmpty).flatMap fun n =>
        (s.member n).timers.map (.timer n · early)) ++
  within b.cibFailures (free.flatMap fun n =>
    let c := (s.member n).ctl
    (List.range c.syncs.length).flatMap (fun i => [.sync n i (some .old), .sync n i (some .failed)]) ++
    if c.records = 0 then [] else [.record n false]) ++
  within b.transitions (dcs.flatMap fun n => match (s.member n).ctl.graph with
    | .running => if s.resource then [.recalculate n] else [.graphEnds n true]
    | .done => [.recalculate n]
    | .gone => []) ++
  within b.cpuTicks (run.map .tick) ++
  within b.changes (s.parts.map .change) ++
  within b.schedulerRestarts ((run.filter fun n =>
    !(s.member n).ctl.dc && (s.member n).graphs ≠ 0).map .restartScheduler) ++
  within b.erases ((free.filter fun n => (s.member n).joined && (s.member n).ctl.te.isSome).map .erase) ++
  within b.standbys ((s.parts.filter fun p => p.all fun n => dcs.contains n || !s.running n ||
    !(s.member n).ctl.dc).flatMap fun p => ids.map (.standby p)) ++
  within b.removals (if s.removal.any (!·.pending) && !s.forgetting then (free.filter fun n => (s.member n).joined).map .remove
    else []) ++
  (if s.removal.any (·.pending) then .purge true :: within b.cibFailures [.purge false] else []) ++
  (if s.fences.isNone then [] else
    within b.fenceRequests (up.flatMap fun n => (ids.filter (· ≠ n)).map (.fenceAsk n)) ++
    within b.fenceFailures (s.fencings.zipIdx.flatMap fun (f, i) =>
      (if f.ended.isNone && !f.merged && !f.off then [.fenceReport i false] else []) ++
      if f.ended.isNone && f.waits then [.fenceLate i] else []) ++
    within b.lateNews ((s.fencings.zipIdx.filter fun (f, _) => f.ended.isNone && !f.merged && !f.off).map fun (_, i) =>
      .fenceOff i true)) ++
  within b.daemonCrash (run.map .kill) ++
  within b.crashReboot (up.map .crash) ++
  (s.configured.filter fun n => !up.contains n && !(s.member n).off).flatMap
    (fun n => .boot n [] :: s.parts.map (.boot n)) ++
  within b.partition (s.parts.flatMap fun p => (splits p).map (.partition p)) ++
  s.parts.flatMap fun p => (s.parts.filter fun q => p.head! < q.head!).map (.merge p)

/-- What a controller may do next in a loose run that needs no fault: also what is seldom, since a
trace shows whether it happened. A failure to record a node that joined is left out.

upstream: none (the transition relation of the model) -/
def Member.looseWork (m : Member) (n : NodeId) : List Kind :=
  let when (b : Bool) (k : Kind) : List Kind := if b then [k] else []
  let c := m.ctl
  when (m.joined && !m.outbox.isEmpty) (.order n) ++
  if c.exited then when m.joined (.leave n) ++ when (!m.joined && !c.staysDown) (.spawn n)
  else
    when (!m.joined) (.join n) ++
    -- The state machine goes before the next message of the process group.
    when c.woken (.resume n) ++
    when (!m.inbox.isEmpty && !c.woken) (.deliver n) ++
    when (!c.woken && (!c.queue.isEmpty || !c.acts.isEmpty)) (.wake n) ++
    when (!m.views.isEmpty) (.view n) ++
    -- Corosync tells only the latest of the changes that came before the last one was told.
    when (m.views.length > 1) (.skipView n) ++
    when (c.peerSeq ≠ 0 && (c.acts.contains .start || c.queue.any (·.acts.contains .start)))
      (.start n) ++
    when c.query.isSome (.query n) ++
    (List.range c.syncs.length).flatMap (fun i =>
      [.sync n i (some .ok), .sync n i (some .old), .sync n i (some .failed)]) ++
    when (c.records ≠ 0) (.record n true) ++
    when (c.dc && c.state = .policyEngine) (.graphStarts n) ++
    (if c.graph = .running then [.graphEnds n false, .graphEnds n true] else []) ++
    when (c.dc && c.graph = .done) (.recalculate n) ++
    when c.dc (.edited n) ++
    m.timers.map (.timer n · false)

/-- The kinds of events that are enabled in `s` in a loose run.

upstream: none (the transition relation of the model) -/
def looseKinds (s : Cluster) : List Kind :=
  let up := s.parts.flatten
  up.flatMap (fun n => (s.member n).looseWork n) ++
  (up.filter s.running).map .kill ++ up.map .crash ++
  ((List.range s.members.length).filter (!up.contains ·)).flatMap
    (fun n => .boot n [] :: s.parts.map (.boot n)) ++
  s.parts.flatMap (fun p => (splits p).map (.partition p)) ++
  s.parts.map .reform ++
  s.parts.flatMap fun p => (s.parts.filter fun q => p.head! < q.head!).map (.merge p)

/-- A step in which the state machine runs at once, also in a loose run, where upstream another event
may come before it.

upstream: none (the transition relation of the model) -/
def atOnce (f : Node → Step) (n : Node) : Step :=
  (f { n with deferred := false }).map ({ · with deferred := n.deferred })

/-- Whether the resource runs well on node `n`, and nothing is to stop it: it is active there and nowhere else,
as the operation that ended last there found or left it; so say the records in the CIB of each DC, with no
failure; and no stop is planned, ordered or under way anywhere, nor a start on another node, after which it may
have to be stopped as it runs twice; the node is not in standby by any CIB; and its part has quorum: every DC of
the part knows that, and no membership without quorum waits there to be handled, since without quorum the
resource is stopped. Of the records, too, only those of the DCs of the part count.

upstream: none (what the expected properties are about) -/
def Cluster.runsWell (s : Cluster) (n : NodeId) : Bool :=
  let ns := List.range s.members.length
  let lost (v : View) : Bool := !v.quorum
  let part := (s.partOf n).map s.member
  s.quorate (s.partOf n) && part.all (fun m => (!m.ctl.dc || m.ctl.exited || m.ctl.quorum) &&
      !m.views.any lost && !m.inbox.any fun | .view v => lost v | _ => false) &&
    ns.all (fun p => (s.member p).exec.active == (p == n)) &&
    (s.member n).exec.last.any (·.outcome = .running) && s.members.all (!·.standby.contains n) &&
    part.all (fun m =>
      !(m.ctl.dc && !m.ctl.exited) || ns.all fun p =>
        let r := recordOf m.records p
        r.gaveUp.isNone &&
          if p = n then r.status = .running else r.status = .stopped || r.status = .unknown) &&
    s.members.all fun m => (m.exec.queue ++ m.exec.loose ++ (m.messages 0).flatMap (·.2.orders) ++
      (m.ctl.te.toList.flatMap fun e => e.asking ++ (e.actions.filter (!·.confirmed)).map (·.order))).all
        fun o => o.task ≠ .stop && (o.task ≠ .start || o.node = n)

/-- The ways in which a result that is not recorded may come to the DC, as the controller of `n` has the record
deleted too: as a message, or before the DC sees the deletion (`early`), which it can if nothing else that was
sent to it still waits.

upstream: none (the transition relation of the model) -/
def Cluster.ways (s : Cluster) (n : NodeId) (results : Bool) : List Bool :=
  let others := (s.partOf n).filter fun p => p ≠ n && s.running p && (s.member p).ctl.dc
  if results && !(s.member n).ctl.dc && !others.isEmpty &&
    others.all (fun p => (s.member p).inbox.isEmpty && (s.member p).outbox.isEmpty) then [false, true]
  else [false]

/-- Whether an event is a fault, comes from a client, or is within a budget: what
`Expect.Aftermath` has an end.

upstream: none (the events of the transition system) -/
def Move.disturbs : Move → Bool
  | .partition .. | .merge .. | .crash _ | .boot .. | .kill _ | .change _ | .tick _
  | .fenceAsk .. | .fenceOff .. | .fenceLate .. => true
  | .recalculate _ | .restartScheduler _ | .erase .. | .standby .. | .remove _ | .purge .. => true
  | .plan _ _ moved => moved
  | .timer _ _ early => early
  | .graphEnds _ again => again
  | .record _ ok | .fenceReport _ _ ok => !ok
  | .sync _ _ result => result ≠ .ok
  | _ => false

/-- The requests with those first that have ended, in the order in which they did: `before` tells of each of the present
ones whether it had ended before the last change.

upstream: none (the order of the messages of a fencer) -/
def Cluster.endedFirst (s : Cluster) (before : List Bool) : Cluster :=
  let l := s.fencings.zip before
  { s with fencings := ((l.filter (·.2)) ++ (l.filter fun (f, b) => !b && f.ended.isSome) ++
      l.filter fun (f, b) => !b && f.ended.isNone).map (·.1) }

/-- What a change makes of the requests for fencings: one whose executor is down ends without success, as do those
that were merged with it; where the node that asked is parted from the executor, the answer to its DC is that it failed,
and a merged request ends so; only controllers that run are still told, and answered; and one of which nobody is to be
told is forgotten.

upstream: none (approximates daemons/fenced/fenced_remote.c, whose requests end by a timeout then) -/
def Cluster.tendFencings (s : Cluster) : Cluster :=
  if s.fencings.isEmpty then s else
  let up := s.parts.flatten
  let before := s.fencings.map (·.ended.isSome)
  let fencings := s.fencings.map fun f =>
    let f := if f.ended.isNone && !up.contains f.executor then
      { f with ended := some false, answer := if f.waits then some false else f.answer, waits := false } else f
    let f := if f.ended.isNone && !(s.partOf f.asker).contains f.executor then
      { f with ended := if f.merged then some false else none, waits := false,
               answer := if f.waits then some false else f.answer } else f
    let f := if (s.askerOf f).isNone then { f with waits := false, answer := none } else f
    { f with untold := f.untold.filter s.running }
  let s := ({ s with fencings } : Cluster).endedFirst before
  { s with fencings := s.fencings.filter fun f => f.ended.isNone || f.answer.isSome || !f.untold.isEmpty }

/-- Keep the marks for the properties after an event: another request or a fault ends `Exec.calm`, and a
partition `Exec.able`; and once an operation has ended that began after an erasure, no DC is `Engine.unsure`
of the node. If the resource was erased once more meanwhile, that is still so for the transition that the
operation belongs to, which was made after the first erasure. A transition of another DC that was made between
the two stays unsure although the node was checked, so with two erasures and a new DC,
`Expect.expectCheckedAfterErase` may be found violated where it is not. For fencing (`Watch`), those that a DC has
let in are not lost for each other any more, nor is one of whose fencing a controller is told, for all of that one's part.

upstream: none (what the expected properties are about) -/
def Cluster.mark (e : Event) (s : Cluster) : Cluster :=
  let s := match s.removal with
    | none => s
    | some r =>
      let part := s.partOf r.asker
      { s with removal := some { r with
          pending := r.pending && !part.isEmpty, reach := r.reach.filter part.contains } }
  if !s.resource then s else
  let s := s.tendFencings
  let s : Cluster := match e.action with
    | .deliver d (.msg p (.confirm ..) _) =>
      let letIn (q : NodeId) : Bool := (s.member d).ctl.phase q = Design.Phase.confirmed
      if letIn p then s.watched ((s.partOf d).filter letIn) fun w =>
        { w with lost := w.lost.filter (!letIn ·), strange := w.strange.filter (!letIn ·),
                 alive := w.alive.filter (!letIn ·) } else s
    | .fenceTell n p true | .fenceAnswer n p true =>
      if s.fences.isNone || n = p then s else s.modifyAll (s.partOf n) fun m =>
        let watch : Watch := { m.watch with
          lost := m.watch.lost.erase p, strange := m.watch.strange.erase p, told := insertNode p m.watch.told }
        let te := m.ctl.te.map fun x => { x with unfenced := x.unfenced.erase p }
        { m with watch, ctl := { m.ctl with te } }
    | _ => s
  let checks (x : Engine) (n : NodeId) : Bool := match e.action with
    | .looseEnds p d _ => p = n && d.order.name.controller = x.uuid && d.order.name.graph = x.graph
    | _ => false
  let unsure (x : Engine) (n : NodeId) : Bool := !(s.member n).exec.unchecked.isEmpty && !checks x n
  { s with members := s.members.map fun m => { m with
      exec := { m.exec with
        calm := m.exec.calm && (!e.action.disturbs || e.action matches .erase ..),
        able := m.exec.able && !(e.action matches .partition ..) },
      ctl := { m.ctl with te := m.ctl.te.map fun x => { x with unsure := x.unsure.filter (unsure x) } } } }

/-- Change the request number `i` for the fencing of `p`, and those that were merged with it.

upstream: daemons/fenced/fenced_remote.c:finalize_op_duplicates @ Pacemaker-2.1.11 -/
def Cluster.onRequest (s : Cluster) (i : Nat) (p : NodeId) (f : Fencing → Fencing) : Cluster :=
  let executor := s.fencings[i]?.map (·.executor)
  { s with fencings := s.fencings.mapIdx fun j g =>
      if j = i || (g.merged && g.target = p && g.ended.isNone && some g.executor = executor) then f g else g }

/-- Node `n` goes down at once, in each way in which the nodes of its part may miss its latest messages.

upstream: none (the fault model) -/
def Cluster.goesDown (s : Cluster) (n : NodeId) : List (Cluster × List (NodeId × Nat)) :=
  let rest := (s.partOf n).erase n
  (s.cuts rest [n]).map fun (t, dropped) =>
    let t := t.lose rest [n]
    let t := t.modify n fun m =>
      let m := m.gone
      -- The status section of the CIB is not on the disk.
      { m with ctl := { m.ctl with staysDown := false }, exec := {}, records := [], graphs := 0,
               version := if s.fences.isSome then { m.version with numUpdates := 0 } else m.version,
               states := m.states.map fun _ => none, alone := s.twoNode }
    let t := { t with parts := normParts (t.parts.map fun p => List.erase p n) }
    ((if rest.isEmpty then t else t.newRing rest).normRanks, dropped)

/-- The transitions of one kind of event from `s`.

upstream: none (the transition relation of the model) -/
def gen (s : Cluster) : Kind → List (Event × Cluster)
  | .deliver n => match (s.member n).inbox with
    | [] => []
    | d :: rest =>
      (s.modify n ({ · with inbox := rest })).steps n (.deliver n d) fun r c => match d with
        | .msg src m _ => match m with
          | .order _ | .result _ => handed r src m c
          | _ => deliver r src m c
        | .group left members => groupChanged r left members c
        | .view v => membershipChanged r v.seq v.members v.quorum c
  | .view n => match (s.member n).views with
    | [] => []
    | v :: rest => (s.modify n ({ · with views := rest })).steps n (.view n v) fun r c =>
        membershipChanged r v.seq v.members v.quorum c
  | .order n => [({ action := .order n }, s.order n)]
  | .timer n t early =>
    let s := if early then
      { s with budget := { s.budget with earlyTimers := s.budget.earlyTimers - 1 } } else s
    s.steps n (.timer n t early) fun r => match t with
      | .action i => timeUp r i
      | _ => timer r t
  | .query n =>
    let version := (s.member n).version
    -- In a loose run, the trace gives the version for each answer, and nothing else reads it: without it
    -- the states that differ only in what an earlier answer said are one.
    let s := if s.loose then s.modify n ({ · with version := ⟨0, 0, 0⟩ }) else s
    s.steps n (.query n) (queryDone · version true)
  | .sync n i forced => match (s.member n).ctl.syncs[i]? with
    | none => []
    | some from_ =>
      let result := forced.getD (s.syncEnd n from_)
      let s := if forced.isSome then
        { s with budget := { s.budget with cibFailures := s.budget.cibFailures - 1 } } else s
      let host := s.member from_
      -- In a loose run, the versions come from the trace.
      -- Each CIB manager refuses a copy that is older than its own CIB (`cib_process_replace`).
      let s := if result = .ok && !s.loose then
        let older (m : Member) := Cib.compareVersions host.version m.version ≠ .lt
        -- A deletion that is lost as the CIB is replaced is not meant by the properties.
        let has (m : Member) := s.removal.any fun r => m.nodes.contains r.node
        let lost := !host.purged && has host &&
          (s.partOf n).any fun p => older (s.member p) && (s.member p).purged && !has (s.member p)
        let s := { s with removal := s.removal.map fun r : Removal => { r with told := r.told && !lost } }
        s.modifyAll (s.partOf n) fun m => if older m then
          { m with version := host.version, dcUuid := host.dcUuid, standby := host.standby,
                   nodes := host.nodes, purged := host.purged, states := host.states,
                   records := if host.states.isEmpty then m.records else host.records } else m
        else s
      s.steps n (.sync n i result) (syncDone · i result)
  | .record n ok =>
    let s := if ok then s else
      { s with budget := { s.budget with cibFailures := s.budget.cibFailures - 1 } }
    s.steps n (.record n ok) (recordDone · ok)
  | .start n => s.steps n (.start n) started
  | .graphStarts n => if s.resource then
      let m := s.member n
      let joined := (List.range s.members.length).filter fun p =>
        m.ctl.active p && m.ctl.phase p = .confirmed
      let graph := m.nextGraph
      let status (p : NodeId) := (recordOf m.records p).status
      let moves := s.budget.moves ≠ 0
      let answers := if s.fences.isSome then
          fencingPlans (List.range s.members.length) n (fun p => m.states[p]?.join) m.ctl.quorum status
            m.standby.contains moves
        else plans joined (joined.length = s.members.length) m.ctl.quorum status (m.standby.contains ·) moves
      answers.flatMap fun (ps, moved) =>
          let s := s.modify n ({ · with graphs := graph })
          let s := if moved then
            { s with budget := { s.budget with moves := s.budget.moves - 1 } } else s
          let unsure := (List.range s.members.length).filter fun p =>
            (s.member p).exec.unchecked.contains n
          s.steps n (.plan n ps moved) fun _ c =>
            { n := (begins true graph ps c).onEngine ({ · with unsure, standby := s.asked, unfenced := s.toFence n }) }
    else s.steps n (.graphStarts n) fun r c =>
      if s.loose then atOnce (answered r) c else { n := graphStarts c }
  | .graphEnds n again =>
    let s := if again then
      { s with budget := { s.budget with transitions := s.budget.transitions - 1 } } else s
    s.steps n (.graphEnds n again) (graphEnds · again)
  | .recalculate n =>
    let s := { s with budget := { s.budget with transitions := s.budget.transitions - 1 } }
    s.steps n (.recalculate n) fun r =>
      if s.resource then interrupted r else atOnce (recalculate r)
  | .tick n =>
    [({ action := .tick n },
      { s.modify n fun m => { m with cpu := m.cpu + 1 } with
        budget := { s.budget with cpuTicks := s.budget.cpuTicks - 1 } })]
  | .change p =>
    let version := s.newVersion
    [({ action := .change p },
      { s.modifyAll p ({ · with version }) with
        budget := { s.budget with changes := s.budget.changes - 1 } })]
  | .standby p n =>
    let on := !p.any fun q => (s.member q).standby.contains n
    let put (l : List NodeId) := if on then insertNode n l else l.erase n
    let version := s.newVersion
    let t := s.modifyAll p fun m => { m with version, standby := put m.standby }
    let t := { t with
      asked := if p.length = s.members.length then put s.asked else s.asked.erase n
      budget := { s.budget with standbys := s.budget.standbys - 1 } }
    let (t, began, out) := (p.filter fun d => s.running d && (s.member d).ctl.dc).foldl (init := (t, [], []))
      fun (t, began, out) d =>
        let m := t.member d
        let (t, b, o) := t.applyAll d (seesChange { cpu := m.cpu } m.ctl)
        (t, began ++ b, out ++ o)
    [(Event.ofEffects (.standby p n on) false began out, t)]
  | .remove n =>
    let s := { s with
      removal := s.removal.map fun r : Removal => { r with asker := n, pending := true, reach := s.group (s.partOf n) }
      budget := { s.budget with removals := s.budget.removals - 1 } }
    s.steps n (.remove n) fun _ c => relayForget ((s.removal.map (·.node)).getD 0) c
  | .purge ok => match s.removal with
    | none => []
    | some r =>
      let version := s.newVersion
      let t := if ok then s.modifyAll (s.partOf r.asker) fun m =>
          { m with version, nodes := m.nodes.erase r.node, purged := true }
        else { s with budget := { s.budget with cibFailures := s.budget.cibFailures - 1 } }
      -- The tool does not say that the change of the CIB failed as it was to be committed.
      [({ action := .purge r.asker ok }, { t with removal := some { r with pending := false, told := true } })]
  | .leave n =>
    let rest := (s.partOf n).erase n
    [({ action := .leave n }, (((s.departs rest (s.letIn n)).lose rest [n]).modify n Member.gone).normRanks)]
  | .spawn n =>
    let uuid := freshName s.controllers
    let part := s.partOf n
    let members := sortNodes (n :: s.group part)
    let view : View := { seq := s.rings.getD n 0, members := part, quorum := s.quorate part }
    let s := s.modify n fun m =>
      -- As it connects, it takes itself to be online (`pcmk__cpg_connect`).
      { m with ctl := { m.ctl with exited := false, acts := if s.loose then [.start] else [] }.setPeer n
                 ({ · with known := true, online := true }), joined := !s.loose,
               views := if s.jointViews then [] else [view],
               rank := 1 + (s.members.map (·.rank)).foldl max 0 }
    let te : Engine := { uuid, fencing := s.fences.map (FenceState.fresh s.members.length) }
    let s := if s.resource then
      s.modify n fun m => { m with ctl := { m.ctl with te := some te }, graphs := 0 } else s
    let s := if s.loose then s else s.enqueue members (.group [] members)
    let s := s.addNodes n (((s.member n).ctl.nodesWritten .started s.configured).getD [])
    [({ action := .spawn n, notes := if s.loose then [{ kind := "start" }] else [] },
      (if s.jointViews then s.enqueue [n] (.view view) else s).normRanks)]
  | .kill n =>
    let s := { s with budget := { s.budget with daemonCrash := s.budget.daemonCrash - 1 } }
    [({ action := .kill n }, s.modify n fun m => { m with ctl := { m.ctl with exited := true } })]
  | .crash n =>
    (((s.departs ((s.partOf n).erase n) (s.letIn n)).turnsOff n false).goesDown n).map fun (t, dropped) => ({ action := .crash n, dropped },
      { t with budget := { t.budget with crashReboot := t.budget.crashReboot - 1 } })
  | .boot n part =>
    let joined := insertNode n part
    let s := s.wakes n part
    let s := { s with parts := normParts (s.parts.erase part ++ [joined]) }
    [({ action := .boot n part }, s.newRing joined)]
  | .partition part g =>
    let h := part.filter (!g.contains ·)
    (s.cuts g h).flatMap fun (t, d) => (t.cuts h g).map fun (t, d') =>
      let t := { t with parts := normParts (t.parts.erase part ++ [g, h]),
                        budget := { t.budget with partition := t.budget.partition - 1 } }
      ({ action := .partition part g, dropped := d ++ d' },
        ((((t.departs g h).departs h g |>.lose g h).lose h g).newRing h).newRing g)
  | .merge a b =>
    let joined := sortNodes (a ++ b)
    let s := s.meet a b
    let s := { s with parts := normParts ((s.parts.erase a).erase b ++ [joined]) }
    let s := if (s.group a).isEmpty || (s.group b).isEmpty then s else
      s.enqueue joined (.group [] (s.group joined))
    [({ action := .merge a b }, s.newRing joined)]
  | .join n =>
    let s := s.modify n ({ · with joined := true })
    let members := sortNodes (s.group (s.partOf n))
    [({ action := .join n }, s.enqueue members (.group [] members))]
  | .resume n => s.steps n (.resume n) resume
  | .wake n => s.steps n (.wake n) fun r c => resume r c.wake
  | .edited n => s.steps n (.edited n) edited
  | .skipView n => [({ action := .skipView n }, s.modify n fun m => { m with views := m.views.tail })]
  | .reform p => [({ action := .reform p }, s.newRing p)]
  | .given n g => [({ action := .given n g }, s.modify n fun m => match g with
      | .cpu us => { m with cpu := us }
      | .version v => { m with version := v }
      | .table l => { m with ctl := { m.ctl with table := l } }
      | .downs l => { m with ctl := { m.ctl with expectedDown := l } }
      | .fenced p => { m with ctl := m.ctl.setPhase p .none })]
  | .metadata n i => s.steps n (.metadata n i) (metadataComes · i · (!(s.member n).exec.dropped))
  | .operationEnds n => match (s.member n).exec.pop with
    | (_, none, _) => []
    | (x, some d, began) =>
      let t := s.modify n ({ · with exec := x })
      if !s.hearsEnd n then [({ action := .operationEnds n d, began }, t)]
      else (t.steps n (.operationEnds n d) fun r => operationEnds r d).map fun (e, t) =>
        ({ e with began := began ++ e.began }, t)
  | .looseEnds n => match (s.member n).exec.popLoose with
    | (_, none, _) => []
    | (x, some d, began) =>
      let t := s.modify n ({ · with exec := x })
      if !s.hearsEnd n then [({ action := .looseEnds n d false, began }, t)]
      else (t.ways n x.dropped).flatMap fun early =>
        (t.steps n (.looseEnds n d early) fun r => looseEnds r (!x.dropped) d early).map fun (e, t) =>
          ({ e with began := began ++ e.began }, t)
  | .erase n =>
    let x := (s.member n).exec
    let well := s.runsWell n
    let members := s.members.mapIdx fun p m => { m with exec := { m.exec with calm := p == n && well } }
    let t := { s with members, budget := { s.budget with erases := s.budget.erases - 1 } }
    (t.ways n (!x.dropped && 1 < x.queue.length)).flatMap fun early =>
      t.steps n (.erase n early) fun r =>
        erase r (!x.dropped) (!x.queue.isEmpty) (x.queue.drop 1) early
  | .restartScheduler n =>
    [({ action := .restartScheduler n },
      { s.modify n ({ · with graphs := 0 }) with
        budget := { s.budget with schedulerRestarts := s.budget.schedulerRestarts - 1 } })]
  | .fenceAsk n p =>
    let s := { s with budget := { s.budget with fenceRequests := s.budget.fenceRequests - 1 } }
    [({ action := .fenceAsk n p }, s.askFencing n p none)]
  | .fenceOff i late => match s.fencings[i]? with
    | none => []
    | some f =>
      let p := f.target
      let s := if late then { s with budget := { s.budget with lateNews := s.budget.lateNews - 1 } } else s
      let s := (s.onRequest i p ({ · with off := true, late })).turnsOff p true
      if s.parts.flatten.contains p then
        (s.goesDown p).map fun (t, dropped) =>
          ({ action := .fenceOff i p late, dropped }, t.modify p ({ · with off := s.staysOff }))
      else [({ action := .fenceOff i p late }, s)]
  | .fenceReport i ok => match s.fencings[i]? with
    | none => []
    | some f =>
      let p := f.target
      let s := if ok then s else
        { s with budget := { s.budget with fenceFailures := s.budget.fenceFailures - 1 } }
      let before := s.fencings.map (·.ended.isSome)
      -- Of a request that was merged only the fencer knows to which it came, and so tells only its own controller.
      let untold (g : Fencing) := ((s.partOf f.executor).filter s.running).filter fun n => !g.merged || n = g.asker
      let s := s.onRequest i p fun g =>
        { g with ended := some ok, untold := untold g, late := f.late, waits := false,
                 answer := if g.waits then some ok else g.answer }
      [({ action := .fenceReport i p ok }, s.endedFirst before)]
  | .fenceLate i => match s.fencings[i]? with
    | none => []
    | some f =>
      [({ action := .fenceLate i f.target },
        { s with fencings := s.fencings.set i { f with waits := false, answer := some false },
                 budget := { s.budget with fenceFailures := s.budget.fenceFailures - 1 } })]
  | .fenceAnswer i => match s.fencings[i]? with
    | none => []
    | some f => match f.order, f.answer, s.askerOf f with
      | some o, some ok, some n =>
        let s := { s with fencings := s.fencings.set i { f with answer := none } }
        s.steps n (.fenceAnswer n f.target ok) fun r => fenceAnswered r o ok
      | _, _, _ => []
  | .fenceTell i n => match s.fencings[i]? with
    | none => []
    | some f =>
      let ok := f.ended = some true
      let own := f.order.any fun o => (s.member n).ctl.te.any (·.uuid = o.name.controller)
      let s := { s with fencings := s.fencings.set i { f with untold := f.untold.erase n } }
      s.steps n (.fenceTell n f.target ok) fun r => fenceTold r f.target ok own (f.executor = n)

/-- Every event enabled in `s`, with the state it leads to.

upstream: none (the transition relation of the model) -/
def next (s : Cluster) : List (Event × Cluster) :=
  ((kinds s).flatMap (gen s)).map fun (e, t) => (e, (t.mark e).tidied)

/-! ## The initial states -/

/-- Every way to give the processor times `1 .. nodes` to that many nodes, one for each order of
them, ties included: those whose times are the numbers from 1 without a gap.

upstream: none (the model's initial states) -/
def cpuOrders (nodes : Nat) : List (List Nat) :=
  let all := (List.range nodes).foldl (fun ls _ =>
    ls.flatMap fun l => (List.range nodes).map fun k => (k + 1) :: l) [[]]
  all.filter fun l => (List.range (l.foldl max 0)).all fun k => l.contains (k + 1)

/-- Node `n` of a cluster that has settled with the DC `d`, whose controller was started first.

upstream: none (a settled cluster, as after the start of every node and a join) -/
def settledMember (nodes : Nat) (d n : NodeId) (cpu : Nat) : Member :=
  let peer (j : Design.Phase) : Peer := { known := true, member := true, online := true, join := j }
  let common : Node :=
    { self := n, starting := false, dcName := some d, quorum := true, peerSeq := 1,
      peers := List.replicate nodes (peer .none) }
  let ctl : Node := if n = d then
      { common with
        state := .idle, dc := true, primary := true, haveCib := true, graph := .done,
        election := { state := .won, count := 1 }, joinId := 1, membershipId := 1,
        best := some (d, ⟨0, 1, 0⟩), peers := List.replicate nodes (peer .confirmed) }
    else { common with state := .notDc, election := { state := .lost, lossSet := true } }
  { ctl, dcUuid := some d, cpu, rank := if n = d then 1 else if n < d then n + 2 else n + 1 }

/-- A settled cluster with the resource, which runs on node `holder`: every node was probed, and the
resource was started there, all in the first transition of the DC `d`.

upstream: none (a settled cluster, as after the start of every node and a join) -/
def Cluster.withResource (s : Cluster) (d holder : NodeId) : Cluster :=
  let term : Term := ⟨d + 1, 1⟩
  let ids := List.range s.members.length
  let done (n : NodeId) : Done :=
    let name (i : Nat) : Design.ActionName := ⟨d + 1, 1, i⟩
    if n = holder then ⟨⟨.start, n, name s.members.length, term⟩, .running⟩
    else ⟨⟨.other, n, name n, term⟩, .stopped⟩
  let records := ids.map fun n => ({ last := some ((done n).order, some (done n).outcome) } : Record)
  let members := s.members.mapIdx fun n m =>
    let takes := if n = d then 1 else 0
    let te : Engine := { uuid := n + 1, takes, held := some (done n), cached := true }
    let exec : Exec :=
      { active := n == holder, last := some (done n), probed := true, joined := some term }
    { m with ctl := { m.ctl with te := some te }, exec, records, graphs := takes }
  ({ s with resource := true, members } : Cluster).tidy

/-- With nodes that are fenced, after `attempts` failures no more at once; `d`: the DC, if the cluster has settled. It
expects every node to be a member, and the others expect that of it. Every CIB has the records of the DC's.

upstream: none (a settled cluster, as after the start of every node and a join) -/
def Cluster.withFencing (s : Cluster) (attempts : Nat) (d : Option NodeId) : Cluster :=
  let nodes := s.members.length
  let state : NodeState := { member := true, online := true, joined := true, expected := .member }
  let records := (d.map fun d => (s.member d).records).getD []
  { s with fences := some attempts, members := s.members.mapIdx fun n m =>
    let fencing := { FenceState.fresh nodes attempts with
      expected := (List.range nodes).map fun p => if d = some n || d = some p then .member else .none }
    { m with version := { m.version with numUpdates := if d.isSome then 1 else 0 },
             states := List.replicate nodes (d.map fun _ => state), records,
             ctl := { m.ctl with te := m.ctl.te.map ({ · with fencing := some fencing }) } } }

/-- The initial states: every node is up, in one part. With `cold`, no controller was started yet;
else the cluster has settled, with any node as the DC, and the others started after it in the order
of their names. With a resource, that runs on any node of a cluster that has settled, and nowhere before.

upstream: none (the model's initial states) -/
def initial (b : Bounds) : List Cluster :=
  let ids := List.range b.nodes
  let state (members : List Member) : Cluster :=
    { members, parts := if ids.isEmpty then [] else [ids], rings := ids.map fun _ => 1,
      jointViews := b.jointViews, staysOff := b.staysOff, twoNode := b.twoNode, budget := b.budget }
  let fenced (d : Option NodeId) (s : Cluster) : Cluster :=
    if b.fencing then s.withFencing b.fenceAttempts d else s
  if b.removed then
    let last := b.nodes - 1
    (cpuOrders last).flatMap fun cpus => (List.range last).map fun d =>
      let peers (l : List Peer) := l ++ [{ known := true }]
      { members := ((List.range last).map fun n =>
          let m := settledMember last d n (cpus.getD n 0)
          { m with ctl := { m.ctl with peers := peers m.ctl.peers }, nodes := ids }) ++ [Member.idle last b.nodes],
        parts := [List.range last], rings := ids.map fun _ => 1,
        jointViews := b.jointViews, budget := b.budget, removal := some { node := last } }
  else (cpuOrders b.nodes).flatMap fun cpus =>
    let cpu n := cpus.getD n 0
    if b.cold then
      [fenced none { state (ids.map fun n => { Member.idle n b.nodes with cpu := cpu n }) with
          resource := b.resource }]
    else ids.flatMap fun d =>
      let s := state (ids.map fun n => settledMember b.nodes d n (cpu n))
      if b.resource then ids.map fun h => fenced (some d) (s.withResource d h) else [s]

/-- The transition system of a cluster of controllers within `b`.

upstream: none (the transition system of the model) -/
def system (b : Bounds) : Explore.System Cluster Event where
  init := initial b
  next := next

end PcmkVerif.Model.Controld
