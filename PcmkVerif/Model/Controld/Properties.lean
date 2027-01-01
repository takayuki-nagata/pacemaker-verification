-- SPDX-License-Identifier: GPL-2.0-or-later
import PcmkVerif.Model.Controld.Cluster

/-!
# The controllers: properties to explore

The statements of `PcmkVerif.Spec.Controld` and those of `PcmkVerif.Model.Controld.Expect` that are
about a cluster, decided on the states of `PcmkVerif.Model.Controld.Cluster` for the explorer.
`PcmkVerif.Proofs.ControldCluster` shows that each, where it holds, establishes the statement, but for
`settles`, which establishes less: it follows two fair runs from a state, not all of them, and is
asked after every fault and where only timers are left; and for `expect-transition-ends`, which follows two
such runs until no transition runs.

Those on the transitions and the resource (the second part) say something only where the model has these
(`Bounds.resource`). What they find also depends on the scheduler, which is ours (`plans`).

**Settled** (`Cluster.settled`) is a part in which nothing is left to do and no timer runs. It does not
ask for the budgets: a timer that runs, or a controller that is to be started, keeps a part from
being settled also where the bounds do not allow that step. Nor does it ask whether the queue of a
state machine is empty: what waits there for an event that will not come changes nothing. That parts
may merge is a matter of the environment.

**Two more** are about the model or the code, not about the cluster: `in-fuel`, that the model
finishes every step, and `graph-present`, that no controller reads a transition graph that is not
there.
-/

namespace PcmkVerif.Model.Controld

open Election (NodeId)

/-- Whether a part has settled: only a fault, a client or a merge can change it.

upstream: none (the model's notion of a settled part) -/
def Cluster.settled (s : Cluster) (part : List NodeId) : Bool :=
  s.quiet part && part.all fun n => (s.member n).timers.isEmpty

/-- Whether the controller of `n` runs and acts as the DC.

upstream: daemons/controld/controld_fsa.h:AM_I_DC @ Pacemaker-2.1.11 -/
def Cluster.isDc (s : Cluster) (n : NodeId) : Bool := s.running n && (s.member n).ctl.dc

/-- The node that the controller of `n` takes for the DC, if it runs and takes any.

upstream: daemons/controld/controld_globals.h:controld_globals_t @ Pacemaker-2.1.11 (`dc_name`) -/
def Cluster.namesDc (s : Cluster) (n : NodeId) : Option NodeId :=
  if s.running n then (s.member n).ctl.dcName else none

/-- Whether a DC of `part` counts `n` as a node that it can use: `n` joined, and is active.

upstream: daemons/controld/controld_join_dc.c:do_dc_join_ack @ Pacemaker-2.1.11 (what makes a node a
member) -/
def Cluster.counted (s : Cluster) (part : List NodeId) (n : NodeId) : Bool :=
  part.any fun d => s.isDc d && (s.member d).ctl.active n && (s.member d).ctl.phase n = .confirmed

/-- `Spec.Controld.OneDc`, decided for a part.

upstream: none (the decision of a property of the specification) -/
def oneDcB (s : Cluster) (part : List NodeId) : Bool :=
  let run := part.filter s.running
  !s.settled part || run.isEmpty || run.any fun d => run.all fun n => s.isDc n == (n == d)

/-- `Spec.Controld.DcRecorded`, decided for a part.

upstream: none (the decision of a property of the specification) -/
def dcRecordedB (s : Cluster) (part : List NodeId) : Bool :=
  let run := part.filter s.running
  !s.settled part || run.all fun d => !s.isDc d || run.all fun n => (s.member n).dcUuid == some d

/-- `Spec.Controld.LongestRunning`, decided for a part.

upstream: none (the decision of a property of the specification) -/
def longestRunningB (s : Cluster) (part : List NodeId) : Bool :=
  let run := part.filter s.running
  !s.settled part || run.all fun d => !s.isDc d ||
    run.all fun n => decide ((s.member d).rank ≤ (s.member n).rank)

/-- `Expect.expectOneDc`, decided for a part.

upstream: none (the decision of an expected property) -/
def expectOneDcB (s : Cluster) (part : List NodeId) : Bool :=
  !s.settled part || part.isEmpty || part.any fun d => part.all fun n =>
    s.isDc n == (n == d) && s.namesDc n == some d

/-- `Expect.expectAllCounted`, decided for a part.

upstream: none (the decision of an expected property) -/
def allCountedB (s : Cluster) (part : List NodeId) : Bool :=
  let known := part.flatMap fun d => List.range (s.member d).ctl.peers.length
  !s.settled part || part.isEmpty || (part ++ known).all fun n =>
    s.counted part n == part.contains n

/-! ## Whether a part settles -/

/-- Whether a kind of event is an answer of the node's own CIB manager, or the end of its start.

upstream: none (a run of the model, for the properties) -/
def Kind.isAnswer : Kind → Bool
  | .query _ | .sync .. | .record .. | .start _ => true
  | _ => false

/-- The next step of a fair run from `s`, in which no fault and no client comes: what is left to do
first, by the order of the nodes, and then the shortest timer; of several outcomes, the one in which
no loss is recent. With `answersFirst`, the answers of the CIB managers come before anything else. With
`late`, losses are recent, and the timers of operations run out before the others.

upstream: none (a run of the model, for the properties) -/
def fairStep (answersFirst : Bool) (s : Cluster) (late : Bool := false) : Option Cluster :=
  let up := s.parts.flatten
  let work := if !s.urgent.isEmpty then s.urgent else (up.flatMap fun n => (s.member n).work n) ++ s.fenceWork
  let work := if answersFirst then work.filter Kind.isAnswer ++ work else work
  let quiet := (s.parts.filter s.quiet).flatten
  -- An operation has some 80 s by default, less than all timers of the join but the first.
  let length : Timer → Nat
    | .dc => 1 | .action _ => if late then 0 else 2
    | .election => 3 | .integration => 4 | .finalization => 5
  let running := quiet.flatMap fun n => (s.member n).timers.map (n, ·)
  let ts := (List.range 6).flatMap fun k =>
    (running.filter (length ·.2 = k)).map fun (n, t) => Kind.timer n t false
  ((if work.isEmpty then ts else work).findSome? fun k =>
    if late then (gen s k).getLast? else (gen s k).head?).map fun (e, t) => (t.mark e).tidied

/-- The state that the fair run from `s` reaches as it comes to rest, or after `fuel` steps. The second
half of each 200 steps is `late`: nodes that go on with elections while the DC waits for an operation
have lost one just before, and that operation has been under way for longer than their timers.

upstream: none (a run of the model, for the properties) -/
def fairRun (answersFirst : Bool) : Nat → Cluster → Cluster
  | 0, s => s
  | fuel + 1, s => match fairStep answersFirst s (fuel / 100 % 2 = 0) with
    | some t => fairRun answersFirst fuel t
    | none => s

/-- The steps in which a cluster is to settle: several elections and joins of all nodes.

upstream: none (the bound of a run of the model) -/
def settleFuel (s : Cluster) : Nat := 400 * s.members.length

/-- Something of `Expect.expectSettles`: two fair runs from `s` without a further fault, one with the
answers of the CIB managers first, settle every part. It says nothing of the other fair runs. The runs
take the first thing that is left to do, by the order of the nodes, so one that uses up its steps may
have kept a later node waiting: such a violation is to be read for that.

upstream: none (the decision of an expected property) -/
def settlesB (s : Cluster) : Bool :=
  [false, true].all fun a =>
    let t := fairRun a (settleFuel s) s
    t.parts.all t.settled

/-- Whether nothing is left to do in any part but by timers.

upstream: none (where `settlesB` is asked) -/
def Cluster.atRest (s : Cluster) : Bool := s.parts.all s.quiet

/-! ## The resource -/

/-- The DCs of a part.

upstream: none (access to the state) -/
def Cluster.dcs (s : Cluster) (part : List NodeId) : List NodeId := part.filter s.isDc

/-- `Expect.expectOrdersCurrent`, decided for the operations that begin in a step from `s`: each was
ordered in the term whose DC took the node in last. (A DC orders only nodes that it has taken in, so an
order of a term that is not among those of the node would be an error of the model, and counts too.)

upstream: none (the decision of an expected property) -/
def ordersCurrentB (s : Cluster) (e : Event) : Bool :=
  e.began.all fun o => (s.member o.node).exec.joined.all (· = o.term)

/-- Whether the nodes `n` and `m` can communicate, and have been able to since the resource was last inactive
on one of them.

upstream: none (the decision of an expected property) -/
def Cluster.connected (s : Cluster) (n m : NodeId) : Bool :=
  s.parts.any (fun p => p.contains n && p.contains m) &&
    !((s.member n).exec.apart.contains m && (s.member m).exec.apart.contains n)

/-- `Expect.expectNotActiveTwice`, decided for a state.

upstream: none (the decision of an expected property) -/
def notActiveTwiceB (s : Cluster) : Bool :=
  let ns := (List.range s.members.length).filter fun n => (s.member n).exec.active
  ns.all fun n => ns.all fun m => n == m || !s.connected n m

/-- `Expect.expectResultOwn`, decided for the results that a DC takes in a step: each is that of the very
order that it is taken for, in the same term.

upstream: none (the decision of an expected property) -/
def resultOwnB (e : Event) : Bool := e.counted.all fun (d, o) => d.order = o

/-- What a record has as the last operation, with its outcome; a failure to answer counts as one.

upstream: lib/pengine/pe_actions.c:pe__is_newer_op @ Pacemaker-2.1.11 -/
def Record.newest (r : Record) : Option Done :=
  if r.superseded then r.last.bind fun (o, x) => x.map (Done.mk o) else r.gaveUp.map (Done.mk · .lost)

/-- Whether the last entry of a record is a failure to answer, and neither that operation nor a later one
of the same DC ended last (`last`). An operation of another DC is taken for a later one, as the numbers do
not tell: that would be a false alarm if it was earlier.

upstream: none (the decision of an expected property) -/
def Record.waitsFor (r : Record) (last : Option Done) : Bool :=
  !r.superseded && r.gaveUp.any fun g => last.all fun d =>
    d.order.name.controller == g.name.controller && d.order.name.graph < g.name.graph

/-- `Expect.expectRecordCurrent`, decided for a part: what the CIB of its DC has as the last operation of each node is
the one that ended last there. A node on which a stop failed is left out: it is to be fenced, which happens in the
model only with `Bounds.fencing`, so there something is left to do. So is one whose history was erased, until another
operation ends there.

upstream: none (the decision of an expected property) -/
def recordCurrentB (s : Cluster) (part : List NodeId) : Bool :=
  !s.settled part || !s.resource || (s.dcs part).all fun d => part.all fun n =>
    let r := recordOf (s.member d).records n
    let last := (s.member n).exec.last
    r.status = .stuck || (s.member n).exec.cleared || r.waitsFor last || r.newest = last

/-- `Spec.Controld.HistoryTellsLast`, decided for a part: the CIB of its DC has the operation that was
executed last on each node since the history was erased there, as one that ended.

upstream: none (the decision of a property of the specification) -/
def historyTellsLastB (s : Cluster) (part : List NodeId) : Bool :=
  !s.settled part || !s.resource || (s.dcs part).all fun d => part.all fun n =>
    (s.member n).exec.cleared || (s.member n).exec.last.all fun x =>
      match (recordOf (s.member d).records n).last with
      | some (o, some y) => o = x.order && y ≠ .lost
      | _ => false

/-- Whether a record says that the resource is active, as far as it decides anything: not if it tells
nothing, as the node is then probed first.

upstream: lib/pengine/unpack.c:process_rsc_state @ Pacemaker-2.1.11 -/
def Status.tellsActive : Status → Bool
  | .running | .starting | .failed | .stuck => true
  | .stopped | .unknown => false

/-- Whether the record of node `n` that the DC `d` decides from is the one that `n` reported as it
joined, and nothing happened there since.

upstream: none (the decision of an expected property) -/
def Cluster.reported (s : Cluster) (d n : NodeId) : Bool :=
  let r := recordOf (s.member d).records n
  (s.member d).ctl.active n && (s.member d).ctl.phase n = .confirmed && (s.member n).exec.unchanged &&
    r.gaveUp.isNone && r.status ≠ .unknown

/-- Whether an event is that the scheduler has the DC `d` start or stop something: a decision for which it
relies on the records. An answer that does nothing, or only probes, is none, also where it does nothing
because a record says wrongly that the resource runs: `recordCurrentB` sees that once the part has settled.

upstream: none (the decision of an expected property) -/
def Event.decides (e : Event) (d : NodeId) : Bool := match e.action with
  | .plan n ps _ => n = d && ps.any (·.task ≠ .other)
  | _ => false

/-- `Expect.expectRecordMatches`, decided for the answer of the scheduler to the DC in the state `s`, if that
starts or stops something: what the record tells of each node that has only just reported is what is so.
Nodes of which it tells nothing are left out, as the answer has them probed.

upstream: none (the decision of an expected property) -/
def recordMatchesB (s : Cluster) (e : Event) : Bool :=
  let ns := List.range s.members.length
  ns.all fun d => !e.decides d || ns.all fun n => !s.reported d n ||
    (recordOf (s.member d).records n).status.tellsActive == (s.member n).exec.active

/-- `Spec.Controld.SilenceFails`, decided for the step in which the time for an action is up: the DC then
takes it for failed, or the transition is over. That the timer runs out in time is assumed.

upstream: none (the decision of a property of the specification) -/
def silenceFailsB (e : Event) (t : Cluster) : Bool := match e.action with
  | .timer n (.action i) _ =>
    let c := (t.member n).ctl
    !(c.dc && c.graph = .running) || c.te.any fun x => x.actions[i]?.any (·.failed)
  | _ => true

/-- Whether a probe has ended on node `n` before an operation that begins there in the step `e` from `s`, if
only in the same step.

upstream: none (the decision of a property of the specification) -/
def probedBefore (s : Cluster) (e : Event) (n : NodeId) : Bool :=
  (s.member n).exec.probed || match e.action with
    | .operationEnds m d | .looseEnds m d _ => m = n && d.order.task = .other
    | _ => false

/-- `Spec.Controld.ProbedFirst`, decided for the operations that begin in a step from `s`: before one that
is no probe, a probe has ended on the node.

upstream: none (the decision of a property of the specification) -/
def probedFirstB (s : Cluster) (e : Event) : Bool :=
  e.began.all fun o => o.task = .other || probedBefore s e o.node

/-- `Spec.Controld.FailedStopHolds`, decided for the starts that the DC orders in a step to `t`: on no other node is
the resource still active after a stop of which the DC gave up the result. (That it stopped there counts as soon as it
is so, though the statement asks that this be known.) One that was fenced is down, so nothing is active there. Fencing
is never disabled in the model. The model's scheduler orders no start after a stop that failed, unless the node
reported to the DC anew.

upstream: none (the decision of a property of the specification) -/
def failedStopHoldsB (e : Event) (t : Cluster) : Bool := e.ordered.all fun o =>
  o.task ≠ .start || (List.range t.members.length).all fun n =>
    n == o.node || !(t.member n).exec.stopFailed

/-- `Expect.expectCheckedAfterErase`, decided for the starts that DCs order in a step to `t`: on every node of
the DC's part whose history had been erased as the scheduler made the transition, an operation that began
after that has ended.

upstream: none (the decision of an expected property) -/
def checkedAfterEraseB (e : Event) (t : Cluster) : Bool := e.ordered.all fun o =>
  o.task ≠ .start || (List.range t.members.length).all fun d =>
    !t.isDc d || (t.member d).ctl.te.all fun x =>
      x.uuid ≠ o.name.controller || x.unsure.all fun n => !(t.partOf d).contains n

/-- `Spec.Controld.ErasedRechecked`, decided for a part: on each node that has been able to since the request,
an operation that began after the erasure has ended, and the CIB of the DC has one that ended. A node on which a
stop failed is to be fenced.

upstream: none (the decision of a property of the specification) -/
def erasedRecheckedB (s : Cluster) (part : List NodeId) : Bool :=
  !s.settled part || !s.resource || (s.dcs part).all fun d => part.all fun n =>
    let x := (s.member n).exec
    let r := recordOf (s.member d).records n
    !x.able || r.status = .stuck || (x.unchecked.isEmpty && r.last.any (·.2.isSome))

/-- `Expect.expectEraseHarmless`, decided for the stops that begin in a step from `s`: none on a node where the
history was erased while the resource ran well, unless another request or a fault came since, or this is one.

upstream: none (the decision of an expected property) -/
def eraseHarmlessB (s : Cluster) (e : Event) : Bool := e.action.disturbs || e.began.all fun o =>
  o.task ≠ .stop || !(s.member o.node).exec.calm

/-- `Expect.expectFailureErased`, decided for a part. The only failure that the model records is that a DC gave
up waiting.

upstream: none (the decision of an expected property) -/
def failureErasedB (s : Cluster) (part : List NodeId) : Bool :=
  !s.settled part || !s.resource || (s.dcs part).all fun d => part.all fun n =>
    (s.member n).exec.forgiven.all fun f => (recordOf (s.member d).records n).gaveUp ≠ some f

/-- Whether the controller of `n` runs and knows the node `p`.

upstream: include/crm/cluster.h:crm_node_t @ Pacemaker-2.1.11 (in its cache) -/
def Cluster.knows (s : Cluster) (n p : NodeId) : Bool :=
  s.running n && (s.member n).ctl.knows p

/-- `Spec.Controld.StandbyEmpty`, decided for a part: on a node that is in standby by the CIB of the DC, the
record there tells of no resource that is active, unless a stop failed, so that the node is to be fenced.

upstream: none (the decision of a property of the specification) -/
def standbyEmptyB (s : Cluster) (part : List NodeId) : Bool :=
  !s.settled part || !s.resource || (s.dcs part).all fun d => part.all fun n =>
    let status := (recordOf (s.member d).records n).status
    !(s.member d).standby.contains n || status = .stuck || !status.tellsActive

/-- `Expect.expectStandbyEmpty`, decided for a part: the resource is not active on a node that a client had put in
standby, unless a stop of it failed there.

upstream: none (the decision of an expected property) -/
def standbyAskedB (s : Cluster) (part : List NodeId) : Bool :=
  !s.settled part || !s.resource || part.all fun n =>
    !s.asked.contains n || !(s.member n).exec.active || (s.member n).exec.stopFailed

/-- `Expect.expectNoStartInStandby`, decided for the starts that DCs order in a step to `t`: none on a node that a
client had put in standby as the scheduler made the transition. It always holds in the model: such a request is in
every CIB (`Cluster.asked`), so also in the one that the scheduler, which starts nothing there, was given.

upstream: none (the decision of an expected property) -/
def noStartInStandbyB (e : Event) (t : Cluster) : Bool := e.ordered.all fun o =>
  o.task ≠ .start || (List.range t.members.length).all fun d =>
    !t.isDc d || (t.member d).ctl.te.all fun x =>
      x.uuid ≠ o.name.controller || !x.standby.contains o.node

/-- Whether an order is a start that the DC `d` has made, in the state `t` to which the step leads.

upstream: none (where the properties of fencing are asked) -/
def Cluster.startOf (t : Cluster) (d : NodeId) (o : Order) : Bool :=
  o.task = .start && t.isDc d && (t.member d).ctl.te.any (·.uuid = o.name.controller)

/-- `Spec.Controld.FencedFirst`, decided for the starts that DCs order in a step to `t`: of every node that had to be
fenced as the scheduler made the transition, as far as the DC knew, somebody in its part was told since that it was
fenced. A DC that has yet to hear of any change of the membership counts as knowing of no lost node
(`Cluster.hasLost`), so some violations are not seen. And one is found where there is none if a node that had booted
alone first saw another that is parted from it again before its controller has joined: that one is neither failed nor
unseen then, but still counts. That a DC decides on no start without quorum is so in every state, as the scheduler is
ours.

upstream: none (the decision of a property of the specification) -/
def fencedFirstB (e : Event) (t : Cluster) : Bool := e.ordered.all fun o =>
  (List.range t.members.length).all fun d =>
    !t.startOf d o || (t.member d).ctl.te.all (·.unfenced.isEmpty)

/-- Whether the resource may run on the node `n`, for all that the part of the DC `d` can know: a start is under way
there or it runs there, which `n` itself knows; or `n` was lost, which the DC has seen, and not fenced since. Left out
are a node whose history a client had erased, all lost nodes while the DC has yet to hear of any change of the
membership, and a start that the DC gave up waiting for and that never began, which the statement counts.

upstream: none (the decision of an expected property) -/
def Cluster.mayRun (t : Cluster) (d n : NodeId) : Bool :=
  let x := (t.member n).exec
  ((t.partOf d).contains n && !x.cleared && (x.active || (x.queue ++ x.loose).any (·.task = .start))) ||
    t.hasLost d n

/-- `Expect.expectFencedBeforeStart`, decided for the starts that DCs order in a step to `t`, where nodes are fenced.

upstream: none (the decision of an expected property) -/
def fencedBeforeStartB (e : Event) (t : Cluster) : Bool := t.fences.isNone || e.ordered.all fun o =>
  let ns := List.range t.members.length
  ns.all fun d => !t.startOf d o || ns.all fun n => n = o.node || !t.mayRun d n

/-- `Expect.expectFencingReal`, decided for the nodes that a DC records as fenced in a step from `s` to `t`: none that
gave the DC a reason to fence it while it was up, and was neither off nor let in again since. It counts when the
reason arose, not when the DC hears of it.

upstream: none (the decision of an expected property) -/
def fencingRealB (s : Cluster) (e : Event) (t : Cluster) : Bool := e.fenced.all fun (d, p) =>
  !t.isDc d || !(s.member d).watch.alive.contains p

/-- Whether the node `p` is up and well, as the DC `d` of its part has it: it has let the node in, which was not lost
since, and no stop has failed there.

upstream: none (the decision of an expected property) -/
def Cluster.isWell (s : Cluster) (d p : NodeId) : Bool :=
  s.isDc d && (s.partOf d).contains p && s.running p && (s.member d).ctl.phase p = .confirmed &&
    !(s.member d).watch.lost.contains p && !(s.member p).exec.stopFailed &&
      (recordOf (s.member d).records p).status ≠ .stuck

/-- The requests that end as the fence device turns off the node of the request number `i`.

upstream: none (access to the requests) -/
def Cluster.requestsOf (s : Cluster) (i : Nat) (p : NodeId) : List Fencing :=
  let executor := s.fencings[i]?.map (·.executor)
  (s.fencings.zipIdx.filter fun (f, j) =>
    j = i || (f.merged && f.target = p && f.ended.isNone && some f.executor = executor)).map (·.1)

/-- The nodes in the part of the one whose fencer carries out the request number `i` that have let that one in, if they
are the DC, and have not lost it since.

upstream: none (access to the requests) -/
def Cluster.withFencer (s : Cluster) (i : Nat) : List NodeId :=
  ((s.fencings[i]?).map fun f => (s.partOf f.executor).filter fun d =>
    (s.member d).ctl.phase f.executor = .confirmed && !(s.member d).watch.lost.contains f.executor).getD []

/-- `Expect.expectFencedForCause`, decided for the step from `s` in which a fence device turns a node off. Whether
that is well is asked of a DC that has let in both the node and the one that fences it: of two that were parted, each
may fence the other until they have joined again.

upstream: none (the decision of an expected property) -/
def fencedForCauseB (s : Cluster) (e : Event) : Bool := match e.action with
  | .fenceOff i p _ => (s.requestsOf i p).any (·.order.isNone) ||
      (s.withFencer i).all fun d => !s.isWell d p
  | _ => true

/-- `Expect.expectFencedOnce`, decided for the step from `s` in which a fence device turns a node off.

A request counts as made by one that knew of the last
fencing if anybody in its part had been told of it, and the reason that a node gave is taken for new as it arises, as is
a client's request, also if it came while the node was off.

upstream: none (the decision of an expected property) -/
def fencedOnceB (s : Cluster) (e : Event) : Bool := match e.action with
  | .fenceOff i p _ => !(s.member p).watch.rested || (s.requestsOf i p).any (·.order.isNone) ||
      (s.requestsOf i p).all (!·.knew)
  | _ => true

/-- Whether the node `p` is back, for the DC `d`, as that acts on the news that it was fenced: it was let in since it
booted, be it by an earlier DC, and has stayed in the part with its controller running.

upstream: none (the decision of an expected property) -/
def Cluster.isBack (s : Cluster) (d p : NodeId) : Bool :=
  (s.partOf d).contains p && s.running p && (s.member p).exec.joined.isSome &&
    !(s.member d).watch.lost.contains p

/-- `Expect.expectLateNewsHarmless`, decided for the nodes that a DC records as fenced in a step from `s` to `t`.

upstream: none (the decision of an expected property) -/
def lateNewsHarmlessB (s : Cluster) (e : Event) (t : Cluster) : Bool := e.fenced.all fun (d, p) =>
  let joined (s : Cluster) : Bool := (s.member d).states[p]?.join.any (·.joined)
  !t.isDc d || !s.isBack d p ||
    (((s.member d).ctl.phase p ≠ .confirmed || (t.member d).ctl.phase p = .confirmed) && (!joined s || joined t) &&
      decide (recordOf (t.member d).records p = recordOf (s.member d).records p))

/-- `Spec.Controld.RemovedGone`, decided for a step to `t`: as the client is told that the removal succeeded, the
CIB of its node has the node no more.

upstream: none (the decision of a property of the specification) -/
def removedConfiguredB (e : Event) (t : Cluster) : Bool := match e.action, t.removal with
  | .purge n _, some r => !(t.member n).nodes.contains r.node
  | _, _ => true

/-- `Spec.Controld.RemovedGone`, decided for a state: once the client was told and all messages about it have been
handled, no controller that the request reached knows the node.

upstream: none (the decision of a property of the specification) -/
def removedCachedB (s : Cluster) : Bool := s.removal.all fun r =>
  !r.told || s.forgetting || r.reach.all fun n => !s.knows n r.node

/-- `Expect.expectRemovedStaysOut`, decided for a part, once no nodes are parted any more: until then a node may
not have been reached, and the faults are not over.

upstream: none (the decision of an expected property) -/
def removedOutB (s : Cluster) (part : List NodeId) : Bool :=
  !s.settled part || s.parts.length ≠ 1 || s.removal.all fun r =>
  !r.told || part.all fun n => !s.knows n r.node && !(s.member n).nodes.contains r.node

/-- Whether a transition runs in the state.

upstream: none (where `transitionEndsB` is asked) -/
def Cluster.inTransition (s : Cluster) : Bool :=
  s.members.any fun m => !m.ctl.exited && m.ctl.graph = .running

/-- The state that the fair run from `s` reaches as no transition runs any more, or after `fuel` steps.

upstream: none (a run of the model, for the properties) -/
def fairUntilOver (answersFirst : Bool) : Nat → Cluster → Cluster
  | 0, s => s
  | fuel + 1, s => if !s.inTransition then s else
    match fairStep answersFirst s (fuel / 100 % 2 = 0) with
    | some t => fairUntilOver answersFirst fuel t
    | none => s

/-- Something of `Expect.expectTransitionEnds`: in two fair runs from `s` without a further fault, the
transition that runs ends. As `settlesB`, it says nothing of the other fair runs.

upstream: none (the decision of an expected property) -/
def transitionEndsB (s : Cluster) : Bool :=
  [false, true].all fun a => !(fairUntilOver a (settleFuel s) s).inTransition

/-- The properties of the transitions and the resource. Without a resource, none applies.

upstream: none (the properties of the exploration) -/
def resourceProperties : List (Explore.Property Cluster Event) :=
  let ofStep (name : String) (p : Cluster → Event → Cluster → Bool)
      (applies : Cluster → Event → Cluster → Bool) : Explore.Property Cluster Event :=
    { name, step := p, applies := fun _ => false, stepApplies := applies }
  let settled (s : Cluster) : Bool := s.resource && s.parts.any s.settled
  let running (s : Cluster) : Bool := s.resource && s.inTransition
  let unsure (s : Cluster) : Bool := s.members.any fun m => m.ctl.te.any (!·.unsure.isEmpty)
  [ofStep "expect-orders-current" (fun s e _ => ordersCurrentB s e) fun _ e _ => !e.began.isEmpty,
   { name := "expect-not-active-twice", state := notActiveTwiceB, applies := (·.resource) },
   ofStep "expect-result-own" (fun _ e _ => resultOwnB e) fun _ e _ => !e.counted.isEmpty,
   { name := "expect-record-current", state := fun s => s.parts.all (recordCurrentB s), applies := settled },
   { name := "history-tells-last", state := fun s => s.parts.all (historyTellsLastB s), applies := settled },
   ofStep "expect-record-matches" (fun s e _ => recordMatchesB s e) fun s e _ =>
     let ns := List.range s.members.length
     ns.any fun d => e.decides d && ns.any (s.reported d),
   { name := "expect-transition-ends", applies := fun s => running s && s.atRest,
     state := fun s => !(running s && s.atRest) || transitionEndsB s,
     step := fun _ e t => !(running t && e.action.disturbs) || transitionEndsB t,
     stepApplies := fun _ e t => running t && e.action.disturbs },
   ofStep "silence-fails" (fun _ e t => silenceFailsB e t) fun _ e _ =>
     e.action matches .timer _ (.action _) _,
   ofStep "probed-first" (fun s e _ => probedFirstB s e) fun _ e _ => e.began.any (·.task ≠ .other),
   -- Also where the scheduler answers after a stop that failed: it could order a start.
   ofStep "failed-stop-holds" (fun _ e t => failedStopHoldsB e t) fun _ e t =>
     (e.action matches .plan .. || e.ordered.any (·.task = .start)) && t.members.any (·.exec.stopFailed),
   ofStep "expect-checked-after-erase" (fun _ e t => checkedAfterEraseB e t) fun s e t =>
     e.ordered.any (·.task = .start) && (unsure s || unsure t),
   { name := "erased-rechecked", state := fun s => s.parts.all (erasedRecheckedB s),
     applies := fun s => settled s && s.members.any (·.exec.able) },
   ofStep "expect-erase-harmless" (fun s e _ => eraseHarmlessB s e) fun s e _ =>
     s.members.any (·.exec.calm) && !e.action.disturbs,
   { name := "expect-failure-erased", state := fun s => s.parts.all (failureErasedB s),
     applies := fun s => settled s && s.members.any (·.exec.forgiven.isSome) },
   { name := "standby-empty", state := fun s => s.parts.all (standbyEmptyB s),
     applies := fun s => settled s && s.members.any (!·.standby.isEmpty) },
   { name := "expect-standby-empty", state := fun s => s.parts.all (standbyAskedB s),
     applies := fun s => settled s && !s.asked.isEmpty },
   ofStep "expect-no-start-in-standby" (fun _ e t => noStartInStandbyB e t) fun s e _ =>
     e.ordered.any (·.task = .start) && !s.asked.isEmpty] ++
  -- Where nodes are fenced; for a start, if the DC had a node to be fenced or that was fenced.
  let start (s : Cluster) (e : Event) : Bool := s.fences.isSome && e.ordered.any (·.task = .start)
  let recorded (e : Event) (t : Cluster) : Bool := e.fenced.any fun (d, _) => t.isDc d
  [ofStep "fenced-first" (fun _ e t => fencedFirstB e t) fun s e _ => start s e,
   ofStep "expect-fenced-before-start" (fun _ e t => fencedBeforeStartB e t) fun s e _ => start s e,
   ofStep "expect-fencing-real" fencingRealB fun _ e t => recorded e t,
   ofStep "expect-fenced-for-cause" (fun s e _ => fencedForCauseB s e) fun _ e _ => e.action matches .fenceOff ..,
   ofStep "expect-fenced-once" (fun s e _ => fencedOnceB s e) fun s e _ =>
     match e.action with | .fenceOff _ p _ => (s.member p).watch.rested | _ => false,
   ofStep "expect-late-news-harmless" lateNewsHarmlessB fun s e t => e.fenced.any fun (d, p) => t.isDc d && s.isBack d p]

/-- The properties of the controllers for their explorations.

upstream: none (the properties of the exploration) -/
def properties : List (Explore.Property Cluster Event) :=
  let ofPart (name : String) (p : Cluster → List NodeId → Bool) : Explore.Property Cluster Event :=
    { name, state := fun s => s.parts.all (p s), applies := fun s => s.parts.any s.settled }
  [ofPart "one-dc" oneDcB, ofPart "dc-recorded" dcRecordedB,
   ofPart "longest-running" longestRunningB, ofPart "expect-one-dc" expectOneDcB,
   ofPart "all-counted" allCountedB,
   { name := "settles", state := fun s => !s.atRest || settlesB s, applies := Cluster.atRest,
     step := fun _ e t => !e.action.disturbs || settlesB t,
     stepApplies := fun _ e _ => e.action.disturbs },
   { name := "graph-present", step := fun _ e _ => !e.undefined, applies := fun _ => false,
     stepApplies := fun _ _ _ => true },
   { name := "in-fuel", step := fun _ e _ => !e.outOfFuel, applies := fun _ => false,
     stepApplies := fun _ _ _ => true }] ++ resourceProperties ++
  [{ name := "removed-gone", state := removedCachedB, step := fun _ e t => removedConfiguredB e t,
     applies := fun s => s.removal.any (·.told) && !s.forgetting,
     stepApplies := fun _ e _ => e.action matches .purge .. },
   { name := "expect-removed-stays-out", state := fun s => s.parts.all (removedOutB s),
     applies := fun s => s.removal.any (·.told) && s.parts.length = 1 && s.parts.any s.settled }]

end PcmkVerif.Model.Controld
