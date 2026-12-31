-- SPDX-License-Identifier: GPL-2.0-or-later
import PcmkVerif.Model.Controld.Cluster

/-!
# The controllers: properties to explore

The statements of `PcmkVerif.Spec.Controld` and those of `PcmkVerif.Model.Controld.Expect` that are
about a cluster, decided on the states of `PcmkVerif.Model.Controld.Cluster` for the explorer.
`PcmkVerif.Proofs.ControldCluster` shows that each, where it holds, establishes the statement, but for
`settles`, which establishes less: it follows two fair runs from a state, not all of them, and is
asked after every fault and where only timers are left. (`expectRecordMatches` is about the records
of resources, which the model leaves out.)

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
  let work := up.flatMap fun n => (s.member n).work n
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
    if late then (gen s k).getLast? else (gen s k).head?).map fun (_, t) => t.tidied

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

/-- Whether an event is a fault, comes from a client, or is within a budget: what
`Expect.Aftermath` has an end.

upstream: none (the events of the transition system) -/
def Move.disturbs : Move → Bool
  | .partition .. | .merge .. | .crash _ | .boot .. | .kill _ | .change _ | .tick _
  | .recalculate _ | .restartScheduler _ => true
  | .plan _ _ moved => moved
  | .timer _ _ early => early
  | .graphEnds _ again => again
  | .record _ ok => !ok
  | .sync _ _ result => result ≠ .ok
  | _ => false

/-- Whether nothing is left to do in any part but by timers.

upstream: none (where `settlesB` is asked) -/
def Cluster.atRest (s : Cluster) : Bool := s.parts.all s.quiet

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
     stepApplies := fun _ _ _ => true }]

end PcmkVerif.Model.Controld
