-- SPDX-License-Identifier: GPL-2.0-or-later
import PcmkVerif.Model.Cib.Cluster
import PcmkVerif.Model.Controld.Node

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

**The CIB** is only its version and the DC that it names (`dc-uuid`). What a DC writes reaches the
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

**The transitions** of the DC start as the scheduler answers and may end at any time; that something
has the scheduler run again is within a budget (`Budget.transitions`).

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
* `changes`: how often a client changes the CIB of a part.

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
  deriving BEq, Hashable, Repr, DecidableEq

/-- The bounds of an exploration: the number of nodes, whether it begins before any controller was
started (`cold`) or in a cluster that has settled, whether a change of the membership comes to a
controller right after that of the process group (`jointViews`) or on its own, and the budgets.

upstream: none (the bounds of coverage/README.md) -/
structure Bounds where
  nodes : Nat := 2
  cold : Bool := false
  jointViews : Bool := false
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

/-- A node with its controller.

* `ctl`: the controller; `ctl.exited` also before it is started first;
* `joined`: it is in the process group, which a controller that is gone leaves a moment later;
* `inbox`, `views`, `outbox`: what it has yet to process, and to send;
* `version`, `dcUuid`: the version of the node's CIB, and the DC that this names;
* `rank`: its place in the order in which the running controllers were started, from 1; 0 if it is
  gone;
* `cpu`: the processor time that it used.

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
  deriving BEq, Hashable, Repr, DecidableEq

/-- The global state: the nodes by index, the parts of the membership (each sorted, and sorted by
their least node; a node that is down is in none), the membership that each part has (`rings`, by
node), the number of the latest one, `Bounds.jointViews`, whether the runs are loose (see above), and
the budgets left.

upstream: none (the global state of the transition system) -/
structure Cluster where
  members : List Member
  parts : List (List NodeId)
  rings : List Nat
  ring : Nat := 1
  jointViews : Bool := false
  loose : Bool := false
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
  deriving BEq, Hashable, Repr, DecidableEq

/-- An event with what the exploration is to see of its step: whether the last loss of the node was
recent, where that made a difference; the nodes that missed the latest messages of those they parted
from, and how many; and whether the controller read a graph that is not there, or did not finish. In a
loose run, also the lines that the node logs (`notes`).

upstream: none (the events of the transition system) -/
structure Event where
  action : Move
  lossRecent : Bool := false
  dropped : List (NodeId × Nat) := []
  undefined : Bool := false
  outOfFuel : Bool := false
  notes : List Note := []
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

/-- Whether a part has quorum: more than half of the nodes.

upstream: none (corosync's quorum, assumed correct) -/
def Cluster.quorate (s : Cluster) (part : List NodeId) : Bool := s.members.length < 2 * part.length

/-- The nodes of `part` get a new membership, numbered anew.

upstream: none (corosync's membership, assumed correct) -/
def Cluster.newRing (s : Cluster) (part : List NodeId) : Cluster :=
  let seq := s.ring + 1
  let v : View := { seq, members := part, quorum := s.quorate part }
  let s := { s with ring := seq, rings := part.foldl (fun r n => r.set n seq) s.rings }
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
    { m with ctl := { st.n with notes := [] }, outbox := m.outbox ++ sends }
  let s := if st.out.contains .writeDc then
    s.modifyAll (s.partOf n) ({ · with dcUuid := some n }) else s
  if s.loose then s else s.order n

/-- The transitions of a step `f` of the controller of `n` in `s`, after which the state is changed
by `g`: one for each answer to whether its last loss is recent, where that matters.

upstream: none (the transition relation of the model) -/
def Cluster.steps (s : Cluster) (n : NodeId) (a : Move) (f : Reading → Node → Step)
    (g : Cluster → Cluster := id) : List (Event × Cluster) :=
  let m := s.member n
  let one (recent : Bool) : Event × Cluster :=
    let st := f { cpu := m.cpu, lossRecent := recent } m.ctl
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
would follow them in the total order and is kept.

upstream: none (corosync's delivery at a membership change) -/
def droppable (src : List NodeId) (inbox : List Delivery) : Nat :=
  inbox.foldl (fun k d => match d with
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
  let k := (group.map fun n => droppable src (s.member n).inbox).min?.getD 0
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
           joined := false, inbox := [], views := [], outbox := [], rank := 0, cpu := 0 }

/-! ## What is left to do -/

/-- Whether the controller of `n` has something to do that needs no timer, no fault and no client.

upstream: none (the model's notion of a node at rest) -/
def Member.busy (m : Member) : Bool :=
  if m.ctl.exited then m.joined || !m.ctl.staysDown
  else !m.inbox.isEmpty || !m.views.isEmpty || !m.outbox.isEmpty || m.ctl.state = .starting ||
    m.ctl.query.isSome || !m.ctl.syncs.isEmpty || m.ctl.records ≠ 0 || m.ctl.graph = .running ||
    (m.ctl.dc && m.ctl.state = .policyEngine) ||
    -- In a loose run: it has not joined the process group yet, or the state machine is to run or stopped.
    (m.ctl.deferred && (!m.joined || m.ctl.woken || !m.ctl.queue.isEmpty || !m.ctl.acts.isEmpty))

/-- Whether nothing is left to do in a part but by a timer, a fault or a client.

upstream: none (the model's notion of a part at rest) -/
def Cluster.quiet (s : Cluster) (part : List NodeId) : Bool := part.all fun n => !(s.member n).busy

/-- The timers, the shortest first by their defaults: 20 seconds, 2, 3 and 30 minutes.

upstream: lib/common/options.c:cluster_options @ Pacemaker-2.1.11 -/
def timers : List Timer := [.dc, .election, .integration, .finalization]

/-- The timers of `n` that run.

upstream: none (access to the timers) -/
def Member.timers (m : Member) : List Timer :=
  if m.ctl.exited then [] else Controld.timers.filter m.ctl.runs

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
  if m.joined && !m.outbox.isEmpty then [.order n]
  else if m.ctl.exited then when m.joined (.leave n) ++ when (!m.joined && !m.ctl.staysDown) (.spawn n)
  else
    when (!m.inbox.isEmpty) (.deliver n) ++ when (!m.views.isEmpty) (.view n) ++
    -- It starts when it knows the membership (`R_MEMBERSHIP`, `R_PEER_DATA`).
    when (m.ctl.state = .starting && m.ctl.peerSeq ≠ 0) (.start n) ++
    when m.ctl.query.isSome (.query n) ++
    (List.range m.ctl.syncs.length).map (.sync n · none) ++
    when (m.ctl.records ≠ 0) (.record n true) ++
    when (m.ctl.dc && m.ctl.state = .policyEngine) (.graphStarts n) ++
    when (m.ctl.graph = .running) (.graphEnds n false)

/-- The kinds of events that are enabled in `s`.

upstream: none (the transition relation of the model) -/
def kinds (s : Cluster) : List Kind :=
  let ids := List.range s.members.length
  let b := s.budget
  let up := s.parts.flatten
  let run := up.filter s.running
  let free := run.filter fun n => (s.member n).outbox.isEmpty
  let dcs := free.filter fun n => (s.member n).ctl.dc
  let within (k : Nat) (l : List Kind) : List Kind := if k = 0 then [] else l
  up.flatMap (fun n => (s.member n).work n) ++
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
    | .running => [.graphEnds n true]
    | .done => [.recalculate n]
    | .gone => []) ++
  within b.cpuTicks (run.map .tick) ++
  within b.changes (s.parts.map .change) ++
  within b.daemonCrash (run.map .kill) ++
  within b.crashReboot (up.map .crash) ++
  (ids.filter (!up.contains ·)).flatMap (fun n => .boot n [] :: s.parts.map (.boot n)) ++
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

/-- The transitions of one kind of event from `s`.

upstream: none (the transition relation of the model) -/
def gen (s : Cluster) : Kind → List (Event × Cluster)
  | .deliver n => match (s.member n).inbox with
    | [] => []
    | d :: rest =>
      (s.modify n ({ · with inbox := rest })).steps n (.deliver n d) fun r c => match d with
        | .msg src m _ => deliver r src m c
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
    s.steps n (.timer n t early) (timer · t)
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
        s.modifyAll (s.partOf n) fun m =>
          if Cib.compareVersions host.version m.version == .lt then m
          else { m with version := host.version, dcUuid := host.dcUuid } else s
      s.steps n (.sync n i result) (syncDone · i result)
  | .record n ok =>
    let s := if ok then s else
      { s with budget := { s.budget with cibFailures := s.budget.cibFailures - 1 } }
    s.steps n (.record n ok) (recordDone · ok)
  | .start n => s.steps n (.start n) started
  | .graphStarts n => s.steps n (.graphStarts n) fun r c =>
      if s.loose then atOnce (answered r) c else { n := graphStarts c }
  | .graphEnds n again =>
    let s := if again then
      { s with budget := { s.budget with transitions := s.budget.transitions - 1 } } else s
    s.steps n (.graphEnds n again) (graphEnds · again)
  | .recalculate n =>
    let s := { s with budget := { s.budget with transitions := s.budget.transitions - 1 } }
    s.steps n (.recalculate n) fun r => atOnce (recalculate r)
  | .tick n =>
    [({ action := .tick n },
      { s.modify n fun m => { m with cpu := m.cpu + 1 } with
        budget := { s.budget with cpuTicks := s.budget.cpuTicks - 1 } })]
  | .change p =>
    let epoch := 1 + (s.members.map (·.version.epoch)).foldl max 0
    [({ action := .change p },
      { s.modifyAll p ({ · with version := ⟨0, epoch, 0⟩ }) with
        budget := { s.budget with changes := s.budget.changes - 1 } })]
  | .leave n =>
    let rest := (s.partOf n).erase n
    [({ action := .leave n }, ((s.lose rest [n]).modify n Member.gone).normRanks)]
  | .spawn n =>
    let part := s.partOf n
    let members := sortNodes (n :: s.group part)
    let view : View := { seq := s.rings.getD n 0, members := part, quorum := s.quorate part }
    let s := s.modify n fun m =>
      -- As it connects, it takes itself to be online (`pcmk__cpg_connect`).
      { m with ctl := { m.ctl with exited := false, acts := if s.loose then [.start] else [] }.setPeer n
                 ({ · with known := true, online := true }), joined := !s.loose,
               views := if s.jointViews then [] else [view],
               rank := 1 + (s.members.map (·.rank)).foldl max 0 }
    let s := if s.loose then s else s.enqueue members (.group [] members)
    [({ action := .spawn n, notes := if s.loose then [{ kind := "start" }] else [] },
      (if s.jointViews then s.enqueue [n] (.view view) else s).normRanks)]
  | .kill n =>
    let s := { s with budget := { s.budget with daemonCrash := s.budget.daemonCrash - 1 } }
    [({ action := .kill n }, s.modify n fun m => { m with ctl := { m.ctl with exited := true } })]
  | .crash n =>
    let rest := (s.partOf n).erase n
    (s.cuts rest [n]).map fun (t, dropped) =>
      let t := t.lose rest [n]
      let t := t.modify n fun m =>
        let m := m.gone
        { m with ctl := { m.ctl with staysDown := false } }
      let t := { t with parts := normParts (t.parts.map fun p => List.erase p n),
                        budget := { t.budget with crashReboot := t.budget.crashReboot - 1 } }
      ({ action := .crash n, dropped },
        (if rest.isEmpty then t else t.newRing rest).normRanks)
  | .boot n part =>
    let joined := insertNode n part
    let s := { s with parts := normParts (s.parts.erase part ++ [joined]) }
    [({ action := .boot n part }, s.newRing joined)]
  | .partition part g =>
    let h := part.filter (!g.contains ·)
    (s.cuts g h).flatMap fun (t, d) => (t.cuts h g).map fun (t, d') =>
      let t := { t with parts := normParts (t.parts.erase part ++ [g, h]),
                        budget := { t.budget with partition := t.budget.partition - 1 } }
      ({ action := .partition part g, dropped := d ++ d' },
        (((t.lose g h).lose h g).newRing h).newRing g)
  | .merge a b =>
    let joined := sortNodes (a ++ b)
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

/-- Every event enabled in `s`, with the state it leads to.

upstream: none (the transition relation of the model) -/
def next (s : Cluster) : List (Event × Cluster) := (kinds s).flatMap (gen s)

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

/-- The initial states: every node is up, in one part. With `cold`, no controller was started yet;
else the cluster has settled, with any node as the DC, and the others started after it in the order
of their names.

upstream: none (the model's initial states) -/
def initial (b : Bounds) : List Cluster :=
  let ids := List.range b.nodes
  let state (members : List Member) : Cluster :=
    { members, parts := if ids.isEmpty then [] else [ids], rings := ids.map fun _ => 1,
      jointViews := b.jointViews, budget := b.budget }
  (cpuOrders b.nodes).flatMap fun cpus =>
    let cpu n := cpus.getD n 0
    if b.cold then [state (ids.map fun n => { Member.idle n b.nodes with cpu := cpu n })]
    else ids.map fun d => state (ids.map fun n => settledMember b.nodes d n (cpu n))

/-- The transition system of a cluster of controllers within `b`.

upstream: none (the transition system of the model) -/
def system (b : Bounds) : Explore.System Cluster Event where
  init := initial b
  next := next

end PcmkVerif.Model.Controld
