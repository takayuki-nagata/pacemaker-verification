-- SPDX-License-Identifier: GPL-2.0-or-later
import PcmkVerif.Model.Attrd.Node
import PcmkVerif.Model.Explore
import PcmkVerif.Spec.Attrd

/-!
# The attribute manager: the cluster

The global state of a cluster of attribute managers and its events, as a transition system
for `PcmkVerif.Model.Explore`. One event is one step of one node (processing its next
delivery, a client's request, a timer) or of the environment (a fault).

**Delivery.** corosync is assumed to agree on the membership and to deliver the messages
within one membership in one order (`Spec.Attrd.DeliveryAgreed`). The model realizes this by
construction: a node in the cluster belongs to one part (`State.parts`). What a node sends
waits in its outbox until corosync puts it in the total order (`order`, a step of its own:
CPG orders a message when the token reaches the sender, so a message sent later by another
node may come first); then a broadcast is appended in one step to the inbox of every node of
the sender's part at that time (the sender included, as CPG delivers a node's own
messages), and a message to one node only reaches it if it is in that part. A membership
change is appended to the inboxes in the same way, so that it is ordered with the messages.
Delay is the interleaving itself: a node orders its messages and processes its inbox
whenever it takes a step.

When the membership splits (`partition`, `hang`, `crash`), the nodes that stay together may
miss the last broadcasts that the nodes they part from sent before the split, as long as none
of them has processed those messages, and none follows a pending change of membership or a
pending message sent to one of them only: for each group, any number of the latest such
broadcasts, up to the number all its nodes may miss (`droppable`), is dropped from the inbox
of every node of the group alike (`Event.dropped`). Each group still delivers a prefix of one
common sequence (`Spec.Attrd.DeliveryAgreed`).

**Election.** The messages of the election of the writer (`lib/cluster/election.c`) are
messages like the others (`Msg.vote`, `Msg.noVote`), and a node counts them as it processes
them (`handleElectionOp`). Which of two candidates beats the other is a choice of the step
that counts the vote (`Event.choice`, see `Ctx`), so the model has the runs of every
comparison, and more. An election in which a vote stays away ends with its timeout (120 s):
in the model (`electionTimeout`), only when the running nodes have nothing left to process
or to order and no node is starting or failed, which assumes that they need less time than
that. Left
out: a timeout just after a message was sent that is still under way (the states this leads
to are mostly those of taking the timeout first, but a trace of such a run is rejected).

**Membership.** What the attribute manager sees as membership is its process group: a
peer is lost when its attribute manager leaves the group, whether its node failed or only
the process, and joins when a new process joins (see `Delivery`).

**Faults** (`coverage/faults.json`), each within its budget: a node crashes (`crash`) or its
attribute manager does (`daemonCrash`), and the attribute manager later starts again
(`boot`, after a reboot or pacemakerd's respawn): either way it loses its state and leaves
the group, and it joins one of the parts, or none, with nothing but the notices of the
members it joins. It connects and starts in two later steps (`connect`, `start`): the
direct message to itself that `connect` sends and the broadcast of `start` may come after
the members' answers to its joining, and until it starts it processes nothing. Joining any
part over-approximates: after a crash of its attribute manager alone, its node is still in
corosync, and it can only join the part of its node. Left out: a node that hangs while its
attribute manager starts or has failed. A node hangs and resumes (`hang`, `resume`: while hung it takes no
step and leaves the membership; it resumes alone, with what it had not processed still in
its inbox, and learns that the others are lost only from its inbox), a part splits
(`partition`), parts merge (`merge`, always possible). A step with undefined behaviour
(finding F-0002) is taken to crash the attribute manager, outside the budget: it loses its
state at once and takes no further step, but its process stays in the group until it exits
in a later step (`exit`), as the process lives on for a while (to write a sanitizer's report,
say; the model does not bound how long): meanwhile a node that starts may see it join, and
then leave.

**Clients** send updates to running nodes (`update`): set or delete one attribute for one
node, waiting for nothing, the local or the cluster sync point; with a write delay for the
attribute as well (`updateBoth`); or change only its write delay (`updateDelay`, which sets
no value). A client gets its answer and closes its connection in the same step; a client
whose node crashes gets no answer. A client that waits may also give up and close its connection
(`giveUp`, within its own budget; `attrd_updater` does so some 6 seconds after its request).

**Write delays** matter to the model only because a changed delay, or a changed value whose
delay is over, makes a node that knows no writer start an election. The end of a delay is a
step (`dampen`) where it does; it may come at any time, as no other timer bounds it.

The initial state is a settled cluster whose nodes have exchanged their protocol versions,
with node 0 the writer (any other node would do: the nodes are symmetric). Trace validation
starts instead from every node down (`initialDown`).
-/

namespace PcmkVerif.Model.Attrd

/-- A client's request, as the clients issued them (a ghost record: the daemons do not keep
it): its number (from 1), the node it was sent to, what it sets, and what it waits for.

upstream: none (the model's record of the clients' requests) -/
structure Request where
  id : Nat
  origin : NodeId
  attr : AttrId
  host : NodeId
  value : Option Val
  wait : Option SyncPoint
  /-- A request that changes only the write delay (`attrd_updater -Y`): it sets no value,
  and the specification's guarantees do not concern it. -/
  delay : Bool := false
  /-- For `--wait=cluster`, the nodes stable since the request
  (`Spec.Attrd.WaitClusterStable`): members of the part of `origin` whose attribute manager
  ran throughout without restarting, kept up to date while the client waits. -/
  stable : List NodeId := []
  deriving BEq, Hashable, Repr

/-- The bounds of an exploration: the number of nodes and of attributes that clients set,
and how many client requests and faults of each kind may happen.

upstream: none (the bounds of coverage/README.md) -/
structure Bounds where
  nodes : Nat := 3
  attrs : Nat := 1
  clientOps : Nat := 2
  /-- Requests that change only the write delay, besides `clientOps`; none without `delays`. -/
  delayOps : Nat := 0
  /-- The write delays, in seconds, that clients may set (with a value, within `clientOps`,
  or without, within `delayOps`). -/
  delays : List Nat := []
  crashReboot : Nat := 0
  hang : Nat := 0
  partition : Nat := 0
  daemonCrash : Nat := 0
  /-- Waiting clients that close their connections without an answer. -/
  giveUps : Nat := 0
  /-- The values a client may set. Empty (as in explorations): each request sets its own
  number, so that the values of different requests differ. Trace validation gives the
  strings of the trace instead, numbered, as Pacemaker takes equal strings for the same
  value. -/
  values : List Val := []
  deriving BEq, Repr

/-- The hash of the budgets left in a state: of the numbers that steps count down, without what no
step changes.

upstream: none (for the sets of states of the searches) -/
def Bounds.hashLeft (b : Bounds) : UInt64 :=
  mixHash (hash b.clientOps) <| mixHash (hash b.delayOps) <| mixHash (hash b.crashReboot) <|
    mixHash (hash b.hang) <| mixHash (hash b.partition) <|
    mixHash (hash b.daemonCrash) (hash b.giveUps)

instance : Hashable Bounds := ⟨Bounds.hashLeft⟩

/-- The global state: every node (by index), the parts of the membership (each sorted, and
sorted by their least node; a hung or down node is in none), each node's view of the
membership as corosync last delivered it, the requests so far, whether undefined behaviour
happened, and the budgets left.

upstream: none (the global state of the transition system) -/
structure State where
  nodes : List Node
  parts : List (List NodeId)
  views : List (List NodeId)
  requests : List Request := []
  ub : Bool := false
  budget : Bounds
  deriving BEq, Repr

/-- The hash of a global state, with only the first four requests, as a trace has hundreds: states that
differ only in the others have the same hash, which costs a search only a comparison.

upstream: none (for the sets of states of the searches) -/
def State.hashShort (s : State) : UInt64 :=
  mixHash (hash s.nodes) <| mixHash (hash s.parts) <| mixHash (hash s.views) <|
    mixHash (hashFirst 4 s.requests) <| mixHash (hash s.ub) (hash s.budget)

instance : Hashable State := ⟨State.hashShort⟩

/-- An event: one step of a node or of the environment.

upstream: none (the events of the transition system) -/
inductive Action where
  | deliver (node : NodeId) (d : Delivery)
  | order (node : NodeId)
  | update (node : NodeId) (attr : AttrId) (host : NodeId) (value : Option Val)
      (wait : Option SyncPoint)
  | updateBoth (node : NodeId) (attr : AttrId) (host : NodeId) (value : Option Val) (delay : Nat)
      (wait : Option SyncPoint)
  | updateDelay (node : NodeId) (attr : AttrId) (host : NodeId) (delay : Nat)
      (wait : Option SyncPoint)
  | timeout (node : NodeId) (callid : Nat)
  | giveUp (node : NodeId) (request : Nat)
  | electionTimeout (node : NodeId)
  | dampen (node : NodeId) (attr : AttrId)
  | crash (node : NodeId)
  | boot (node : NodeId) (part : List NodeId)
  | connect (node : NodeId)
  | start (node : NodeId)
  | hang (node : NodeId)
  | resume (node : NodeId)
  | partition (part group : List NodeId)
  | merge (a b : List NodeId)
  | daemonCrash (node : NodeId)
  | exit (node : NodeId)
  deriving Repr

/-- An event with the answers to clients it gave: the request and whether it succeeded.

upstream: none (the events of the transition system) -/
structure Event where
  action : Action
  acks : List (Nat × Bool)
  /-- For a split of the membership: the nodes that missed the latest messages of the
  nodes they parted from, and how many. -/
  dropped : List (NodeId × Nat) := []
  /-- For the delivery of another node's vote, whether the node lost to it (see `Ctx`). -/
  choice : Bool := false
  /-- What the step logged (`Note`), on the node that took it. -/
  notes : List Note := []
  deriving Repr

/-- The node with index `n`.

upstream: none (access to the global state) -/
def State.node (s : State) (n : NodeId) : Node := s.nodes.getD n {}

/-- Replace the node with index `n`.

upstream: none (access to the global state) -/
def State.setNode (s : State) (n : NodeId) (node : Node) : State :=
  { s with nodes := s.nodes.set n node }

/-- The part that `n` belongs to, if any.

upstream: none (access to the global state) -/
def State.partOf (s : State) (n : NodeId) : List NodeId :=
  (s.parts.find? (·.contains n)).getD []

/-- Append a delivery to the inbox of each of `targets`.

upstream: none (corosync's delivery, assumed correct) -/
def State.enqueue (s : State) (targets : List NodeId) (d : Delivery) : State :=
  targets.foldl (fun s t => s.setNode t { s.node t with inbox := (s.node t).inbox ++ [d] }) s

/-- Set the view of `n`.

upstream: none (corosync's membership, assumed correct) -/
def State.setView (s : State) (n : NodeId) (v : List NodeId) : State :=
  { s with views := s.views.set n v }

/-- Sort a list of distinct nodes (by insertion, which the kernel evaluates, unlike
`List.mergeSort`).

upstream: none (canonical form of the model's sets) -/
def sortNodes (ns : List NodeId) : List NodeId := ns.foldr insertSorted []

/-- Insert a part into a list of parts sorted by their least node.

upstream: none (canonical form of the model's sets) -/
def insertPart (p : List NodeId) : List (List NodeId) → List (List NodeId)
  | [] => [p]
  | q :: qs => if p.head! ≤ q.head! then p :: q :: qs else q :: insertPart p qs

/-- Sort the parts by their least node, dropping empty ones.

upstream: none (canonical form of the model's sets) -/
def normParts (ps : List (List NodeId)) : List (List NodeId) :=
  (ps.filter (!·.isEmpty)).foldr insertPart []

/-- Carry out what node `n` emitted: its messages go to its outbox, and its undefined
behaviour is recorded.

upstream: none (corosync's delivery, assumed correct) -/
def State.emit (s : State) (n : NodeId) (out : Out) : State :=
  let s := { s with ub := s.ub || out.ub }
  s.setNode n { s.node n with outbox := (s.node n).outbox ++ out.sends }

/-- corosync puts the first message of `n`'s outbox in its total order: it reaches the nodes
of `n`'s part.

upstream: none (corosync's delivery, assumed correct) -/
def State.order (s : State) (n : NodeId) : State :=
  match (s.node n).outbox with
  | [] => s
  | (dest, m) :: rest =>
    let part := s.partOf n
    let s := s.setNode n { s.node n with outbox := rest }
    match dest with
    | none => s.enqueue part (.msg n m false)
    | some p => if part.contains p then s.enqueue [p] (.msg n m true) else s

/-- Node `n` leaves its part: the others are told that it is lost.

upstream: none (corosync's membership, assumed correct) -/
def State.leave (s : State) (n : NodeId) : State :=
  let part := s.partOf n
  let rest := part.erase n
  let s := { s with parts := normParts (s.parts.map fun p => if p == part then rest else p) }
  let s := rest.foldl (fun s m => s.setView m ((s.views.getD m []).erase n)) s
  s.enqueue rest (.lost n)

/-- The attribute manager of node `n` stops, with its state and its clients: it leaves its
part and is down until it starts again (`boot`).

upstream: none (the fault model) -/
def State.stop (s : State) (n : NodeId) : State :=
  ((s.leave n).setNode n { status := .down }).setView n []

/-- Run a handler on node `n` and carry out what it emitted; returns the answers to clients.
A step with undefined behaviour (finding F-0002) is taken to crash the daemon before it
answers or sends anything: what the handler did is discarded but for what it logged before
(`note`), the behaviour recorded, and the daemon has failed (`Status.failed`): it keeps its
place in the membership until it exits (`exit`), to start again later (`boot`).

upstream: none (one step of one node) -/
def State.run (s : State) (n : NodeId) (h : M Unit) (choice := false) :
    State × List (Nat × Bool) × List Note :=
  let (node, out) := runOn n (s.node n) h choice
  if out.ub then ({ s with ub := true }.setNode n { status := .failed }, [], out.notes)
  else ((s.setNode n node).emit n out, out.acks, out.notes)

/-- The nodes `0 .. count - 1`.

upstream: none (the nodes of the model) -/
def nodeIds (count : Nat) : List NodeId := List.range count

/-- The initial state: `bounds.nodes` running nodes in one part, each holding every node's
protocol version, with node 0 the writer.

upstream: none (a settled cluster, as after the start of every node) -/
def initial (bounds : Bounds) : State :=
  let ids := nodeIds bounds.nodes
  let protocol : Value := { current := some protocolVersion, fromPeer := true }
  let values := ids.map fun h => ({ attr := protocolAttr, host := h, value := protocol } : Entry)
  let node (n : NodeId) : Node :=
    { values, attrs := [protocolAttr], writer := some 0,
      election := if n = 0 then .won else .lost, round := if n = 0 then 1 else 0, peers := ids,
      protocolPeers := ids }
  { nodes := ids.map node, parts := if ids.isEmpty then [] else [ids],
    views := ids.map fun _ => ids, budget := bounds }

/-- The state before any attribute manager has started: every node down, in no part. Trace
validation starts here, as the test bed's runs do.

upstream: none (a cluster before its start) -/
def initialDown (bounds : Bounds) : State :=
  let ids := nodeIds bounds.nodes
  { nodes := ids.map fun _ => { status := .down }, parts := [], views := ids.map fun _ => [],
    budget := bounds }

/-- Whether `n` runs.

upstream: none (the fault model) -/
def State.running (s : State) (n : NodeId) : Bool := (s.node n).status = .running

/-- Every sublist of a list (keeping the order).

upstream: none (the fault model) -/
def subsets : List NodeId → List (List NodeId)
  | [] => [[]]
  | x :: xs => let r := subsets xs; r.map (x :: ·) ++ r

/-- The proper splits of a part into two non-empty groups, each named once by the group
without the part's least node.

upstream: none (the fault model) -/
def splits (part : List NodeId) : List (List NodeId) :=
  match part with
  | [] => []
  | _ :: rest => (subsets rest).filter (!·.isEmpty)

/-- Drop the last `j` deliveries of `inbox` that satisfy `p`.

upstream: none (corosync's delivery at a membership change) -/
def dropLast (p : Delivery → Bool) (j : Nat) (inbox : List Delivery) : List Delivery :=
  (inbox.reverse.foldl (fun (acc, j) d => if j > 0 && p d then (acc, j - 1) else (d :: acc, j))
    ([], j)).1

/-- The broadcasts from the nodes `src` that `inbox` may miss at a membership change: those
after the last pending change of membership (corosync delivers every message of a membership
before its change) and after the last pending message from `src` sent to this node only
(which would follow them in the total order and is kept).

upstream: none (corosync's delivery at a membership change) -/
def droppable (src : List NodeId) (inbox : List Delivery) : Nat :=
  inbox.foldl (fun k d => match d with
    | .msg p _ false => if src.contains p then k + 1 else k
    | .msg p _ true => if src.contains p then 0 else k
    | _ => 0) 0

/-- The ways the nodes of `group` may miss the latest broadcasts from the nodes `src` they
part from: for each `j` up to the number that every node of the group may miss
(`droppable`), the state with the last `j` of them dropped from every inbox of the group, and
the record of what was dropped. Broadcasts reach every node of a part in the same order and
each node processes its inbox in order, so the last `j` are the same messages in every inbox
of the group.

upstream: none (corosync's delivery at a membership change) -/
def State.cuts (s : State) (group src : List NodeId) : List (State × List (NodeId × Nat)) :=
  let isFrom : Delivery → Bool := fun
    | .msg p _ false => src.contains p
    | _ => false
  let k := (group.map fun n => droppable src (s.node n).inbox).min?.getD 0
  (List.range (k + 1)).map fun j =>
    (group.foldl (fun s n => s.setNode n { s.node n with inbox := dropLast isFrom j (s.node n).inbox }) s,
     if j = 0 then [] else group.map (·, j))

/-- `s.cuts` for two groups that part from each other.

upstream: none (corosync's delivery at a membership change) -/
def State.cuts2 (s : State) (g h : List NodeId) : List (State × List (NodeId × Nat)) :=
  (s.cuts g h).flatMap fun (s, d) => (s.cuts h g).map fun (s, d') => (s, d ++ d')

/-- A kind of event, with the choices that `next` enumerates fixed except the drops at a split
and the choice of a delivery: the transitions of one kind (`gen`) are computed
apart, so that trace validation computes only those its observations allow.

upstream: none (the events of the transition system) -/
inductive Kind where
  | deliver (node : NodeId)
  | order (node : NodeId)
  | update (node : NodeId) (attr : AttrId) (host : NodeId) (value : Option Val)
      (wait : Option SyncPoint)
  | updateBoth (node : NodeId) (attr : AttrId) (host : NodeId) (value : Option Val) (delay : Nat)
      (wait : Option SyncPoint)
  | updateDelay (node : NodeId) (attr : AttrId) (host : NodeId) (delay : Nat)
      (wait : Option SyncPoint)
  | timeout (node : NodeId) (callid : Nat)
  | giveUp (node : NodeId) (request : Nat)
  | electionTimeout (node : NodeId)
  | dampen (node : NodeId) (attr : AttrId)
  | crash (node : NodeId)
  | boot (node : NodeId) (part : List NodeId)
  | connect (node : NodeId)
  | start (node : NodeId)
  | hang (node : NodeId)
  | resume (node : NodeId)
  | partition (part group : List NodeId)
  | merge (a b : List NodeId)
  | daemonCrash (node : NodeId)
  | exit (node : NodeId)
  deriving Hashable, Repr, DecidableEq

/-- The values a client's request may set in `s`, or none to delete.

upstream: none (the transition relation of the model) -/
def clientValues (bounds : Bounds) (s : State) : List (Option Val) :=
  (if bounds.values.isEmpty then [s.requests.length + 1] else bounds.values).map some ++ [none]

/-- The kinds of client requests enabled in `s`: every request the bounds allow.

upstream: none (the transition relation of the model) -/
def clientKinds (bounds : Bounds) (s : State) : List Kind :=
  let ids := nodeIds bounds.nodes
  let running := ids.filter s.running
  let values := clientValues bounds s
  let updates := if s.budget.clientOps = 0 then [] else
    running.flatMap fun n => (List.range bounds.attrs).flatMap fun a => ids.flatMap fun h =>
      values.flatMap fun v => [none, some .local, some .cluster].map fun w =>
        Kind.update n (a + 1) h v w
  let boths := if s.budget.clientOps = 0 then [] else
    running.flatMap fun n => (List.range bounds.attrs).flatMap fun a => ids.flatMap fun h =>
      values.flatMap fun v => bounds.delays.flatMap fun d =>
        [none, some .local, some .cluster].map fun w => Kind.updateBoth n (a + 1) h v d w
  let delayUpdates := if s.budget.delayOps = 0 then [] else
    running.flatMap fun n => (List.range bounds.attrs).flatMap fun a => ids.flatMap fun h =>
      bounds.delays.flatMap fun d =>
        [none, some .local, some .cluster].map fun w => Kind.updateDelay n (a + 1) h d w
  updates ++ boths ++ delayUpdates

/-- The kinds of events enabled in `s`, with `clients` for those of client requests.

upstream: none (the transition relation of the model) -/
def kindsWith (clients : List Kind) (bounds : Bounds) (s : State) : List Kind :=
  let ids := nodeIds bounds.nodes
  let running := ids.filter s.running
  let delivers := running.filter (fun n => !(s.node n).inbox.isEmpty) |>.map .deliver
  let orders := ids.filter (fun n => !(s.node n).outbox.isEmpty &&
    (s.node n).status != .down && (s.node n).status != .hung) |>.map .order
  let timeouts := running.flatMap fun n => (s.node n).expected.map fun e => Kind.timeout n e.callid
  let gone := if s.budget.giveUps = 0 then [] else
    running.flatMap fun n => (s.node n).waitlist.map fun w => Kind.giveUp n w.request
  let idle := (running.all fun n => (s.node n).inbox.isEmpty && (s.node n).outbox.isEmpty) &&
    s.nodes.all fun n => n.status != .joining && n.status != .connected && n.status != .failed
  let elections := if !idle then [] else
    running.filter (fun n => (s.node n).election = .inProgress) |>.map .electionTimeout
  let dampens := running.flatMap fun n => (s.node n).electingTimers.map (Kind.dampen n)
  let crashes := if s.budget.crashReboot = 0 then [] else
    ids.filter (fun n => (s.node n).status != .down) |>.map .crash
  let boots := ids.filter (fun n => (s.node n).status = .down) |>.flatMap fun n =>
    (s.parts ++ [[]]).map (Kind.boot n)
  let connects := ids.filter (fun n => (s.node n).status = .joining) |>.map .connect
  let starts := ids.filter (fun n => (s.node n).status = .connected) |>.map .start
  let hangs := if s.budget.hang = 0 then [] else running.map .hang
  let resumes := ids.filter (fun n => (s.node n).status = .hung) |>.map .resume
  let partitions := if s.budget.partition = 0 then [] else
    s.parts.flatMap fun part => (splits part).map (Kind.partition part)
  let merges := s.parts.flatMap fun a => s.parts.filterMap fun b =>
    if a.head! < b.head! then some (Kind.merge a b) else none
  let daemonCrashes := if s.budget.daemonCrash = 0 then [] else
    ids.filter (fun n => (s.node n).status != .down && (s.node n).status != .hung) |>.map
      .daemonCrash
  let exits := ids.filter (fun n => (s.node n).status = .failed) |>.map .exit
  delivers ++ orders ++ clients ++ timeouts ++ gone ++ elections ++ dampens ++ crashes ++ boots ++
    connects ++ starts ++ hangs ++ resumes ++ partitions ++ merges ++ daemonCrashes ++ exits

/-- The kinds of events enabled in `s` (each of which `gen` may still find without
transitions).

upstream: none (the transition relation of the model) -/
def kinds (bounds : Bounds) (s : State) : List Kind :=
  kindsWith (clientKinds bounds s) bounds s

/-- Whether a client may send node `n` a request about `attr` of `host`.

upstream: none (the transition relation of the model) -/
def clientTarget (bounds : Bounds) (s : State) (n : NodeId) (attr : AttrId) (host : NodeId) :
    Bool :=
  (nodeIds bounds.nodes).contains n && s.running n && decide (1 ≤ attr) &&
    decide (attr ≤ bounds.attrs) && (nodeIds bounds.nodes).contains host

/-- Whether `k` is one of `kinds`, without listing the client requests, which are many when
the bounds have many values.

upstream: none (the transition relation of the model) -/
def enabled (bounds : Bounds) (s : State) (k : Kind) : Bool :=
  match k with
  | .update n a h v _ =>
    s.budget.clientOps != 0 && clientTarget bounds s n a h && (clientValues bounds s).contains v
  | .updateBoth n a h v d _ =>
    s.budget.clientOps != 0 && clientTarget bounds s n a h && (clientValues bounds s).contains v &&
      bounds.delays.contains d
  | .updateDelay n a h d _ =>
    s.budget.delayOps != 0 && clientTarget bounds s n a h && bounds.delays.contains d
  | k => decide (k ∈ kindsWith [] bounds s)

/-- The transitions of one kind of event from `s` (none if the kind is not enabled there in
a way `gen` relies on; `kinds` decides which kinds are).

upstream: none (the transition relation of the model) -/
def gen (_bounds : Bounds) (s : State) : Kind → List (Event × State)
  | .deliver n =>
    match (s.node n).inbox with
    | d :: rest =>
      let s' := s.setNode n { s.node n with inbox := rest }
      -- The node may or may not lose to another node's vote (see `Ctx`).
      let choices := match d with
        | .msg src (.vote _) _ => if src != n && (s.node n).peers.contains src
            then [false, true] else [false]
        | _ => [false]
      choices.map fun c =>
        let (t, acks, notes) := s'.run n (deliver d) c
        ({ action := .deliver n d, acks, notes, choice := c }, t)
    | [] => []
  | .order n => [({ action := .order n, acks := [] }, s.order n)]
  | .update n a h v w =>
    let id := s.requests.length + 1
    let stable := if w = some .cluster then (s.partOf n).filter s.running else []
    let r : Request := { id, origin := n, attr := a, host := h, value := v, wait := w, stable }
    let b := { s.budget with clientOps := s.budget.clientOps - 1 }
    let s' := { s with requests := s.requests ++ [r], budget := b }
    let (t, acks, notes) := s'.run n (clientUpdate id a h v w)
    [({ action := .update n a h v w, acks, notes }, t)]
  | .updateBoth n a h v d w =>
    let id := s.requests.length + 1
    let stable := if w = some .cluster then (s.partOf n).filter s.running else []
    let r : Request := { id, origin := n, attr := a, host := h, value := v, wait := w, stable }
    let b := { s.budget with clientOps := s.budget.clientOps - 1 }
    let s' := { s with requests := s.requests ++ [r], budget := b }
    let (t, acks, notes) := s'.run n (clientUpdate id a h v w (some d))
    [({ action := .updateBoth n a h v d w, acks, notes }, t)]
  | .updateDelay n a h d w =>
    let id := s.requests.length + 1
    let stable := if w = some .cluster then (s.partOf n).filter s.running else []
    let r : Request := { id, origin := n, attr := a, host := h, value := none, wait := w,
                         delay := true, stable }
    let b := { s.budget with delayOps := s.budget.delayOps - 1 }
    let s' := { s with requests := s.requests ++ [r], budget := b }
    let (t, acks, notes) := s'.run n (clientUpdateDelay id a h d w)
    [({ action := .updateDelay n a h d w, acks, notes }, t)]
  | .timeout n c =>
    let (t, acks, notes) := s.run n (confirmationTimeout c)
    [({ action := .timeout n c, acks, notes }, t)]
  | .giveUp n r =>
    let b := { s.budget with giveUps := s.budget.giveUps - 1 }
    let (t, acks, notes) := { s with budget := b }.run n (clientGone r)
    [({ action := .giveUp n r, acks, notes }, t)]
  | .electionTimeout n =>
    let (t, acks, notes) := s.run n electionTimeout
    [({ action := .electionTimeout n, acks, notes }, t)]
  | .dampen n a =>
    let (t, acks, notes) := s.run n (dampenExpired a)
    [({ action := .dampen n a, acks, notes }, t)]
  | .crash n =>
    (s.cuts ((s.partOf n).erase n) [n]).map fun (t, d) =>
      let t := t.stop n
      ({ action := .crash n, acks := [], dropped := d },
       { t with budget := { t.budget with crashReboot := t.budget.crashReboot - 1 } })
  | .boot n part =>
    -- A stopped attribute manager joins a part (or none): the members learn that it joined
    -- and it learns of them; it connects and starts in later steps, so the members' answers
    -- to its joining may come before its own messages.
    let joined := insertSorted n part
    let s := { s with parts := normParts ((s.parts.erase part) ++ [joined]) }
    let s := part.foldl (fun (s : State) m => s.setView m (insertSorted n (s.views.getD m []))) s
    let s := s.setView n joined
    let s := s.enqueue part (.joined n)
    let s := s.setNode n { status := .joining }
    [({ action := .boot n part, acks := [] },
      part.foldl (fun (s : State) m => s.enqueue [n] (.joined m)) s)]
  | .connect n =>
    let (t, acks, notes) := (s.setNode n { s.node n with status := .connected }).run n connect
    [({ action := .connect n, acks, notes }, t)]
  | .start n =>
    let (t, acks, notes) := (s.setNode n { s.node n with status := .running }).run n start
    [({ action := .start n, acks, notes }, t)]
  | .hang n =>
    (s.cuts2 ((s.partOf n).erase n) [n]).map fun (t, d) =>
      let t := t.leave n
      ({ action := .hang n, acks := [], dropped := d },
       { (t.setNode n { t.node n with status := .hung }) with
         budget := { t.budget with hang := t.budget.hang - 1 } })
  | .resume n =>
    let s := (s.views.getD n []).erase n |>.foldl (fun s m => s.enqueue [n] (.lost m)) s
    let s := { (s.setView n [n]) with parts := normParts (s.parts ++ [[n]]) }
    [({ action := .resume n, acks := [] }, s.setNode n { s.node n with status := .running })]
  | .partition part g =>
    let h := part.filter (!g.contains ·)
    (s.cuts2 g h).map fun (s, d) =>
      let s := { s with parts := normParts ((s.parts.erase part) ++ [g, h]),
                        budget := { s.budget with partition := s.budget.partition - 1 } }
      let s := g.foldl (fun s m => s.setView m ((s.views.getD m []).filter (!h.contains ·))) s
      let s := h.foldl (fun s m => s.setView m ((s.views.getD m []).filter (!g.contains ·))) s
      let s := h.foldl (fun s m => s.enqueue g (.lost m)) s
      ({ action := .partition part g, acks := [], dropped := d },
       g.foldl (fun s m => s.enqueue h (.lost m)) s)
  | .merge a b =>
    let s := { s with parts := normParts ((s.parts.erase a).erase b ++ [sortNodes (a ++ b)]) }
    let s := a.foldl (fun s m => s.setView m (sortNodes ((s.views.getD m []) ++ b))) s
    let s := b.foldl (fun s m => s.setView m (sortNodes ((s.views.getD m []) ++ a))) s
    let s := b.foldl (fun s m => s.enqueue a (.joined m)) s
    [({ action := .merge a b, acks := [] }, a.foldl (fun s m => s.enqueue b (.joined m)) s)]
  | .daemonCrash n =>
    (s.cuts ((s.partOf n).erase n) [n]).map fun (t, d) =>
      let t := t.stop n
      ({ action := .daemonCrash n, acks := [], dropped := d },
       { t with budget := { t.budget with daemonCrash := t.budget.daemonCrash - 1 } })
  | .exit n => [({ action := .exit n, acks := [] }, s.stop n)]

/-- Every event enabled in `s`, with the state it leads to.

upstream: none (the transition relation of the model) -/
def nextRaw (bounds : Bounds) (s : State) : List (Event × State) :=
  (kinds bounds s).flatMap (gen bounds s)

/-- Keep the stable nodes of every request whose client still waits: those that are still
running members of the part of the client's node.

upstream: none (the ghost state of `Spec.Attrd.WaitClusterStable`) -/
def State.keepStable (s : State) : State :=
  { s with requests := s.requests.map fun r =>
      if (s.node r.origin).waitlist.any (·.request == r.id) then
        { r with stable := r.stable.filter fun m => (s.partOf r.origin).contains m && s.running m }
      else r }

/-- Every event enabled in `s`, with the state it leads to, the stable nodes of waiting
requests kept up to date.

upstream: none (the transition relation of the model) -/
def next (bounds : Bounds) (s : State) : List (Event × State) :=
  (nextRaw bounds s).map fun (e, t) => (e, t.keepStable)

/-- The transition system of a cluster within `bounds`.

upstream: none (the transition system of the model) -/
def system (bounds : Bounds) : Explore.System State Event where
  init := [initial bounds]
  next := next bounds

/-- What a query on node `n` answers for attribute `a` of node `h`.

upstream: daemons/attrd/attrd_ipc.c:attrd_client_query @ Pacemaker-2.1.11 -/
def State.query (s : State) (n : NodeId) (a : AttrId) (h : NodeId) : Option Val :=
  (findEntry (s.node n).values a h).bind (·.current)

/-- Whether the cluster has settled: every node that is not down runs, in one part, with an
empty inbox, no election in progress and no write delay whose end would start one, so that
only a new request or fault can change it.

upstream: none (the model's notion of `Spec.Attrd.Snapshot.settled`) -/
def State.settled (s : State) : Bool :=
  s.nodes.all (fun n => (n.status = .running || n.status = .down) && n.inbox.isEmpty &&
    n.outbox.isEmpty &&
    n.election != .inProgress && (n.status = .down || n.electingTimers.isEmpty)) &&
    s.parts.length ≤ 1

/-- The running nodes.

upstream: none (the members of the model's snapshot) -/
def State.members (s : State) : List NodeId :=
  (nodeIds s.nodes.length).filter s.running

/-- What the clients can observe of the cluster (`Spec.Attrd.Snapshot`), among `members`.

upstream: none (the observation of the model by the specification) -/
def State.observe (s : State) (members : List NodeId) : Spec.Attrd.Snapshot NodeId AttrId Val :=
  { members, query := s.query, settled := s.settled = true }

/-- The requests that set a value (not those that change only the write delay).

upstream: none (the observation of the model by the specification) -/
def State.valueRequests (s : State) : List Request :=
  s.requests.filter (!·.delay)

/-- The requests as the specification sees them: those that set a value.

upstream: none (the observation of the model by the specification) -/
def State.specRequests (s : State) : List (Spec.Attrd.Request NodeId AttrId Val) :=
  s.valueRequests.map fun r => { id := r.id, attr := r.attr, host := r.host, value := r.value }

/-- The (attribute, node) pairs that node `n` holds an entry for.

upstream: none (the keys of the hash tables) -/
def State.keys (s : State) (n : NodeId) : List (AttrId × NodeId) :=
  (s.node n).values.map fun e => (e.attr, e.host)

/-- `Spec.Attrd.Agreement`, decided on the pairs that either node holds an entry for (for
the others both answer `none`).

upstream: none (the decision of a property of the specification) -/
def agreementB (s : State) : Bool :=
  !s.settled || s.members.all fun n => s.members.all fun m =>
    (s.keys n ++ s.keys m).all fun (a, h) => s.query n a h == s.query m a h

/-- `Spec.Attrd.Reflects`, decided.

upstream: none (the decision of a property of the specification) -/
def reflectsB (s : State) (r : Request) (answer : Option Val) : Bool :=
  answer == r.value || s.valueRequests.any fun r' =>
    r.id < r'.id && r'.attr == r.attr && r'.host == r.host && answer == r'.value

/-- Whether the successful answers to clients in `e` keep the guarantees of `--wait`: for
`local`, a query on the client's node reflects its request; for `cluster`, a query on every
running node of that node's part does (`Spec.Attrd.WaitLocal`, `Spec.Attrd.WaitCluster`).

upstream: none (the decision of a property of the specification) -/
def waitB (sp : SyncPoint) (e : Event) (t : State) : Bool :=
  e.acks.all fun (id, ok) =>
    match t.requests.find? (·.id = id) with
    | some r =>
      if !ok || r.delay || r.wait != some sp then true
      else match sp with
        | .local => reflectsB t r (t.query r.origin r.attr r.host)
        | .cluster => ((t.partOf r.origin).filter t.running).all fun n =>
            reflectsB t r (t.query n r.attr r.host)
    | none => true

/-- Whether the successful answers to `--wait=cluster` clients in `e` keep the weaker
guarantee: if the request's host was stable, a query on every running node of the client's
node's part that was stable reflects the request (`Spec.Attrd.WaitClusterStable`).

upstream: none (the decision of a property of the specification) -/
def waitStableB (e : Event) (t : State) : Bool :=
  e.acks.all fun (id, ok) =>
    match t.requests.find? (·.id = id) with
    | some r =>
      if !ok || r.delay || r.wait != some .cluster || !r.stable.contains r.host then true
      else ((t.partOf r.origin).filter t.running).all fun n =>
        !r.stable.contains n || reflectsB t r (t.query n r.attr r.host)
    | none => true

/-- Whether the step `e` answers with success a client that waits for `sp`.

upstream: none (where the properties of `--wait` apply) -/
def answersWaiting (sp : SyncPoint) (e : Event) (t : State) : Bool :=
  e.acks.any fun (id, ok) => ok && (t.requests.find? (·.id = id)).any fun r =>
    !r.delay && r.wait == some sp

/-- The properties that explorations of the model check. `agreement` applies to settled
states; `wait-local` and `wait-cluster` to the steps that answer such a client with success.

upstream: none (the properties explored) -/
def properties : List (Explore.Property State Event) :=
  [{ name := "agreement", state := agreementB, applies := State.settled },
   { name := "wait-local", step := fun _ e t => waitB .local e t,
     applies := fun _ => false, stepApplies := fun _ e t => answersWaiting .local e t },
   { name := "wait-cluster", step := fun _ e t => waitB .cluster e t,
     applies := fun _ => false, stepApplies := fun _ e t => answersWaiting .cluster e t },
   { name := "wait-cluster-stable", step := fun _ e t => waitStableB e t,
     applies := fun _ => false, stepApplies := fun _ e t => answersWaiting .cluster e t },
   { name := "no-undefined-behaviour", state := fun s => !s.ub }]

end PcmkVerif.Model.Attrd
