-- SPDX-License-Identifier: GPL-2.0-or-later
import PcmkVerif.Model.Attrd.Node
import PcmkVerif.Model.Explore
import PcmkVerif.Spec.Attrd

/-!
# The attribute manager: the cluster

The global state of a cluster of attribute managers and its events, as a transition system
for `PcmkVerif.Model.Explore`. One event is one step of one node (processing its next
delivery, a client's request, a timer) or of the environment (a fault, the end of an
election).

**Delivery.** corosync is assumed to agree on the membership and to deliver the messages
within one membership in one order (`Spec.Attrd.DeliveryAgreed`). The model realizes this by
construction: a node in the cluster belongs to one part (`State.parts`), a broadcast is
appended in one step to the inbox of every node of the sender's part (the sender included,
as CPG delivers a node's own messages), and a message to one node only reaches it if it is
in the sender's part. A membership change is appended to the inboxes in the same way, so
that it is ordered with the messages. Delay is the interleaving itself: a node processes
its inbox whenever it takes a step.

When the membership splits (`partition`, `hang`, `crash`), the nodes that stay together may
miss the last broadcasts that the nodes they part from sent before the split, as long as none
of them has processed those messages, and none follows a pending change of membership or a
pending message sent to one of them only: for each group, any number of the latest such
broadcasts, up to the number all its nodes may miss (`droppable`), is dropped from the inbox
of every node of the group alike (`Event.dropped`). Each group still delivers a prefix of one
common sequence (`Spec.Attrd.DeliveryAgreed`).

**Election.** The election of the writer (`lib/cluster/election.c`, whose votes compare
the nodes' CPU time) is not modelled message by message. A node that has an election in
progress may win when no other node of its part has won (`win`), and loses when one has
(`lose`). The node that has won counts the loser's vote, which it beats, and so votes again
(`election_count_vote` answers `election_start`): its election is in progress again, and it
must win again. A node that has won may also win again while another node of its part has
an election in progress, which over-approximates a new round that the writer wins. A node
wins only once it has processed the answers of the nodes that lost to it: a node that loses
sends the winner a message (`noVote`, as `election_count_vote` answers a vote it loses to),
and the winner may win once no such message is pending in its inbox, whatever follows it
there. Its synchronization is thus ordered after what came before those answers, as in
corosync's order, and may overwrite on the others what came after. Left out: a win that
completes on a loss of a peer reported outside corosync's order of messages, and the
election's timeout (120 s). A win that no loss preceded needs no such message, though in C
every win follows a vote the winner counts: this lets a node that is alone win earlier
(with no peer to disagree with), and in a part of several nodes the last win of an election
always follows the losses of the others. A node that wins sends every value to every node
(`attrd_election_cb`).

**Faults** (`coverage/faults.json`), each within its budget: a node crashes and later
boots (`crash`, `boot`: it loses its state and starts alone, to be merged), hangs and
resumes (`hang`, `resume`: while hung it takes no step and leaves the membership; it
resumes alone, with what it had not processed still in its inbox, and learns that the
others are lost only from its inbox), a part splits (`partition`), parts merge (`merge`,
always possible), and the attribute manager of a node crashes and is respawned
(`daemonCrash`: its peers see its process go away, not the node). A step with undefined
behaviour (finding F-0002) is taken to be such a crash, outside the budget.

**Clients** send updates to running nodes (`update`): set or delete one attribute for one
node, waiting for nothing, the local or the cluster sync point. A client gets its answer and
closes its connection in the same step; a client whose node crashes gets no answer.

The initial state is a settled cluster whose nodes have exchanged their protocol versions,
with node 0 the writer (any other node would do: the nodes are symmetric).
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
  crashReboot : Nat := 0
  hang : Nat := 0
  partition : Nat := 0
  daemonCrash : Nat := 0
  deriving BEq, Hashable, Repr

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
  deriving BEq, Hashable, Repr

/-- An event: one step of a node or of the environment.

upstream: none (the events of the transition system) -/
inductive Action where
  | deliver (node : NodeId) (d : Delivery)
  | update (node : NodeId) (attr : AttrId) (host : NodeId) (value : Option Val)
      (wait : Option SyncPoint)
  | timeout (node : NodeId) (callid : Nat)
  | win (node : NodeId)
  | lose (node : NodeId)
  | crash (node : NodeId)
  | boot (node : NodeId)
  | hang (node : NodeId)
  | resume (node : NodeId)
  | partition (part group : List NodeId)
  | merge (a b : List NodeId)
  | daemonCrash (node : NodeId)
  deriving Repr

/-- An event with the answers to clients it gave: the request and whether it succeeded.

upstream: none (the events of the transition system) -/
structure Event where
  action : Action
  acks : List (Nat × Bool)
  /-- For a split of the membership: the nodes that missed the latest messages of the
  nodes they parted from, and how many. -/
  dropped : List (NodeId × Nat) := []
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

/-- Sort the parts by their least node, dropping empty ones.

upstream: none (canonical form of the model's sets) -/
def normParts (ps : List (List NodeId)) : List (List NodeId) :=
  (ps.filter (!·.isEmpty)).mergeSort fun a b => a.head! ≤ b.head!

/-- Carry out what node `n` emitted: its messages reach the nodes of its part, and its
undefined behaviour is recorded.

upstream: none (corosync's delivery, assumed correct) -/
def State.emit (s : State) (n : NodeId) (out : Out) : State :=
  let part := s.partOf n
  let s := { s with ub := s.ub || out.ub }
  out.sends.foldl (init := s) fun s (dest, m) =>
    match dest with
    | none => s.enqueue part (.msg n m false)
    | some p => if part.contains p then s.enqueue [p] (.msg n m true) else s

/-- The attribute manager of node `n` stops and its process starts again (pacemakerd
respawns it): the other nodes of its part are told that its process is gone, and the new
process, with nothing but the notices of the members it sees, starts.

upstream: daemons/attrd/pacemaker-attrd.c:main @ Pacemaker-2.1.11 -/
def State.respawn (s : State) (n : NodeId) : State :=
  let s : State :=
    { s with requests := s.requests.map fun (r : Request) => { r with stable := r.stable.erase n } }
  let s := s.enqueue ((s.partOf n).erase n) (.procGone n)
  let s := s.setNode n { status := .running }
  let s := ((s.views.getD n []).erase n).foldl (fun s m => s.enqueue [n] (.joined m)) s
  let (node, out) := runOn n (s.node n) start
  (s.setNode n node).emit n out

/-- Run a handler on node `n` and carry out what it emitted; returns the answers to clients.
A step with undefined behaviour (finding F-0002) is taken to crash the daemon before it
answers or sends anything: what the handler did is discarded, the behaviour recorded, and
the daemon respawned.

upstream: none (one step of one node) -/
def State.run (s : State) (n : NodeId) (h : M Unit) : State × List (Nat × Bool) :=
  let (node, out) := runOn n (s.node n) h
  if out.ub then ({ s with ub := true }.respawn n, [])
  else ((s.setNode n node).emit n out, out.acks)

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
    { values, writer := some 0, election := if n = 0 then .won else .lost,
      protocolPeers := ids }
  { nodes := ids.map node, parts := if ids.isEmpty then [] else [ids],
    views := ids.map fun _ => ids, budget := bounds }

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

/-- Every event enabled in `s`, with the state it leads to.

upstream: none (the transition relation of the model) -/
def nextRaw (bounds : Bounds) (s : State) : List (Event × State) :=
  let ids := nodeIds bounds.nodes
  let step (a : Action) (r : State × List (Nat × Bool)) : Event × State :=
    ({ action := a, acks := r.2 }, r.1)
  let plain (a : Action) (t : State) : Event × State := ({ action := a, acks := [] }, t)
  -- A node processes its next delivery.
  let delivers := ids.filterMap fun n =>
    match (s.node n).inbox with
    | d :: rest =>
      if s.running n then
        some (step (.deliver n d) ((s.setNode n { s.node n with inbox := rest }).run n (deliver d)))
      else none
    | [] => none
  -- A client's request.
  let updates :=
    if s.budget.clientOps = 0 then [] else
    let id := s.requests.length + 1
    ids.filter s.running |>.flatMap fun n =>
      (List.range bounds.attrs).flatMap fun a => ids.flatMap fun h =>
        [some id, none].flatMap fun v => [none, some .local, some .cluster].map fun w =>
          let stable := if w = some .cluster then (s.partOf n).filter s.running else []
          let r : Request := { id, origin := n, attr := a + 1, host := h, value := v, wait := w,
                               stable }
          let b := { s.budget with clientOps := s.budget.clientOps - 1 }
          let s' := { s with requests := s.requests ++ [r], budget := b }
          step (.update n (a + 1) h v w) (s'.run n (clientUpdate id (a + 1) h v w))
  -- A confirmation timer expires.
  let timeouts := ids.filter s.running |>.flatMap fun n =>
    (s.node n).expected.map fun e => step (.timeout n e.callid) (s.run n (confirmationTimeout e.callid))
  -- The abstract election.
  let wonIn (n : NodeId) : List NodeId :=
    (s.partOf n).filter fun m => m != n && (s.node m).election = .won
  let elections := ids.filter s.running |>.flatMap fun n =>
    let node := s.node n
    let others := wonIn n
    let inProgress := (s.partOf n).any fun m => (s.node m).election = .inProgress
    let noVotePending := node.inbox.any fun
      | .msg _ .noVote _ => true
      | _ => false
    (if others.isEmpty && !noVotePending &&
        (node.election = .inProgress || (node.election = .won && inProgress))
     then [step (.win n) (s.run n electionCb)] else []) ++
    (match others with
     | w :: _ => if node.election = .inProgress then
         -- The winner counted `n`'s vote, which it beats: it votes again (election_start)
         -- and, winning, syncs its values again (attrd_election_cb).
         let s := s.setNode w { s.node w with election := .inProgress }
         let s := s.enqueue [w] (.msg n .noVote true)
         [plain (.lose n) (s.setNode n { node with election := .lost, writer := some w })]
       else []
     | [] => [])
  -- Faults.
  let leave (s : State) (n : NodeId) : State :=
    let part := s.partOf n
    let rest := part.erase n
    let s := { s with parts := normParts (s.parts.map fun p => if p == part then rest else p) }
    let s := rest.foldl (fun s m => s.setView m ((s.views.getD m []).erase n)) s
    s.enqueue rest (.lost n)
  let split (a : Action) (r : List (State × List (NodeId × Nat))) : List (Event × State) :=
    r.map fun (t, d) => ({ action := a, acks := [], dropped := d }, t)
  let crashes := if s.budget.crashReboot = 0 then [] else
    ids.filter (fun n => (s.node n).status != .down) |>.flatMap fun n =>
      split (.crash n) <| (s.cuts ((s.partOf n).erase n) [n]).map fun (s, d) =>
        let s := leave s n
        let s := s.setNode n { status := .down }
        ({ (s.setView n []) with
          budget := { s.budget with crashReboot := s.budget.crashReboot - 1 } }, d)
  let boots := ids.filter (fun n => (s.node n).status = .down) |>.map fun n =>
    let s := { (s.setView n [n]) with parts := normParts (s.parts ++ [[n]]) }
    step (.boot n) (s.run n start)
  let hangs := if s.budget.hang = 0 then [] else
    ids.filter s.running |>.flatMap fun n =>
      split (.hang n) <| (s.cuts2 ((s.partOf n).erase n) [n]).map fun (s, d) =>
        let s := leave s n
        ({ (s.setNode n { s.node n with status := .hung }) with
          budget := { s.budget with hang := s.budget.hang - 1 } }, d)
  let resumes := ids.filter (fun n => (s.node n).status = .hung) |>.map fun n =>
    let s := (s.views.getD n []).erase n |>.foldl (fun s m => s.enqueue [n] (.lost m)) s
    let s := { (s.setView n [n]) with parts := normParts (s.parts ++ [[n]]) }
    plain (.resume n) (s.setNode n { s.node n with status := .running })
  let partitions := if s.budget.partition = 0 then [] else
    s.parts.flatMap fun part => (splits part).flatMap fun g =>
      let h := part.filter (!g.contains ·)
      split (.partition part g) <| (s.cuts2 g h).map fun (s, d) =>
      let s := { s with parts := normParts ((s.parts.erase part) ++ [g, h]),
                        budget := { s.budget with partition := s.budget.partition - 1 } }
      let s := g.foldl (fun s m => s.setView m ((s.views.getD m []).filter (!h.contains ·))) s
      let s := h.foldl (fun s m => s.setView m ((s.views.getD m []).filter (!g.contains ·))) s
      let s := h.foldl (fun s m => s.enqueue g (.lost m)) s
      (g.foldl (fun s m => s.enqueue h (.lost m)) s, d)
  let merges := s.parts.flatMap fun a => s.parts.filterMap fun b =>
    if a.head! < b.head! then
      let s := { s with parts := normParts ((s.parts.erase a).erase b ++ [(a ++ b).mergeSort]) }
      let s := a.foldl (fun s m => s.setView m ((s.views.getD m []) ++ b).mergeSort) s
      let s := b.foldl (fun s m => s.setView m ((s.views.getD m []) ++ a).mergeSort) s
      let s := b.foldl (fun s m => s.enqueue a (.joined m)) s
      some (plain (.merge a b) (a.foldl (fun s m => s.enqueue b (.joined m)) s))
    else none
  let daemonCrashes := if s.budget.daemonCrash = 0 then [] else
    ids.filter s.running |>.map fun n =>
      let s := { s with budget := { s.budget with daemonCrash := s.budget.daemonCrash - 1 } }
      plain (.daemonCrash n) (s.respawn n)
  delivers ++ updates ++ timeouts ++ elections ++ crashes ++ boots ++ hangs ++ resumes ++
    partitions ++ merges ++ daemonCrashes

/-- Keep the stable nodes of every request whose client still waits: those that are still
running members of the part of the client's node. (A respawn removes its node itself.)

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
empty inbox and no election in progress, so that only a new request or fault can change it.

upstream: none (the model's notion of `Spec.Attrd.Snapshot.settled`) -/
def State.settled (s : State) : Bool :=
  s.nodes.all (fun n => n.status != .hung && n.inbox.isEmpty && n.election != .inProgress) &&
    s.parts.length ≤ 1

/-- The running nodes.

upstream: none (the members of the model's snapshot) -/
def State.members (s : State) : List NodeId :=
  (nodeIds s.nodes.length).filter s.running

/-- What the clients can observe of the cluster (`Spec.Attrd.Snapshot`), among `members`.

upstream: none (the observation of the model by the specification) -/
def State.observe (s : State) (members : List NodeId) : Spec.Attrd.Snapshot NodeId AttrId Val :=
  { members, query := s.query, settled := s.settled = true }

/-- The requests as the specification sees them.

upstream: none (the observation of the model by the specification) -/
def State.specRequests (s : State) : List (Spec.Attrd.Request NodeId AttrId Val) :=
  s.requests.map fun r => { id := r.id, attr := r.attr, host := r.host, value := r.value }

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
  answer == r.value || s.requests.any fun r' =>
    r.id < r'.id && r'.attr == r.attr && r'.host == r.host && answer == r'.value

/-- Whether the successful answers to clients in `e` keep the guarantees of `--wait`: for
`local`, a query on the client's node reflects its request; for `cluster`, a query on every
running node of that node's part does (`Spec.Attrd.WaitLocal`, `Spec.Attrd.WaitCluster`).

upstream: none (the decision of a property of the specification) -/
def waitB (sp : SyncPoint) (e : Event) (t : State) : Bool :=
  e.acks.all fun (id, ok) =>
    match t.requests.find? (·.id = id) with
    | some r =>
      if !ok || r.wait != some sp then true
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
      if !ok || r.wait != some .cluster || !r.stable.contains r.host then true
      else ((t.partOf r.origin).filter t.running).all fun n =>
        !r.stable.contains n || reflectsB t r (t.query n r.attr r.host)
    | none => true

/-- Whether the step `e` answers with success a client that waits for `sp`.

upstream: none (where the properties of `--wait` apply) -/
def answersWaiting (sp : SyncPoint) (e : Event) (t : State) : Bool :=
  e.acks.any fun (id, ok) => ok && (t.requests.find? (·.id = id)).any (·.wait == some sp)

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
