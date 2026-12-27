-- SPDX-License-Identifier: GPL-2.0-or-later
import PcmkVerif.Model.Cib.Node
import PcmkVerif.Model.Explore

/-!
# The replicated CIB: the cluster

The global state of a cluster of CIB managers, with the join of the controller, and its
events, as a transition system for `PcmkVerif.Model.Explore`. One event is one step of one
node (processing its next delivery, a timer, a client's request, a step of the join) or of
the environment (a fault).

**Delivery** is as in the model of the attribute manager (`PcmkVerif.Model.Attrd.Cluster`),
whose membership code this repeats: corosync is assumed to agree on the membership and to
deliver the messages within one membership in one order. What a node sends waits in its
outbox until corosync puts it in the total order (`order`); a broadcast then reaches every
node of the sender's part at that time, the sender included, and a message to one node
reaches it if it is in that part. A change of membership is appended to the inboxes of the
part's nodes (`Delivery.change`) so that it is ordered with the messages. When a part splits,
the nodes that stay together may miss the latest broadcasts that the nodes they part from
sent before the split, alike (`State.cuts`).

**The join.** Which node's controller is the DC, and when it runs a join, is decided by the
controllers' election and their handling of membership, which the model does not follow; it
over-approximates them instead:

* after a change of membership that leaves a part without a DC, and after two parts merge (always
  possible, and the only way when both have a DC or neither has), the nodes of the part are
  *unjoined* (`State.unjoined`), and any running node of the part may become its DC (`elect`): it
  makes its CIB manager the primary and starts a new round of a join of every node of the part,
  which forgets the best offer; the CIB managers of the other nodes become secondaries each in a
  later step of its own (`demote`), as their controllers tell them over IPC, so that for a while a
  part may have two primaries. Upstream the controller that loses the election tells its CIB manager
  at once, before the winner takes over: only trace validation allows that (`Bounds.earlyDemotes`);
* nodes that part from the DC leave its join, which goes on with the best offer it had,
  even if a node that left made it;
* a node that starts and joins a part whose DC is known is offered a join, keeping the best
  offer and a pending request to sync, in one of two ways (`do_dc_join_offer_one`): to that
  node alone, as the DC does on the change of membership (it offers to unconfirmed nodes
  only), or to that node and to the DC again, as it does on the node's request to join. Upstream
  both often happen, one after the other; the model takes one of them at the start, and the
  DC may offer again later (`reoffer`). A node that joins a part without a DC, or a part that is
  unjoined, makes the part unjoined;
* where a DC may offer again, as in trace validation, a node that starts may be *starting* at
  first (`State.starting`): its CIB manager runs, and its controller does not yet. The DC of its
  part offers it no join (`join_make_offer` skips a node that is not active), nor does another
  elected meanwhile, until it does so later (`reoffer`, so to itself again too, where upstream
  may offer it to that node alone at first), or carries on after a merge that brings the node.
  The node is starting no more, either, when it becomes the DC itself;
* when a part without a DC, all its nodes unjoined, merges with one whose DC runs, that DC may
  also carry on without an election, as for a node that starts: it offers a join to each node
  that appeared (`peer_update_callback`, `I_NODE_JOIN`), to all of them in the same one of those
  two ways and in one step (upstream learns of each separately, and may finalize in between). An
  election that a vote starts after the DC has carried on is a `reelect`, so that explorations
  have only the one or the other;
* a DC may offer a join again to another node of its part and to itself, or to itself alone
  (`reoffer`), at any time while it runs a join, finalized or not, keeping the best offer and a
  pending request to sync, as it does on a node's request to join (a node may send more than
  one, and the DC may finalize between them) or on its own. Only trace validation allows it
  (`Bounds.reoffers`);
* each node of the join makes its offer (`offer`) at any time before the DC finalizes, with
  the version of its CIB at that time. Upstream, the node reads its version when it sends its
  request, and the DC accepts the request later, after updates that make that version older than
  the node's CIB. The model takes both in one step, except where the bounds take them apart
  (`Bounds.answers`), as only trace validation does: there a node answers first (`answer`), at any
  time and to any running node, whether that one is a DC and has offered it a join or not, and a
  DC accepts the oldest answer of the node to it (`offer`), which is lost when the node crashes.
  When every
  node of the join has offered, the DC finalizes (`finalize`) and asks for the CIB of the best
  offer to be sent to all nodes;
* a DC may start an election again (`reelect`), as when a client other than the cluster's
  daemons changes the nodes or status section (`do_cib_updated`), or a sync it asked for
  fails: its part is unjoined, and runs a full join anew under whichever node wins. Only trace
  validation allows it (`Bounds.reelections`).

A DC whose best offer came from a node that has left by the time it finalizes starts the join
again (the sync from that node fails, `finalize_sync_callback`), in the model as a new full join,
and so does a DC whose CIB manager refuses as older the copy it asked another node for
(`afterSync`; it matches the answer by its sender, where upstream matches the call, so a copy to
all from the same node that answers another request counts as the answer). The model leaves out
the rest of the join (the acknowledgements, the DC's writes of the nodes' states), the other
failures of a sync (a node that leaves after the request reached it but before it acted on it, or,
when the DC's CIB manager acts late, before the request was forwarded; the DC's refusal of later
offers from a node it failed to sync from, which upstream does not follow a copy refused as
older). The DC's CIB manager gets the request to sync over IPC and may act on it (send its own CIB
to all, or forward the request to the node with the best CIB) later than the step that finalizes,
after processing messages that corosync delivered and forwarding requests of other daemons
meanwhile: a DC may finalize without its CIB manager acting yet, which it does in a step of its
own (`syncLate`). Only trace validation allows it (`Bounds.lateSyncs`); in explorations the CIB
manager acts in the step that finalizes.

**Moves.** After a CIB manager refuses a replacement as older, the next transaction may count a
version, even an `epoch`, for moves of elements that no request made (`movedTransactions`). Only
trace validation allows it (`Bounds.moves`). It also allows them after a request that changed
nothing, where upstream a request outside the status section works on a copy, which has no marks
any more; the model does not know the section of such a request.

**Digests.** The primary compares CIBs, not digests, so it finds no difference between two that have
their elements in different orders. Only trace validation allows it to (`Bounds.reorders`).

**Faults** (`coverage/faults.json`), each within its budget: a node crashes and later starts
again (`crash`, `boot`: it loses everything but its disk, joins one of the parts or none,
and reads its CIB from disk, which may be older than the CIB it held), a part splits
(`partition`), and parts merge (`merge`, always possible).

**Timers** fire at any time: the primary's request for digests (`ping`, within its budget)
and a pending write to disk (`write`).

**Clients** ask a running node to change the CIB (`modify`, within its budget: set one
element to a value no request has set before, unless the bounds list the values) or to
replace it (`replace`, within its own budget: the CIB of that node, with one element of the
configuration set to a new value and, optionally, `admin_epoch` one more). The node broadcasts
the request, and every node applies it as corosync delivers it.

The initial state is a settled cluster with one part: every node has the same CIB on disk
and in memory, version 0.1.0 without elements, and node 0 is the DC with the primary CIB
manager, after a join that kept node 0's offer as the best.
-/

namespace PcmkVerif.Model.Cib

/-- The bounds of an exploration: the number of nodes, of elements in the configuration and
in the status section, and how many client requests and faults of each kind may happen.

upstream: none (the bounds of coverage/README.md) -/
structure Bounds where
  nodes : Nat := 3
  configKeys : Nat := 1
  statusKeys : Nat := 1
  modifies : Nat := 2
  replaces : Nat := 0
  pings : Nat := 1
  crashReboot : Nat := 0
  partition : Nat := 0
  /-- The values a client may set. Empty (as in explorations): each request sets its own
  number, so that the values of different requests differ. -/
  values : List Val := []
  /-- The requests the daemons may make (`Request.patch` and `Request.transaction`), each
  entry once, after which it is none: none in explorations. Trace validation lists those of
  the trace. -/
  daemon : List (Option Request) := []
  /-- How many times a DC may start an election again while it is DC (`Kind.reelect`): none in
  explorations. Each one needs a node elected since (it unjoins its DC's part), so a bound of
  as many as there are elections loses no run. -/
  reelections : Nat := 0
  /-- How many times a DC may offer a join again (`Kind.reoffer`): none in explorations. Trace
  validation allows as many as the DC accepted offers, a generous bound that is not shown to
  lose no run (a reoffer is not matched one to one with the acceptances it leads to), so that a
  rejection may come from it. When it is not 0, a node may start its controller later than its CIB
  manager (`State.starting`). -/
  reoffers : Nat := 0
  /-- How many times a DC may finalize a join without its CIB manager acting on the request to
  sync in the same step (`Kind.syncLate` does it later): none in explorations. Trace validation
  allows as many as the trace shows finalizations, which loses no run. -/
  lateSyncs : Nat := 0
  /-- How many transactions may count moves of elements that no request made, after a node
  refused a replacement as older (`movedTransactions`): none in explorations. -/
  moves : Nat := 0
  /-- Whether a node's answer to an offer of a join and the DC's acceptance of it are two steps
  (`Kind.answer`, then `Kind.offer`): not in explorations. -/
  answers : Bool := false
  /-- Whether the CIB manager of a DC may stop being the primary while the nodes of its part are
  unjoined, before one of them takes over (`Kind.demote`): not in explorations. -/
  earlyDemotes : Bool := false
  /-- Whether a takeover as DC may mark its CIB manager's CIB as modified, so that it ignores the
  answers to a request for digests that it made before (`do_dc_takeover` makes it the primary by a
  request that counts as one that modifies, also when it is the primary already). It may also leave
  it unmarked, as the CIB manager may process an answer before that request: not in explorations. -/
  takeoverMarks : Bool := false
  /-- How many times a primary may find that the digest of a peer differs from its own though their
  CIBs have the same version and elements, as these, or the attributes of one, are in different
  orders: none in explorations. The model does not know whether the orders differ. -/
  reorders : Nat := 0
  /-- The keys that stand for attributes that a digest leaves out (`crm-debug-origin`), which CIBs
  with the same digest may have different values of: none in explorations, where a key stands for a
  whole element. -/
  undigested : List Key := []
  deriving BEq, Repr

/-- The hash of the budgets left in a state: of the numbers that steps count down. It leaves out
what no step changes, and `daemon`, the requests of a trace, which are thousands: of two states with
other requests left, the hashes may agree, which costs a search only a comparison. (In trace
validation, how far the trace is consumed tells which requests are left.)

upstream: none (for the sets of states of the searches) -/
def Bounds.hashLeft (b : Bounds) : UInt64 :=
  mixHash (hash b.modifies) <| mixHash (hash b.replaces) <| mixHash (hash b.pings) <|
    mixHash (hash b.crashReboot) <| mixHash (hash b.partition) <| mixHash (hash b.reelections) <|
    mixHash (hash b.reoffers) <| mixHash (hash b.lateSyncs) <|
    mixHash (hash b.moves) (hash b.reorders)

instance : Hashable Bounds := ⟨Bounds.hashLeft⟩

/-- The global state: every node (by index), the parts of the membership (each sorted, and
sorted by their least node; a down node is in none), the unjoined nodes (sorted), the number
of client requests so far, the budgets left, and the running nodes whose controller does not run
yet (sorted; `Kind.boot` with `none`).

upstream: none (the global state of the transition system) -/
structure State where
  nodes : List Node
  parts : List (List NodeId)
  unjoined : List NodeId := []
  requests : Nat := 0
  budget : Bounds
  starting : List NodeId := []
  deriving BEq, Hashable, Repr

/-- An event: one step of a node or of the environment.

upstream: none (the events of the transition system) -/
inductive Action where
  | deliver (node : NodeId) (d : Delivery)
  | order (node : NodeId)
  | modify (node : NodeId) (k : Key) (v : Val)
  | replace (node : NodeId) (k : Key) (v : Val) (adminBump : Bool)
  | daemon (node : NodeId) (r : Request)
  | reelect (dc : NodeId)
  | ping (node : NodeId)
  | write (node : NodeId)
  | elect (node : NodeId)
  | demote (node : NodeId)
  | answer (node dc : NodeId)
  | offer (dc member : NodeId)
  | finalize (dc : NodeId)
  | reoffer (dc node : NodeId)
  | syncLate (dc : NodeId)
  | crash (node : NodeId)
  | boot (node : NodeId) (part : List NodeId) (offers : Option Bool)
  | partition (part group : List NodeId)
  | merge (a b : List NodeId) (offers : Option Bool := none)
  deriving Repr

/-- An event with what its step logged, on the node that took it.

upstream: none (the events of the transition system) -/
structure Event where
  action : Action
  /-- For a split of the membership: the nodes that missed the latest messages of the
  nodes they parted from, and how many. -/
  dropped : List (NodeId × Nat) := []
  notes : List Note := []
  deriving Repr

/-- The CIB every node starts with: version 0.1.0, no elements.

upstream: none (the model's initial CIB) -/
def initialCib : Cib := { version := ⟨0, 1, 0⟩ }

/-- The node with index `n` (a down node with the initial CIB if there is none).

upstream: none (access to the global state) -/
def State.node (s : State) (n : NodeId) : Node :=
  s.nodes.getD n { status := .down, cib := initialCib, disk := initialCib }

/-- Replace the node with index `n`.

upstream: none (access to the global state) -/
def State.setNode (s : State) (n : NodeId) (node : Node) : State :=
  { s with nodes := s.nodes.set n node }

/-- Change the node with index `n`.

upstream: none (access to the global state) -/
def State.modifyNode (s : State) (n : NodeId) (f : Node → Node) : State :=
  s.setNode n (f (s.node n))

/-- The part that `n` belongs to, if any.

upstream: none (access to the global state) -/
def State.partOf (s : State) (n : NodeId) : List NodeId :=
  (s.parts.find? (·.contains n)).getD []

/-- Whether `n` runs.

upstream: none (the fault model) -/
def State.running (s : State) (n : NodeId) : Bool := (s.node n).status = .running

/-- Append a delivery to the inbox of each of `targets`.

upstream: none (corosync's delivery, assumed correct) -/
def State.enqueue (s : State) (targets : List NodeId) (d : Delivery) : State :=
  targets.foldl (fun s t => s.modifyNode t fun n => { n with inbox := n.inbox ++ [d] }) s

/-- Insert a node into a sorted list of distinct nodes.

upstream: none (canonical form of the model's sets) -/
def insertNode (n : NodeId) : List NodeId → List NodeId
  | [] => [n]
  | m :: ms => if n < m then n :: m :: ms else if n == m then m :: ms else m :: insertNode n ms

/-- Sort a list of distinct nodes.

upstream: none (canonical form of the model's sets) -/
def sortNodes (ns : List NodeId) : List NodeId := ns.foldr insertNode []

/-- Insert a part into a list of parts sorted by their least node.

upstream: none (canonical form of the model's sets) -/
def insertPart (p : List NodeId) : List (List NodeId) → List (List NodeId)
  | [] => [p]
  | q :: qs => if p.head! ≤ q.head! then p :: q :: qs else q :: insertPart p qs

/-- Sort the parts by their least node, dropping empty ones.

upstream: none (canonical form of the model's sets) -/
def normParts (ps : List (List NodeId)) : List (List NodeId) :=
  (ps.filter (!·.isEmpty)).foldr insertPart []

/-- Carry out what node `n` did: its new state, its messages to its outbox.

upstream: none (one step of one node) -/
def State.apply (s : State) (n : NodeId) (out : Out) : State :=
  s.setNode n { out.node with outbox := out.node.outbox ++ out.sends }

/-- corosync puts the first message of `n`'s outbox in its total order: it reaches the nodes
of `n`'s part.

upstream: none (corosync's delivery, assumed correct) -/
def State.order (s : State) (n : NodeId) : State :=
  match (s.node n).outbox with
  | [] => s
  | (dest, m) :: rest =>
    let part := s.partOf n
    let s := s.modifyNode n fun node => { node with outbox := rest }
    match dest with
    | none => s.enqueue part (.msg n m false)
    | some p => if part.contains p then s.enqueue [p] (.msg n m true) else s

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
after the last pending change of membership and after the last pending message from `src`
sent to this node only (which would follow them in the total order and is kept).

upstream: none (corosync's delivery at a membership change) -/
def droppable (src : List NodeId) (inbox : List Delivery) : Nat :=
  inbox.foldl (fun k d => match d with
    | .msg p _ false => if src.contains p then k + 1 else k
    | .msg p _ true => if src.contains p then 0 else k
    | .change => 0) 0

/-- The ways the nodes of `group` may miss the latest broadcasts from the nodes `src` they
part from: for each `j` up to the number every node of the group may miss, the state with
the last `j` of them dropped from every inbox of the group, and the record of what was
dropped.

upstream: none (corosync's delivery at a membership change) -/
def State.cuts (s : State) (group src : List NodeId) : List (State × List (NodeId × Nat)) :=
  let isFrom : Delivery → Bool := fun
    | .msg p _ false => src.contains p
    | _ => false
  let k := (group.map fun n => droppable src (s.node n).inbox).min?.getD 0
  (List.range (k + 1)).map fun j =>
    (group.foldl (fun s n => s.modifyNode n fun node =>
        { node with inbox := dropLast isFrom j node.inbox }) s,
     if j = 0 then [] else group.map (·, j))

/-- `s.cuts` for two groups that part from each other.

upstream: none (corosync's delivery at a membership change) -/
def State.cuts2 (s : State) (g h : List NodeId) : List (State × List (NodeId × Nat)) :=
  (s.cuts g h).flatMap fun (s, d) => (s.cuts h g).map fun (s, d') => (s, d ++ d')

/-- The DC among `group`, if one of them is.

upstream: none (the model's view of the controllers' DC) -/
def State.dcOf (s : State) (group : List NodeId) : Option NodeId :=
  group.find? fun m => (s.node m).dc

/-- Make the nodes of `group` unjoined, ending every join they run.

upstream: none (the model's over-approximation of the controllers' election, see above) -/
def State.unjoin (s : State) (group : List NodeId) : State :=
  let s := group.foldl (fun s m => s.modifyNode m fun n => { n with join := none }) s
  { s with unjoined := group.foldl (fun u m => insertNode m u) s.unjoined }

/-- After the nodes of `group` lost the others of their part: unjoined if none of them is
the DC; else the DC carries on, the nodes it lost gone from its join (which keeps its best
offer).

upstream: daemons/controld/controld_join_dc.c:do_dc_join_finalize @ Pacemaker-2.1.11 (which
counts only the nodes still in the join; the election after the loss of the DC is the
model's over-approximation, see above) -/
def State.afterLoss (s : State) (group : List NodeId) : State :=
  if group.isEmpty then s else
  match s.dcOf group with
  | some d => s.modifyNode d fun node => match node.join with
    | some j => { node with join := some { j with members := j.members.filter group.contains,
                                                  offered := j.offered.filter (group.contains ·.1) } }
    | none => node
  | none => s.unjoin group

/-- A part split into `groups` (or lost a node, with the rest as the only group): every request
to sync that waits in an inbox or outbox of their nodes forgets the versions held by nodes
outside the group of the node it asks (`Msg.syncToAll`, for the property `join-highest`: what a
node that parted from the node asked had applied may never reach it, as a split may drop it,
`State.cuts`). A request still in the DC's outbox may ask a node of the other group, which it
reaches after a later merge.

upstream: none (the model's record for a property, see `Msg.syncToAll`) -/
def State.forgetHeld (s : State) (groups : List (List NodeId)) : State :=
  let keep : Msg → Msg := fun
    | .syncToAll h held =>
      let grp := (groups.find? (·.contains h)).getD []
      .syncToAll h (held.filter (grp.contains ·.1))
    | m => m
  groups.flatten.foldl (fun s n => s.modifyNode n fun node =>
    { node with
      inbox := node.inbox.map fun
        | .msg src m direct => .msg src (keep m) direct
        | d => d,
      outbox := node.outbox.map fun (dest, m) => (dest, keep m) }) s

/-- Node `n` leaves its part: the others are told of the change.

upstream: none (corosync's membership, assumed correct) -/
def State.leave (s : State) (n : NodeId) : State :=
  let part := s.partOf n
  let rest := part.erase n
  let s := { s with parts := normParts (s.parts.map fun p => if p == part then rest else p),
                    unjoined := s.unjoined.erase n }
  s.enqueue rest .change

/-- The nodes `0 .. count - 1`.

upstream: none (the nodes of the model) -/
def nodeIds (count : Nat) : List NodeId := List.range count

/-- The initial state: `bounds.nodes` running nodes in one part with the initial CIB in
memory and on disk, node 0 the DC with the primary CIB manager, whose finalized join keeps its
own offer as the best (all offers were equal, and the DC's wins a tie).

upstream: none (a settled cluster, as after the start of every node and a join) -/
def initial (bounds : Bounds) : State :=
  let ids := nodeIds bounds.nodes
  let node (n : NodeId) : Node :=
    { cib := initialCib, disk := initialCib, primary := n == 0, dc := n == 0,
      join := if n == 0 then some { members := ids, best := some (0, initialCib.version),
                                    finalized := true } else none }
  { nodes := ids.map node, parts := if ids.isEmpty then [] else [ids], budget := bounds }

/-- The keys of the elements clients may change: those of the configuration, then those of
the status section.

upstream: none (the model's elements) -/
def keys (bounds : Bounds) : List Key :=
  (List.range bounds.configKeys).map (⟨false, ·, false⟩) ++
    (List.range bounds.statusKeys).map (⟨true, ·, false⟩)

/-- The value of the next client's request in `s`: its own number, or one of the bounds'.

upstream: none (the transition relation of the model) -/
def clientValues (bounds : Bounds) (s : State) : List Val :=
  if bounds.values.isEmpty then [s.requests + 1] else bounds.values

/-- A kind of event, with the choices that `next` enumerates fixed except the drops at a
split.

upstream: none (the events of the transition system) -/
inductive Kind where
  | deliver (node : NodeId)
  | order (node : NodeId)
  | modify (node : NodeId) (k : Key) (v : Val)
  | replace (node : NodeId) (k : Key) (v : Val) (adminBump : Bool)
  | daemon (node : NodeId) (index : Nat)
  | reelect (dc : NodeId)
  | ping (node : NodeId)
  | write (node : NodeId)
  | elect (node : NodeId)
  | demote (node : NodeId)
  | answer (node dc : NodeId)
  | offer (dc member : NodeId)
  | finalize (dc : NodeId)
  | reoffer (dc node : NodeId)
  | syncLate (dc : NodeId)
  | crash (node : NodeId)
  | boot (node : NodeId) (part : List NodeId) (offers : Option Bool)
  | partition (part group : List NodeId)
  | merge (a b : List NodeId) (offers : Option Bool := none)
  deriving Hashable, Repr, DecidableEq

/-- Whether the DC `d` may finalize its join: every node of it has offered.

upstream: daemons/controld/controld_join_dc.c:do_dc_join_finalize @ Pacemaker-2.1.11 (which
waits for the join requests of every welcomed node) -/
def Join.complete (j : Join) : Bool :=
  !j.finalized && j.members.all fun m => j.offered.any (·.1 == m)

/-- The join of the DC `d` after it offers a join to node `n` alone, or (`reoffer`) to `n` and
to itself again (to itself alone when `n` is `d`): they make their offers anew, and the DC
finalizes again once they have. After a finalized join, they are the only nodes it waits for. The best offer and a pending request to
sync stay (the callback of the request stays registered).

upstream: daemons/controld/controld_join_dc.c:do_dc_join_offer_one @ Pacemaker-2.1.11 -/
def Join.offerOne (j : Join) (d n : NodeId) (reoffer : Bool) : Join :=
  let again : NodeId → Bool := fun m => m == n || (reoffer && m == d)
  let (members, offered) := if j.finalized then
      ((if reoffer then insertNode d else id) [n], [])
    else ((if reoffer then insertNode d else id) (insertNode n j.members),
      j.offered.filter fun (m, _) => !again m)
  { j with members, offered, finalized := false }

/-- The DC that may carry on when `a` and `b` merge, and the nodes it offers a join to: the DC of
one of them, a part with no unjoined node, when the other has no DC and only unjoined nodes.

upstream: daemons/controld/controld_callbacks.c:peer_update_callback @ Pacemaker-2.1.11 -/
def State.carriesOn (s : State) (a b : List NodeId) : Option (NodeId × List NodeId) :=
  let side (p q : List NodeId) := match s.dcOf p, s.dcOf q with
    | some d, none =>
      if !p.any s.unjoined.contains && q.all s.unjoined.contains then some (d, q) else none
    | _, _ => none
  (side a b).orElse fun _ => side b a

/-- The kinds of the daemons' requests enabled in `s`: every one that is left, on every running node.

upstream: none (the transition relation of the model) -/
def daemonKinds (bounds : Bounds) (s : State) : List Kind :=
  let open_ := s.budget.daemon.zipIdx.filterMap fun (r, i) => r.map fun _ => i
  (nodeIds bounds.nodes).filter s.running |>.flatMap fun n => open_.map (Kind.daemon n)

/-- The kinds of events enabled in `s`, with `daemons` for those of the daemons' requests.

upstream: none (the transition relation of the model) -/
def kindsWith (daemons : List Kind) (bounds : Bounds) (s : State) : List Kind :=
  let ids := nodeIds bounds.nodes
  let running := ids.filter s.running
  let delivers := running.filter (fun n => !(s.node n).inbox.isEmpty) |>.map .deliver
  let orders := running.filter (fun n => !(s.node n).outbox.isEmpty) |>.map .order
  let values := clientValues bounds s
  let modifies := if s.budget.modifies = 0 then [] else
    running.flatMap fun n => (keys bounds).flatMap fun k => values.map (Kind.modify n k)
  let replaces := if s.budget.replaces = 0 then [] else
    running.flatMap fun n => (keys bounds).filter (!·.status) |>.flatMap fun k =>
      values.flatMap fun v => [false, true].map (Kind.replace n k v)
  let reelects := if s.budget.reelections = 0 then [] else
    running.filter (fun n => (s.node n).dc && !s.unjoined.contains n) |>.map .reelect
  let pings := if s.budget.pings = 0 then [] else
    running.filter (fun n => (s.node n).primary) |>.map .ping
  let writes := running.filter (fun n => (s.node n).dirty) |>.map .write
  let elects := running.filter (s.unjoined.contains ·) |>.map .elect
  let demotes := running.filter (fun n => (s.node n).primary &&
    (!(s.node n).dc || (s.budget.earlyDemotes && s.unjoined.contains n))) |>.map .demote
  let answers := if !s.budget.answers then [] else
    running.flatMap fun n => running.map (Kind.answer n)
  let offers := running.flatMap fun d => match (s.node d).join with
    | some j => if j.finalized then [] else
        j.members.filter (fun m => s.running m && !j.offered.any (·.1 == m) &&
          (!s.budget.answers || (s.node m).answers.any (·.1 == d))) |>.map (Kind.offer d)
    | none => []
  let finalizes := running.filter (fun d => match (s.node d).join with
    | some j => j.complete
    | none => false) |>.map .finalize
  let reoffers := if s.budget.reoffers = 0 then [] else
    running.filter (fun d => (s.node d).dc && (s.node d).join.isSome) |>.flatMap fun d =>
      (s.partOf d).filter s.running |>.map (Kind.reoffer d)
  let syncs := running.filter (fun d => !(s.node d).lateSyncs.isEmpty) |>.map .syncLate
  let crashes := if s.budget.crashReboot = 0 then [] else running.map .crash
  let boots := ids.filter (fun n => !s.running n) |>.flatMap fun n =>
    (s.parts ++ [[]]).flatMap fun (part : List NodeId) =>
      -- Only a part with a DC and no unjoined node offers a join to the node in two ways. Its
      -- controller may start later, if a DC may offer it the join then (`reoffer`).
      (if !part.any s.unjoined.contains && (s.dcOf part).isSome then
        [Kind.boot n part true, Kind.boot n part false]
      else [Kind.boot n part true]) ++
        if s.budget.reoffers = 0 || part.isEmpty then [] else [Kind.boot n part none]
  let partitions := if s.budget.partition = 0 then [] else
    s.parts.flatMap fun part => (splits part).map (Kind.partition part)
  let merges := s.parts.flatMap fun a => s.parts.flatMap fun b =>
    if a.head! < b.head! then
      Kind.merge a b :: if (s.carriesOn a b).isSome then
        [Kind.merge a b (some true), Kind.merge a b (some false)] else []
    else []
  delivers ++ orders ++ modifies ++ replaces ++ daemons ++ reelects ++ pings ++ writes ++ elects ++
    demotes ++ answers ++ offers ++ finalizes ++ reoffers ++ syncs ++ crashes ++ boots ++ partitions ++ merges

/-- The kinds of events enabled in `s`.

upstream: none (the transition relation of the model) -/
def kinds (bounds : Bounds) (s : State) : List Kind :=
  kindsWith (daemonKinds bounds s) bounds s

/-- Whether a daemon may make request number `i` on node `n`.

upstream: none (the transition relation of the model) -/
def daemonEnabled (bounds : Bounds) (s : State) (n : NodeId) (i : Nat) : Bool :=
  decide (n < bounds.nodes) && s.running n && (s.budget.daemon[i]?.bind id).isSome

/-- Whether `k` is one of `kinds`, without listing the daemons' requests, which are many in a trace.

upstream: none (the transition relation of the model) -/
def enabled (bounds : Bounds) (s : State) (k : Kind) : Bool :=
  match k with
  | .daemon n i => daemonEnabled bounds s n i
  | k => decide (k ∈ kindsWith [] bounds s)

/-- The CIB a client gives `cibadmin --replace` on node `n`: `n`'s CIB with `k` set to `v`
and, if `adminBump`, `admin_epoch` one more.

upstream: none (the model's choice of the clients' replacements) -/
def replacement (n : Node) (k : Key) (v : Val) (adminBump : Bool) : Cib :=
  let ver := n.cib.version
  { version := if adminBump then { ver with adminEpoch := ver.adminEpoch + 1 } else ver,
    content := setKey k v n.cib.content }

/-- The versions of the CIBs of the running nodes of `n`'s part.

upstream: none (the model's observation of the CIBs, for the property `join-highest`) -/
def State.held (s : State) (n : NodeId) : List (NodeId × Version) :=
  (s.partOf n).filter s.running |>.map fun m => (m, (s.node m).cib.version)

/-- The version of the offer of node `m` that the DC `d` would accept next: that of its CIB, or
where answers are steps of their own (`Bounds.answers`), that of its oldest answer to `d`, if any.

upstream: daemons/controld/controld_join_client.c:join_query_callback @ Pacemaker-2.1.11 (the
generation tuple of the request) -/
def State.offerVersion (s : State) (d m : NodeId) : Option Version :=
  if s.budget.answers then ((s.node m).answers.find? (·.1 == d)).map (·.2)
  else some (s.node m).cib.version

/-- After node `n` processed delivery `d` with outcome `out`, in state `t`: if `n` is a DC that
asked the sender for its CIB and `d` is that sender's copy to all, the request is answered. A
copy that `n`'s CIB manager refused as older fails the sync, and the DC starts the whole join
again (in the model, the part becomes unjoined, as for the other restarts).

upstream: daemons/controld/controld_join_dc.c:finalize_sync_callback @ Pacemaker-2.1.11 -/
def afterSync (n : NodeId) (d : Delivery) (out : Out) (t : State) : State :=
  match d, (t.node n).join with
  | .msg src (.replace _) false, some j =>
    match j.syncFrom with
    | some host =>
      if host != src then t
      else if out.notes.any (fun | .notApplied .. => true | _ => false) then t.unjoin (t.partOf n)
      else t.modifyNode n fun node => { node with join := some { j with syncFrom := none } }
    | none => t
  | _, _ => t

/-- The transitions of one kind of event from `s` (none if the kind is not enabled there in
a way `gen` relies on; `kinds` decides which kinds are).

upstream: none (the transition relation of the model) -/
def gen (s : State) : Kind → List (Event × State)
  | .deliver n =>
    match (s.node n).inbox with
    | d :: rest =>
      let node := { s.node n with inbox := rest }
      let out := deliver n node d s.budget.undigested
      let to (out : Out) := ({ action := .deliver n d, notes := out.notes },
        afterSync n d out (s.apply n out))
      -- The digests of two CIBs that the model has no difference between may differ by the order.
      let reordered := match d with
        | .msg src (.pong seq c) _ =>
          if s.budget.reorders = 0 || !sameDigest s.budget.undigested c node.cib then [] else
          let out := processPong node src seq c s.budget.undigested true
          if out.sends.isEmpty then [] else
          let (e, t) := to out
          [(e, { t with budget := { t.budget with reorders := t.budget.reorders - 1 } })]
        | _ => []
      if s.budget.moves = 0 then to out :: reordered else
        let refused := marksStay (s.node n) out (d matches .msg _ (.request (.transaction _)) _)
        let set (out : Out) (r : Bool) : Out := { out with node := { out.node with refused := r } }
        let moved := match d with
          | .msg src (.request (.transaction subs)) _ =>
            if (s.node n).refused then (movedTransactions (s.node n).cib subs).map fun c =>
              let (e, t) := to { set out false with
                node := { out.node with cib := c, refused := false },
                notes := [.applied src c.version] }
              (e, { t with budget := { t.budget with moves := t.budget.moves - 1 } })
            else []
          | _ => []
        to (set out refused) :: (moved ++ reordered)
    | [] => []
  | .order n => [({ action := .order n }, s.order n)]
  | .modify n k v =>
    let s := { s with requests := s.requests + 1,
                      budget := { s.budget with modifies := s.budget.modifies - 1 } }
    [({ action := .modify n k v },
      s.apply n { node := s.node n, sends := [(none, .request (.modify k v))] })]
  | .replace n k v b =>
    let c := replacement (s.node n) k v b
    let s := { s with requests := s.requests + 1,
                      budget := { s.budget with replaces := s.budget.replaces - 1 } }
    [({ action := .replace n k v b },
      s.apply n { node := s.node n, sends := [(none, .request (.replace c))] })]
  | .daemon n i =>
    match s.budget.daemon[i]?.bind id with
    | some r =>
      -- Each entry is made once: it becomes none, keeping the indices of the others.
      let s := { s with requests := s.requests + 1,
                        budget := { s.budget with daemon := s.budget.daemon.set i none } }
      [({ action := .daemon n r },
        s.apply n { node := s.node n, sends := [(none, .request r)] })]
    | none => []
  | .reelect d =>
    -- The DC starts an election again, as when a client other than a daemon changed the nodes
    -- or status section: its part runs a full join anew, under whichever node wins.
    let s := { s with budget := { s.budget with reelections := s.budget.reelections - 1 } }
    [({ action := .reelect d }, s.unjoin (s.partOf d))]
  | .ping n =>
    let s := { s with budget := { s.budget with pings := s.budget.pings - 1 } }
    [({ action := .ping n }, s.apply n (pingTimer (s.node n)))]
  | .write n =>
    let node := writeDisk (s.node n)
    -- Only a write that changes the version on disk is noted (`Note.wrote`).
    let notes := if node.disk.version == (s.node n).disk.version then [] else
      [Note.wrote node.disk.version]
    [({ action := .write n, notes }, s.setNode n node)]
  | .elect n =>
    let part := s.partOf n
    let s := { s with starting := s.starting.erase n }
    let s := part.foldl (fun s m => s.modifyNode m fun node =>
      { node with dc := m == n, join := none }) s
    let marks := if s.budget.takeoverMarks && (s.node n).pingSeq != 0 && !(s.node n).pingModified then
      [false, true] else [false]
    marks.map fun mark =>
      let s := s.modifyNode n fun node =>
        { node with primary := true, pingModified := node.pingModified || mark,
                    join := some { members := part.filter (!s.starting.contains ·) } }
      ({ action := .elect n, notes := [.setDc n] },
        { s with unjoined := s.unjoined.filter (!part.contains ·) })
  | .demote n => [({ action := .demote n }, s.modifyNode n fun node => { node with primary := false })]
  | .answer n d =>
    [({ action := .answer n d, notes := [.answered d] }, s.modifyNode n fun node =>
      { node with answers := node.answers ++ [(d, node.cib.version)] })]
  | .offer d m =>
    match (s.node d).join, s.offerVersion d m with
    | some j, some ver =>
      let j := { j with offered := j.offered ++ [(m, ver)], best := betterOffer d j.best m ver }
      let s := if s.budget.answers then s.modifyNode m fun node =>
        { node with answers := node.answers.eraseP (·.1 == d) } else s
      [({ action := .offer d m, notes := [.offered d m] },
        s.modifyNode d fun node => { node with join := some j })]
    | _, _ => []
  | .finalize d =>
    match (s.node d).join with
    | some j =>
      -- The DC asks for the CIB of the best offer, its own when no node offered.
      let host := (j.best.map (·.1)).getD d
      let e : Event := { action := .finalize d, notes := [.finalized d host] }
      -- A best offer from a node that has left since: the sync from it fails and the DC
      -- starts the join again (`finalize_sync_callback`), here as a new full join.
      if host != d && !((s.partOf d).contains host && s.running host) then
        [(e, s.unjoin (s.partOf d))]
      else (e, s.apply d (finalize d (s.node d) j (s.held d))) ::
        -- Its CIB manager may act on the request later (`syncLate`).
        if s.budget.lateSyncs != 0 then
          let s := { s with budget := { s.budget with lateSyncs := s.budget.lateSyncs - 1 } }
          [(e, s.modifyNode d fun node =>
            { node with
              join := some { j with finalized := true,
                                    syncFrom := if host == d then j.syncFrom else some host },
              lateSyncs := node.lateSyncs ++ [host] })]
        else []
    | none => []
  | .syncLate d =>
    -- The DC's CIB manager acts on the oldest request to sync: it sends its CIB, as it is now, to
    -- all, or forwards the request to the node asked.
    let n := s.node d
    match n.lateSyncs with
    | host :: rest =>
      let m := if host == d then Msg.replace n.cib else .syncToAll host (s.held d)
      [({ action := .syncLate d }, s.apply d { node := { n with lateSyncs := rest },
                                               sends := [(none, m)] })]
    | [] => []
  | .reoffer d n =>
    let s := { s with budget := { s.budget with reoffers := s.budget.reoffers - 1 } }
    let s := { s with starting := s.starting.erase n }
    [({ action := .reoffer d n }, s.modifyNode d fun node =>
      { node with join := node.join.map (·.offerOne d n true) })]
  | .crash n =>
    let rest := (s.partOf n).erase n
    (s.cuts rest [n]).map fun (t, dr) =>
      let t := t.leave n
      let t := t.setNode n { status := .down, cib := (t.node n).disk, disk := (t.node n).disk }
      let t := (t.afterLoss rest).forgetHeld [rest]
      ({ action := .crash n, dropped := dr },
       { t with budget := { t.budget with crashReboot := t.budget.crashReboot - 1 },
                starting := t.starting.erase n })
  | .boot n part offers =>
    let joined := insertNode n part
    let s := { s with parts := normParts ((s.parts.erase part) ++ [joined]) }
    let s := s.enqueue part .change
    let s := s.setNode n (startFromDisk (s.node n).disk)
    -- With `some true`, the DC offers a join to the node and to itself again (the node's request
    -- to join, `do_dc_join_offer_one` with a message); with `some false`, only to the node (the
    -- change of membership, `do_dc_join_offer_one` without one: offers to unconfirmed nodes
    -- only); with `none`, to neither yet, as the node's controller does not run (`starting`).
    let s := if offers.isNone then { s with starting := insertNode n s.starting } else s
    let s := if part.any s.unjoined.contains then s.unjoin joined else
      match s.dcOf part, offers with
      | some d, some reoffer => s.modifyNode d fun node => match node.join with
        | some j => { node with join := some (j.offerOne d n reoffer) }
        | none => { node with join := some { members := if reoffer then sortNodes [d, n] else [n] } }
      | some _, none => s
      | none, _ => s.unjoin joined
    [({ action := .boot n part offers }, s)]
  | .partition part g =>
    let h := part.filter (!g.contains ·)
    (s.cuts2 g h).map fun (s, dr) =>
      let s := { s with parts := normParts ((s.parts.erase part) ++ [g, h]),
                        budget := { s.budget with partition := s.budget.partition - 1 } }
      let s := (s.enqueue g .change).enqueue h .change
      ({ action := .partition part g, dropped := dr },
       ((s.afterLoss g).afterLoss h).forgetHeld [g, h])
  | .merge a b offers =>
    let carries := s.carriesOn a b
    let joined := sortNodes (a ++ b)
    let s := { s with parts := normParts ((s.parts.erase a).erase b ++ [joined]) }
    let s := s.enqueue joined .change
    let e : Event := { action := .merge a b offers }
    match offers, carries with
    | none, _ => [(e, s.unjoin joined)]
    | some reoffer, some (d, new) =>
      -- The DC carries on and offers a join to the nodes that appeared (and with `reoffer` to
      -- itself again, as in `boot`), which are unjoined no more.
      let join (j : Option Join) := new.foldl (fun j n => match j with
        | some j => some (j.offerOne d n reoffer)
        | none => some { members := if reoffer then sortNodes [d, n] else [n] }) j
      [(e, { s.modifyNode d fun node => { node with join := join node.join } with
        unjoined := s.unjoined.filter (!new.contains ·)
        starting := s.starting.filter (!new.contains ·) })]
    | some _, none => []

/-- Every event enabled in `s`, with the state it leads to.

upstream: none (the transition relation of the model) -/
def next (bounds : Bounds) (s : State) : List (Event × State) :=
  (kinds bounds s).flatMap (gen s)

/-- The transition system of a cluster within `bounds`.

upstream: none (the transition system of the model) -/
def system (bounds : Bounds) : Explore.System State Event where
  init := [initial bounds]
  next := next bounds

/-- Whether the cluster has settled: every running node has nothing to process or to send,
no node is unjoined, no join is unfinished and no copy a join asked for is to be taken, so
that only a new request, timer or fault can change it (a pending write to disk changes only the disk).

upstream: none (the model's notion of a settled cluster) -/
def State.settled (s : State) : Bool :=
  s.unjoined.isEmpty && s.nodes.all fun n => n.status != .running ||
    (n.inbox.isEmpty && n.outbox.isEmpty && n.lateSyncs.isEmpty && match n.join with
      | some j => j.finalized
      | none => true)

/-- The CIBs of the running nodes of each part, in the order of the parts and of their
nodes: what a statement about the agreement of the copies observes.

upstream: none (the model's observation of the CIBs) -/
def State.cibs (s : State) : List (List (NodeId × Cib)) :=
  s.parts.map fun p => p.filter s.running |>.map fun m => (m, (s.node m).cib)

/-- Whether the running nodes of every part hold the same CIB.

upstream: none (the model's observation of the CIBs) -/
def State.agree (s : State) : Bool :=
  s.cibs.all fun p => match p with
    | [] => true
    | (_, c) :: rest => rest.all (·.2 == c)

end PcmkVerif.Model.Cib
