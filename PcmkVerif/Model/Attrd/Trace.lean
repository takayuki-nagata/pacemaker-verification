-- SPDX-License-Identifier: GPL-2.0-or-later
import PcmkVerif.Model.Validate
import PcmkVerif.Model.Attrd.Cluster

/-!
# Traces of the attribute manager

What a run of the test bed shows of the attribute managers, as the model can say it: for
every node, the sequence of its attribute manager's log lines that the model follows (one
`Obs` each, in the node's order), and one more sequence of the faults the driver injected.
Each observation carries the time it was logged, in milliseconds; a fault carries the span of
time in which it took effect (`Timed.span`): the driver needs a moment to inject it, and the
nodes that stay together go on exchanging messages until corosync notices the loss.

A transition of the model makes the observations of `project`: the notes its handler logged
(`Note`, among them every message it queued for the process group), the delivery it processed
(the message's arrival, `Verified ... CPG message`, then `Processed <task> request from peer`
unless it is a vote or a no-vote; or a peer that joined or left the process group), the client
request it took, or the fault it is. Some transitions make none (corosync ordering a message,
a node joining the process group): the trace does not constrain them, but the order in which
corosync ordered the messages shows in the order of their arrivals. A query (`Query arrived from`, with the
reply) is not a transition: it is checked against the values the node holds.

The monitor (`validator`) consumes the observations of every transition, in order, from the
sequences they belong to (except that a run of values, which Pacemaker logs in the order of
a hash table, matches in any order within the run: `Config.matchWindow`). Across sequences
it keeps the order of the times at which the steps began, that is, of the first observation of
each: a step may be taken only when no sequence still has an observation logged more than a
millisecond before that (`Config.inOrder`), as times are cut to milliseconds, or a fault that
had taken effect by then. The later
observations of a step are not compared: a handler may take several milliseconds, while other
nodes take steps of their own. The steps of a run, ordered by when they began, are a run, as
what a step receives was sent by a step that began before it. (This takes the first line of a
step for its beginning: a delivery begins with the message's arrival, and the queueing of a
message is a line of the step that sends it, so no step sends before its first line.) The order
is looser than the real one: a message may seem to be received before the line that shows it
was sent, though not before that step began. The trace's values are strings: the model's clients set the numbers of
those strings (`Trace.labels`, ignoring case, as
Pacemaker compares values), and the monitor compares values through that table. This is
looser than Pacemaker for the answers to queries: an unchanged value keeps the case it was
first set with, which the monitor does not check. It learns
which request of the trace is which request of the model when it consumes a client's
request. A fault of the trace that changes nothing in the model's state is consumed without a
transition (`Config.idleFaults`): the kill of a node whose attribute manager is already down,
say, or parts of corosync's membership merging when the running attribute managers are in one.

What the reducer of the test bed's traces must bridge, and what makes a trace rejected
rather than accepted wrongly:

* a partition's groups are those of the attribute managers' process group that split, and
  one merge of the model stands for each `merge`: the reducer passes the driver's groups of
  corosync nodes on as they are, so a partition while a node's manager is down or a node is
  already apart is rejected, as is a new membership that joins three parts at once, or one
  that joins a node without a manager to one of two parts (the model would merge the two);
* the span of a crash or a hang is also that of the faulty node: a step of that node within it
  would be accepted, though the node was dead or frozen;
* after a confirmation timeout, the model's client closes its connection in the same step: lines
  that the node logs between the two make the trace rejected;
* a step with undefined behaviour (`Out.ub`) logs what came before that, the queueing of
  messages included, and sends nothing, though Pacemaker may have sent what came before it:
  traces where a peer received that are rejected;
* a node's attribute manager may be killed, or its node crash, in the middle of a step: the
  trace may then stop after any of the step's observations of that node but the last (after
  the first, at least), if the monitor cannot consume them all and the crash or kill comes
  within a second (`cutWindow`) of the last it shows (`Config.consumeCut`); an attribute
  manager that stops by itself (`Timed.stopped`) cuts off no step. The node is then cut
  off: until a crash of its node or a kill of its manager, no transition with an observation of
  the node may be taken, and a trace does not end with a node cut off. The model's step still
  has all its effects (the crash then discards what the node had not sent), so a peer may
  receive what the step would have sent after its cut, though the trace shows that the step did
  not get that far. Where the cut comes in the middle of a run of values, the trace shows any of
  them, in the order of the hash table (`cutRun`). If Pacemaker had failed to handle a value that
  the trace does not show, or to start an election after one it shows, the trace would be
  accepted all the same;
* the line of a client's request does not show the write delay it sets: the reducer takes it
  from the driver's command;
* the line of a message queued shows only the start of its payload, and so not always the state of
  the sender's election that the payload has: confirmations and sync responses do, updates of
  clients hardly ever. A state that the trace does not show goes with any
  (`Obs.vague`), and none is compared in a run of values in which an election starts, as the order
  of the hash table decides which messages come before it (`hideElection`);
* the line of a message's arrival does not show its kind: the reducer takes it from the
  sender's line of the message, by the sender's node, process and number for it. A node's
  attribute manager may have the same process ID after a reboot, so the line must be one
  queued before the arrival, for the receiver or for all, by the sender's process that began
  last by the receiver's latest line, before the arrival, saying that the sender's manager
  joined, and before the sender's next process began (without such a line, by any process).
  An arrival that no such line explains, or more than one, makes the run unsupported, and so
  does a `Processed` line from a peer without the arrival before it;
* a manager that is shutting down receives updates without processing them (no `Processed`
  line), and the log does not show when it began to shut down: such a trace is rejected.
-/

namespace PcmkVerif.Model.Attrd

open PcmkVerif.Model.Validate

/-- The task of a message between attribute managers, as `Processed <task> request` names
it.

upstream: daemons/attrd/attrd_messages.c:attrd_handle_request @ Pacemaker-2.1.11 -/
inductive Task where
  | update
  | updateBoth
  | updateDelay
  | syncResponse
  | confirm
  deriving BEq, Hashable, Repr, DecidableEq

/-- What a client's request sets: a value (`attrd_updater -U` or `-D`), a value and a write
delay in seconds (`-B`), or only a delay (`-Y`).

upstream: daemons/attrd/attrd_messages.c:handle_update_request @ Pacemaker-2.1.11 -/
inductive ClientOp where
  | update
  | both (delay : Nat)
  | delay (delay : Nat)
  deriving BEq, Hashable, Repr, DecidableEq

/-- One observation, with values of type `V` (`Option Val` from the model, `Option String`
from a trace) and the numbers of requests (the model's, or those the trace gives).

* `set`, `same`, `kept` (each with the peer whose message it was), `newWriter`, `otherWriter`,
  `lostWriter`, `lostVoter`, `electionStarted`, `syncTo`, `protocolTo`, `delay`, `alert`, `timedOut`, `gaveUp`, `won`, `voteStarted`, `counted`,
  `waiting`, `electionTimedOut`, `presumed`: the notes (`Note`);
* `processed`: the node processed a message with that task from a peer;
* `peer`: a peer joined (`Node <peer> is now a peer`) or left (`is no longer a peer`);
* `client`: a client's request, from the driver's command and the line `Broadcasting`:
  `writer` is whether the line says ` (writer)`, or none when nothing was broadcast (only
  a delay, for an unknown attribute);
* `crash`, `daemonCrash`, `hang`, `resume`, `partition`, `merge`: the driver's faults (the
  groups of a partition, each sorted, sorted by their first node);
* `query`: a query's reply, of the values of `attr` (on `host` only, if given);
* `sent`: the node queued a message of that kind for its process group, to one node or to all
  (a note, `Note.sent`), with the state of its election: `none` for a vote or a no-vote, and in a
  trace also where the line, which shows only the start of the message, does not reach it;
* `delivered`: a message of that kind from `src` (the node itself included) reached the node
  and passed the library's checks (`Verified ... CPG message <id> from ...`): the reducer
  learns its kind from the sender's line of it, by the sender's number for the message.

upstream: none (the observations trace validation compares; the notes are traced) -/
inductive Obs (V : Type) where
  | set (attr : AttrId) (host : NodeId) (old new : V) (peer : NodeId)
  | same (attr : AttrId) (host : NodeId) (value : V) (peer : NodeId)
  | kept (attr : AttrId) (host : NodeId) (mine theirs : V) (peer : NodeId)
  | processed (task : Task) (peer : NodeId)
  | peer (node : NodeId) (joined : Bool)
  | client (request : Nat) (attr : AttrId) (host : NodeId) (value : V)
      (wait : Option SyncPoint) (op : ClientOp) (writer : Option Bool)
  | alert (request : Nat) (syncPoint : SyncPoint)
  | timedOut (request : Nat)
  | gaveUp (left : Nat)
  | won
  | newWriter (peer : NodeId)
  | otherWriter (peer : NodeId)
  | lostWriter (peer : NodeId)
  | lostVoter (peer : NodeId)
  | electionStarted
  | voteStarted (round : Nat)
  | counted (peer : NodeId) (round : Nat) (noVote : Bool) (result : Count)
  | waiting (missing members : Nat)
  | electionTimedOut
  | presumed (peer : NodeId)
  | syncTo (peer : Option NodeId)
  | protocolTo (peer : Option NodeId)
  | delay (attr : AttrId) (delay : Nat)
  | crash (node : NodeId)
  | daemonCrash (node : NodeId)
  | hang (node : NodeId)
  | resume (node : NodeId)
  | partition (groups : List (List NodeId))
  | merge
  | query (attr : AttrId) (host : Option NodeId) (values : List (NodeId × V))
  | sent (dest : Option NodeId) (kind : MsgKind) (election : Option Election)
  | delivered (src : NodeId) (kind : MsgKind)
  deriving BEq, Hashable, Repr

/-- An observation with the time it was logged, in milliseconds. What it shows happened
between `t` and `t + span`: `span` is 0 for a line of a log, and for a fault reaches from when
the driver began to inject it to when it had taken effect. `stopped` marks a `daemonCrash`
that is an attribute manager stopping by itself (the reducer's `shutdown`), not a kill: it
leaves from its main loop, and cuts off no step (`Config.consumeCut`).

upstream: none (the observations trace validation compares) -/
structure Timed where
  t : Nat
  span : Nat := 0
  obs : Obs (Option String)
  stopped : Bool := false
  deriving BEq, Hashable, Repr

/-- A trace: the number of nodes and of attributes besides `#attrd-protocol` (attribute 0),
the string of the protocol version, and the sequences: one per node, then the driver's.

upstream: none (the observations trace validation compares) -/
structure Trace where
  nodes : Nat
  attrs : Nat
  protocol : String
  seqs : List (List Timed)
  deriving Repr

/-- The values of a trace, numbered: the protocol version is `protocolVersion`, and the
other strings that client requests set, ignoring case (as Pacemaker compares values), get
the numbers from 1 in the order they come.

upstream: none (the observations trace validation compares) -/
def Trace.labels (tr : Trace) : List (Val × String) :=
  let protocol := tr.protocol.toLower
  let strings := (tr.seqs.flatten.filterMap fun o => match o.obs with
    | .client _ _ _ (some v) _ _ _ => some v.toLower
    | _ => none).eraseDups.filter (· != protocol)
  (protocolVersion, protocol) :: strings.zipIdx.map fun (v, i) => (i + 1, v)

/-- The bounds of the model for a trace: its nodes and attributes, the values its client
requests set, and as many client requests and faults of each kind as it shows.

upstream: none (the observations trace validation compares) -/
def Trace.bounds (tr : Trace) : Bounds :=
  let all := tr.seqs.flatten.map (·.obs)
  let count (p : Obs (Option String) → Bool) := (all.filter p).length
  let set := all.filterMap fun | .client _ _ _ (some v) _ _ _ => some v.toLower | _ => none
  { nodes := tr.nodes, attrs := tr.attrs,
    values := (tr.labels.filter fun (_, v) => set.contains v).map (·.1),
    clientOps := count fun | .client _ _ _ _ _ (.delay _) _ => false | .client .. => true | _ => false,
    delayOps := count fun | .client _ _ _ _ _ (.delay _) _ => true | _ => false,
    delays := (all.filterMap fun
      | .client _ _ _ _ _ (.delay d) _ | .client _ _ _ _ _ (.both d) _ => some d
      | _ => none).eraseDups,
    crashReboot := count fun | .crash _ => true | _ => false,
    daemonCrash := count fun | .daemonCrash _ => true | _ => false,
    giveUps := count fun | .gaveUp _ => true | _ => false,
    hang := count fun | .hang _ => true | _ => false,
    partition := count fun | .partition _ => true | _ => false }

/-- The task of a message, if its processing is logged as that of a request (a vote or a
no-vote is none: what came of it is a note, `Count`).

upstream: daemons/attrd/attrd_corosync.c:attrd_peer_message @ Pacemaker-2.1.11 -/
def Msg.task : Msg → Option Task
  | .update (.delay ..) .. => some .updateDelay
  | .update (.both ..) .. => some .updateBoth
  | .update .. => some .update
  | .syncResponse .. => some .syncResponse
  | .confirm .. => some .confirm
  | .vote _ | .noVote _ => none

/-- The observation of a note (`broadcast` makes the `client` observation instead).

upstream: none (the observations of the notes) -/
def Note.obs : Note → Option (Obs (Option Val))
  | .set a h o n p => some (.set a h o n p)
  | .same a h v p => some (.same a h v p)
  | .kept a h m t p => some (.kept a h m t p)
  | .newWriter p => some (.newWriter p)
  | .otherWriter p => some (.otherWriter p)
  | .lostWriter p => some (.lostWriter p)
  | .lostVoter p => some (.lostVoter p)
  | .electionStarted => some .electionStarted
  | .voteStarted r => some (.voteStarted r)
  | .counted p r nv x => some (.counted p r nv x)
  | .waiting k m => some (.waiting k m)
  | .electionTimedOut => some .electionTimedOut
  | .presumed p => some (.presumed p)
  | .syncTo p => some (.syncTo p)
  | .protocolTo p => some (.protocolTo p)
  | .delay a d => some (.delay a d)
  | .alert r sp => some (.alert r sp)
  | .timedOut r => some (.timedOut r)
  | .gaveUp k => some (.gaveUp k)
  | .won => some .won
  | .sent d k e => some (.sent d k e)
  | .broadcast _ => none

/-- What a transition from `s` makes observable, with the sequence of each observation
(the driver's is `driver`). A delivery of a message shows its arrival first; its `Processed`
line follows the handler's notes, but comes before the confirmation the handler sends last
(`attrd_peer_message` confirms after `attrd_handle_request` has logged it).

upstream: none (the observations trace validation compares; the order of the confirmation:
daemons/attrd/attrd_corosync.c:attrd_peer_message @ Pacemaker-2.1.11) -/
def project (driver : Nat) (s : State) (e : Event) : List (Nat × Obs (Option Val)) :=
  let notes (n : NodeId) := e.notes.filterMap fun x => x.obs.map (n, ·)
  let writer : Option Bool := e.notes.findSome? fun | .broadcast w => some w | _ => none
  let id := s.requests.length + 1
  match e.action with
  | .deliver n (.msg src m _) =>
    let processed := (m.task.map fun t => (n, .processed t src)).toList
    -- `Processed` is logged when the request has been handled, before it is confirmed
    let ns := notes n
    let body := match ns.getLast? with
      -- as in C, only a message other than a confirmation is confirmed, and to its sender
      | some (_, .sent (some p) .confirm _) => if p == src && m.task != some .confirm
          then ns.dropLast ++ processed ++ ns.getLast?.toList else ns ++ processed
      | _ => ns ++ processed
    (n, .delivered src m.kind) :: body
  | .deliver n (.joined p) => (n, .peer p true) :: notes n
  | .deliver n (.lost p) => (n, .peer p false) :: notes n
  | .update n a h v w => (n, .client id a h v w .update writer) :: notes n
  | .updateBoth n a h v d w => (n, .client id a h v w (.both d) writer) :: notes n
  | .updateDelay n a h d w => (n, .client id a h none w (.delay d) writer) :: notes n
  | .timeout n _ | .giveUp n _ | .electionTimeout n | .dampen n _ | .connect n | .start n => notes n
  | .order _ | .boot .. | .exit _ => []
  | .crash n => [(driver, .crash n)]
  | .daemonCrash n => [(driver, .daemonCrash n)]
  | .hang n => [(driver, .hang n)]
  | .resume n => [(driver, .resume n)]
  | .partition part g => [(driver, .partition (normParts [g, part.filter (!g.contains ·)]))]
  | .merge .. => [(driver, .merge)]

/-- How far the monitor has consumed each sequence, which request of the trace is which
request of the model, which string (in lower case) each value of the model stands for
(`Trace.labels`, fixed for a trace), and which nodes are cut off (`consumeCut`).

upstream: none (the monitor of trace validation) -/
structure Config where
  pos : List Nat
  reqs : List (Nat × Nat) := []
  labels : List (Val × String) := []
  /-- The nodes whose last step was cut off by a crash still to come (`consumeCut`). -/
  cut : List NodeId := []
  deriving BEq, Repr

/-- The hash of a configuration, without `labels`, which never changes in a search, and `reqs`, which
`pos` nearly determines (only the order of requests made at almost the same time is open):
configurations that differ only in these have the same hash, which costs a search only a comparison.

upstream: none (for the sets of configurations of the searches) -/
def Config.hashShort (c : Config) : UInt64 := mixHash (hash c.pos) (hash c.cut)

instance : Hashable Config := ⟨Config.hashShort⟩

/-- Whether a value of the model is the value of the trace.

upstream: none (the monitor of trace validation) -/
def Config.val (c : Config) : Option Val → Option String → Bool
  | none, none => true
  | some x, some y => c.labels.lookup x == some y.toLower
  | _, _ => false

/-- Whether the trace's request `r` is the model's request `m`.

upstream: none (the monitor of trace validation) -/
def Config.req (c : Config) (m r : Nat) : Bool := c.reqs.lookup r == some m

/-- Match an observation of the model with one of the trace, learning what a client's
request tells. The state of the sender's election is compared where both have one.

upstream: none (the monitor of trace validation) -/
def Config.unify (c : Config) : Obs (Option Val) → Obs (Option String) → Option Config
  | .set a h o n p, .set a' h' o' n' p' =>
    if a == a' && h == h' && p == p' && c.val o o' && c.val n n' then some c else none
  | .same a h v p, .same a' h' v' p' =>
    if a == a' && h == h' && p == p' && c.val v v' then some c else none
  | .kept a h m t p, .kept a' h' m' t' p' =>
    if a == a' && h == h' && p == p' && c.val m m' && c.val t t' then some c else none
  | .client m a h v w d wr, .client r a' h' v' w' d' wr' =>
    if a == a' && h == h' && w == w' && d == d' && wr == wr' &&
        !(c.reqs.any fun (r₀, m₀) => r₀ == r || m₀ == m) then
      if c.val v v' then some { c with reqs := (r, m) :: c.reqs } else none
    else none
  | .alert m sp, .alert r sp' => if c.req m r && sp == sp' then some c else none
  | .timedOut m, .timedOut r => if c.req m r then some c else none
  | .gaveUp k, .gaveUp k' => if k == k' then some c else none
  | .processed t p, .processed t' p' => if t == t' && p == p' then some c else none
  | .peer p j, .peer p' j' => if p == p' && j == j' then some c else none
  | .won, .won | .electionStarted, .electionStarted | .electionTimedOut, .electionTimedOut
  | .merge, .merge => some c
  | .voteStarted r, .voteStarted r' => if r == r' then some c else none
  | .counted p r nv x, .counted p' r' nv' x' =>
    if p == p' && r == r' && nv == nv' && x == x' then some c else none
  | .waiting k m, .waiting k' m' => if k == k' && m == m' then some c else none
  | .newWriter p, .newWriter p' | .otherWriter p, .otherWriter p'
  | .lostWriter p, .lostWriter p' | .lostVoter p, .lostVoter p'
  | .crash p, .crash p' | .daemonCrash p, .daemonCrash p'
  | .hang p, .hang p' | .resume p, .resume p'
  | .presumed p, .presumed p' =>
    if p == p' then some c else none
  | .delay a d, .delay a' d' => if a == a' && d == d' then some c else none
  | .syncTo p, .syncTo p' | .protocolTo p, .protocolTo p' => if p == p' then some c else none
  | .partition g, .partition g' => if g == g' then some c else none
  | .sent d k e, .sent d' k' e' =>
    if d == d' && k == k' && (e.isNone || e'.isNone || e == e') then some c else none
  | .delivered p k, .delivered p' k' => if p == p' && k == k' then some c else none
  | _, _ => none

/-- A trace with what the monitor looks up at every step: what is left of each sequence from each
position on. `Trace.index` makes it, once for a search.

upstream: none (the monitor of trace validation) -/
structure Indexed extends Trace where
  rests : Array (Array (List Timed))

/-- The trace with its index.

upstream: none (the monitor of trace validation) -/
def Trace.index (tr : Trace) : Indexed :=
  { tr with rests := allSuffixes tr.seqs }

-- A trace used as an indexed one is indexed at each such place: what looks up often takes an
-- `Indexed` or binds one.
instance : Coe Trace Indexed := ⟨Trace.index⟩

/-- What the monitor has not consumed yet of sequence `j`.

upstream: none (the monitor of trace validation) -/
def Config.rest (tr : Indexed) (c : Config) (j : Nat) : List Timed :=
  Validate.rest tr.rests j (c.pos.getD j 0)

/-- The next observation of sequence `j`.

upstream: none (the monitor of trace validation) -/
def Config.head (tr : Indexed) (c : Config) (j : Nat) : Option Timed :=
  (c.rest tr j).head?

/-- Whether a step that began at `t`, or a query at `t`, may be consumed now: no sequence
still has an observation that happened (`Timed.span`) more than a millisecond before.

upstream: none (the monitor of trace validation) -/
def Config.inOrder (tr : Indexed) (c : Config) (t : Nat) : Bool :=
  (List.range tr.seqs.length).all fun j => match c.head tr j with
    | some o => t ≤ o.t + o.span + 1
    | none => true

/-- Whether an observation may be logged out of the model's order within a run of values
(`set`, `same`, `kept`, `delay`, `electionStarted`, `voteStarted` and `sent`): a transition that
handles several values logs them in the order of a hash table (the sender's, for a sync
response), which the model does not follow, and an election starts, sending a vote, at the
first value that changed in that order, as a value of the node itself that is kept is broadcast
where it comes. This is looser than C: an election may also match before every value of its
run, though C logs it after the first value that changed, the change of an attribute's delay
may match after its values, and a message may match anywhere within the run it is in.

upstream: none (the monitor of trace validation) -/
def Obs.floats {V : Type} : Obs V → Bool
  | .set .. | .same .. | .kept .. | .delay .. | .electionStarted | .voteStarted _ | .sent .. => true
  | _ => false

/-- Whether the trace leaves open what the observation would show in full: a message sent
without the state of the sender's election.

upstream: none (the monitor of trace validation) -/
def Obs.vague {V : Type} : Obs V → Bool
  | .sent _ _ none => true
  | _ => false

/-- A run of observations that float (`Obs.floats`), without the states of the election in the
messages if an election starts in it: whether a message was sent before or after that depends on
the order of a hash table, which the model does not follow (`Obs.floats`). This is looser than C: a
message in such a run may also show a state that the sender had neither before nor after.

upstream: none (the monitor of trace validation) -/
def hideElection {V : Type} (run : List (Obs V)) : List (Obs V) :=
  if run.any (· matches .electionStarted) then
    run.map fun | .sent d k _ => .sent d k none | o => o
  else run

/-- Match `mine` with `theirs` as multisets. Each is matched with one of `theirs` that shows all it
could, if there is one, before one that is vague (`Obs.vague`): that one could go with others of
`mine` as well. (A safeguard: we know of no step of the model that sends messages in different
states within one run, but for those where an election starts, whose states are hidden.)

upstream: none (the monitor of trace validation) -/
def Config.matchBag (c : Config) (mine : List (Obs (Option Val)))
    (theirs : List (Obs (Option String))) : Option Config := do
  let (c, rest) ← mine.foldlM (init := (c, theirs)) fun (c, rest) m => do
    let fits o := (c.unify m o).isSome
    let i ← (rest.findIdx? fun o => fits o && !o.vague).or (rest.findIdx? fits)
    let c ← c.unify m (← rest[i]?)
    pure (c, rest.eraseIdx i)
  if rest.isEmpty then some c else none

/-- Match `mine` with `theirs`: each maximal run of observations that float
(`Obs.floats`) as a multiset (`hideElection`), against a run of the same length at the same place;
the others in order. (`fuel` bounds the runs; the length of `mine` is enough.)

upstream: none (the monitor of trace validation) -/
def Config.matchRuns (c : Config) :
    Nat → List (Obs (Option Val)) → List (Obs (Option String)) → Option Config
  | _, [], [] => some c
  | 0, _, _ => none
  | fuel + 1, mine, theirs => do
    let run := mine.takeWhile (·.floats)
    let run' := theirs.takeWhile (·.floats)
    if run.length != run'.length then none
    let c ← c.matchBag (hideElection run) run'
    match mine.drop run.length, theirs.drop run.length with
    | [], [] => some c
    | m :: ms, o :: os => (← c.unify m o).matchRuns fuel ms os
    | _, _ => none

/-- Match the observations one transition makes on one sequence with the next ones of the
trace (`matchRuns`).

upstream: none (the monitor of trace validation) -/
def Config.matchWindow (c : Config) (mine : List (Obs (Option Val))) (window : List Timed) :
    Option Config :=
  c.matchRuns (mine.length + 1) mine (window.map (·.obs))

/-- Consume the observations of a transition: on each sequence, as many as it makes
(`matchWindow`); then check the time of the first on each, when the step began. None has to
be of a node cut off (`consumeCut`); a crash of a node, or a kill of its attribute manager,
ends its cut.

upstream: none (the monitor of trace validation) -/
def Config.consume (tr : Indexed) (c : Config) (items : List (Nat × Obs (Option Val))) :
    Option Config := do
  if items.any fun (j, _) => c.cut.contains j then none
  let c := items.foldl (init := c) fun c (_, o) => match o with
    | .crash n | .daemonCrash n => { c with cut := c.cut.erase n }
    | _ => c
  let (c, ts) ← (items.map (·.1)).eraseDups.foldlM (init := (c, ([] : List Nat)))
    fun (c, ts) j => do
      let mine := (items.filter (·.1 == j)).map (·.2)
      let window := (c.rest tr j).take mine.length
      if window.length != mine.length then none
      let c ← c.matchWindow mine window
      pure ({ c with pos := c.pos.modify j (· + mine.length) },
        ts ++ (window.head?.map (·.t)).toList)
  if ts.all (c.inOrder tr) then some c else none

/-- How long after the last line of a step that it shows, in milliseconds, a crash or kill
may have cut the step off (`Config.consumeCut`): the handlers of the attribute manager do not
wait, so a step that shows no further line for longer than this did not get further.

upstream: none (the monitor of trace validation: an assumption on the time a handler takes) -/
def cutWindow : Nat := 1000

/-- Whether a node may log `o` of a run of observations that float (`Obs.floats`) when it has logged
`shown` of the run, `before` being what the model logs before `o` in it. The values of a message
come in any order, but what Pacemaker logs for one of them comes together: a change of its
attribute's delay first; the broadcast of the node's own value right after the line that it is
kept; and an election, with its start, its vote and its round, right after the change of a value or
of a delay that starts it. An election that a message's writer starts comes before the
values, and the broadcast of the values that a sync response did not have after all of them.

This is still looser than C: it does not notice that an election is missing which a change that the
trace shows should have started, and it lets the values of two attributes interleave.

upstream: daemons/attrd/attrd_corosync.c:attrd_peer_sync_response @ Pacemaker-2.1.11 (with
`update_attr_on_host`, `attrd_update_dampening`, `attrd_check_for_new_writer`,
`attrd_start_election_if_needed` and `election_vote`) -/
def Obs.mayFollow {V : Type} (o : Obs V) (before shown : List (Obs V)) : Bool :=
  let needs (p : Obs V → Bool) := !before.any p || shown.any p
  let start : Obs V → Bool := (· matches .electionStarted)
  let vote : Obs V → Bool := (· matches .sent _ .vote _)
  let round : Obs V → Bool := (· matches .voteStarted _)
  -- The own values kept whose broadcast is still to come.
  let owed := shown.countP (· matches .kept ..) - shown.countP (· matches .sent _ .update _)
  -- Whether nothing that comes together is unfinished, so that a next value may come: no broadcast,
  -- no election that started, and none that the message's writer starts.
  let ready := owed == 0 && (!shown.any start || shown.any round) &&
    (before.any start || !before.any vote || shown.any round)
  let value (a : AttrId) := ready && needs fun | .delay a' _ => a' == a | _ => false
  match o with
  | .set a .. | .same a .. | .kept a .. => value a
  | .delay .. => ready
  | .electionStarted => ready && needs fun x => (x matches .set .. | .delay ..)
  | .sent _ .vote _ => needs start
  | .voteStarted _ => needs vote
  | .sent _ .update _ => !before.any (· matches .kept ..) || 0 < owed
  | .sent _ .syncResponse _ => shown.length == before.length
  | _ => true

/-- The observations of a run of the model that float (`Obs.floats`) which the trace shows as
`theirs`, in that order, when the run was cut off after them: each another one of `run`, in an
order in which a node may log them (`Obs.mayFollow`). They come without the states of the
election that the run may not show in the model's order (`hideElection`), whether or not the trace
shows the election itself.

upstream: none (the monitor of trace validation) -/
def Config.cutRun (c : Config) (run : List (Obs (Option Val)))
    (theirs : List (Obs (Option String))) : Option (List (Obs (Option Val))) := do
  let run := hideElection run
  let (_, shown) ← theirs.foldlM (init := (run.zipIdx, [])) fun (rest, shown) o => do
    let x ← rest.find? fun (m, i) =>
      (c.unify m o).isSome && m.mayFollow (run.take i) shown
    pure (rest.erase x, shown ++ [x.1])
  pure shown

/-- The first observations `items` of a step on one sequence that the trace shows as `theirs`, when
the step was cut off after as many: the first ones in the model's order, except that within a
run of observations that float, `Config.cutRun` tells which.

upstream: none (the monitor of trace validation) -/
def Config.cutItems (c : Config) (items : List (Obs (Option Val)))
    (theirs : List (Obs (Option String))) : Option (List (Obs (Option Val))) :=
  let k := theirs.length
  let whole := items.take k
  if !(items[k]?.any (·.floats)) then some whole else
    let start := k - (whole.reverse.takeWhile (·.floats)).length
    (c.cutRun ((items.drop start).takeWhile (·.floats)) (theirs.drop start)).map
      (items.take start ++ ·)

/-- Consume the observations of a step of one node, cut off by a crash still to come: `k` of
them (`Config.cutItems`), for the greatest `k` (at least 1, less than all) for which `consume` can,
leaving the node cut off. The driver's next crash of the node or stop of its attribute
manager must be a crash or a kill (not `Timed.stopped`); it must not have ended
(`Timed.span`) more than a millisecond before the last of the `k`, must have begun within
`cutWindow` after it, and before the node's next observation, if any. (The order of the
steps, `Config.inOrder`, also requires part of this.) A step whose observations `consume` can
take whole is not cut (`validatorWith`), nor a fault, nor a transition with observations of
several sequences.

upstream: none (the monitor of trace validation: an attribute manager killed while it
handles an event, as by fencing) -/
def Config.consumeCut (tr : Indexed) (c : Config) (items : List (Nat × Obs (Option Val))) :
    Option Config :=
  match (items.map (·.1)).eraseDups with
  | [j] => do
    if j ≥ tr.nodes then none
    let crash ← (c.rest tr tr.nodes).find? fun o =>
      o.obs == .crash j || o.obs == .daemonCrash j
    if crash.stopped then none
    let rest := c.rest tr j
    ((List.range items.length).reverse.filter (0 < ·)).findSome? fun k => do
      let last ← rest[k - 1]?
      if last.t > crash.t + crash.span + 1 || crash.t > last.t + cutWindow ||
          (rest[k]?.any fun o => o.t < crash.t) then none
      let shown ← c.cutItems (items.map (·.2)) ((rest.take k).map (·.obs))
      (c.consume tr (shown.map (j, ·))).map fun c => { c with cut := insertSorted j c.cut }
  | _ => none

/-- The values of `attr` that node `n` would report to a query, sorted by node: none when
it does not know the attribute; for one `host`, that node, with no value when it has none;
else every node it holds an entry for.

upstream: daemons/attrd/attrd_ipc.c:build_query_reply @ Pacemaker-2.1.11 -/
def State.reply (s : State) (n : NodeId) (attr : AttrId) (host : Option NodeId) :
    List (NodeId × Option Val) :=
  let node := s.node n
  if !node.attrs.contains attr then []
  else match host with
    | some h => [(h, (findEntry node.values attr h).bind (·.current))]
    | none => (node.values.filter (·.attr == attr)).map fun e => (e.host, e.value.current)

/-- Sort the values of a query's reply by node (the reply lists them in the order of a hash
table).

upstream: none (the monitor of trace validation) -/
def sortReply {V : Type} (vs : List (NodeId × V)) : List (NodeId × V) :=
  vs.foldr (insertBy (·.1)) []

/-- The queries that can be consumed now: the next observation of a node that is a query
its values answer.

upstream: none (the monitor of trace validation) -/
def Config.queries (tr : Indexed) (c : Config) (s : State) : List Config :=
  (List.range tr.nodes).filterMap fun n => do
    if c.cut.contains n then none
    let o ← c.head tr n
    let .query a h vs := o.obs | none
    let mine := s.reply n a h
    let vs := sortReply vs
    if mine.length == vs.length &&
        (mine.zip vs).all (fun ((h₁, v₁), (h₂, v₂)) => h₁ == h₂ && c.val v₁ v₂) &&
        c.inOrder tr o.t
    then some { c with pos := c.pos.modify n (· + 1) } else none

/-- The driver's next observation, consumed without a transition, if it is a fault that changes
nothing in the state: a crash or a hang of a node whose attribute manager is down, or its
resuming (the manager starts in a later step, `boot`), and a merge when the running attribute
managers are in one part (corosync's nodes merge, whether they run one or not). A crash or
kill ends the node's cut (`consumeCut`), as in `consume`.

upstream: none (the monitor of trace validation) -/
def Config.idleFaults (tr : Indexed) (c : Config) (s : State) : List Config :=
  match c.head tr tr.nodes with
  | some o =>
    let idle := match o.obs with
      | .crash n | .daemonCrash n | .hang n | .resume n => (s.node n).status = .down
      | .merge => s.parts.length ≤ 1
      | _ => false
    let cut := match o.obs with
      | .crash n | .daemonCrash n => c.cut.erase n
      | _ => c.cut
    if idle && c.inOrder tr o.t then [{ c with pos := c.pos.modify tr.nodes (· + 1), cut }]
    else []
  | none => []

/-- The client request that the next observation of node `n` shows, as a kind of event the
bounds allow.

upstream: none (the monitor of trace validation) -/
def Config.client (b : Bounds) (tr : Indexed) (c : Config) (s : State) (n : NodeId) :
    Option Kind := do
  let o ← c.head tr n
  let .client _ a h v w op _ := o.obs | none
  if !s.running n || a == 0 || a > b.attrs || h ≥ b.nodes then none
  let value : Option (Option Val) := match v with
    | none => some none
    | some v => (c.labels.find? (·.2 == v.toLower)).map (some ·.1)
  match op with
  | .delay d => if s.budget.delayOps == 0 then none else some (.updateDelay n a h d w)
  | .both d => if s.budget.clientOps == 0 then none else value.map (.updateBoth n a h · d w)
  | .update => if s.budget.clientOps == 0 then none else value.map (.update n a h · w)

/-- The client requests that the next observations of the nodes show, as kinds of events the
bounds allow, in the order of `clientKinds`.

upstream: none (the monitor of trace validation) -/
def Config.clients (b : Bounds) (tr : Indexed) (c : Config) (s : State) : List Kind :=
  let clients := (List.range tr.nodes).filterMap (c.client b tr s)
  clients.filter (· matches .update ..) ++
    clients.filter (· matches .updateBoth ..) ++ clients.filter (· matches .updateDelay ..)

/-- Whether a kind of event, other than a client's request, may consume the next observations:
a timeout, a connection or start, or a fault only when its sequence's next observation is one; the
end of a write delay, which starts an election, only when the next observation floats
(`Obs.floats`), as all that it logs does, so that any of it may come first.

upstream: none (the monitor of trace validation) -/
def Config.worth (tr : Indexed) (c : Config) : Kind → Bool
  | .timeout n _ => (c.head tr n).any fun o => (o.obs matches .timedOut _)
  | .giveUp n _ => (c.head tr n).any fun o => (o.obs matches .gaveUp _)
  | .electionTimeout n => (c.head tr n).any fun o => (o.obs matches .electionTimedOut)
  | .dampen n _ => (c.head tr n).any (·.obs.floats)
  | .connect n => (c.head tr n).any fun o => o.obs == .protocolTo (some n)
  | .start n => (c.head tr n).any fun o => o.obs == .protocolTo none
  | .crash n => (c.head tr tr.nodes).any fun o => o.obs == .crash n
  | .daemonCrash n => (c.head tr tr.nodes).any fun o => o.obs == .daemonCrash n
  | .hang n => (c.head tr tr.nodes).any fun o => o.obs == .hang n
  | .resume n => (c.head tr tr.nodes).any fun o => o.obs == .resume n
  | .partition .. => (c.head tr tr.nodes).any fun o => (o.obs matches .partition _)
  | .merge .. => (c.head tr tr.nodes).any fun o => (o.obs matches .merge)
  | .deliver _ | .order _ | .boot .. | .exit _ | .update .. | .updateBoth .. | .updateDelay .. => true

/-- The `k`-th (from 0) delivery among `os`: an observation of a message's arrival
(`delivered`) or of a peer that joined or left (`peer`).

upstream: none (the monitor of trace validation) -/
def nthDelivery : Nat → List Timed → Option (Obs (Option String))
  | _, [] => none
  | k, o :: os =>
    if o.obs matches .delivered .. || o.obs matches .peer .. then
      match k with
      | 0 => some o.obs
      | k + 1 => nthDelivery k os
    else nthDelivery k os

/-- The `k`-th (from 0) delivery of sequence `j` that the monitor has not consumed yet
(`nthDelivery`).

upstream: none (the monitor of trace validation) -/
def Config.delivery (tr : Indexed) (c : Config) (j k : Nat) : Option (Obs (Option String)) :=
  nthDelivery k (c.rest tr j)

/-- How much the search should prefer the transition `e` from `s` to `t` (`Validator.rank`):
corosync ordering a message (`order`) that, for every node whose inbox it reaches, is the
delivery the trace shows that node making next after those already in its inbox ranks 2, one
that is not for some node 0, and any other transition 1. A node whose trace shows no further
delivery does not count against an ordering, and one that reaches no inbox (a message to a
node outside the sender's part) ranks 2. The trace does not show when a message was ordered,
only where it arrives; ordering first the message that some node shows arriving later than
another one sends the search far down a path the trace refutes only when that node takes the
delivery. This is a guess, as a message may also be lost at a change of membership before
the node takes it: the rank only orders the search.

upstream: none (the monitor of trace validation) -/
def Config.rank (tr : Indexed) (c : Config) (s : State) (e : Event) (t : State) : Nat :=
  match e.action with
  | .order _ =>
    let fits := (List.range tr.nodes).all fun j =>
      let k := (s.node j).inbox.length
      if (t.node j).inbox.length ≤ k then true
      else match (t.node j).inbox.getLast?, c.delivery tr j k with
        | some (.msg src m _), some (.delivered p kind) => p == src && kind == m.kind
        | some (.msg ..), some _ => false
        | _, _ => true
    if fits then 2 else 0
  | _ => 1

/-- The cluster within bounds `b` (`next`), monitored against a trace.

upstream: none (the monitor of trace validation) -/
def validatorWith (b : Bounds) (tr : Indexed) : Validator State Kind Event Config where
  kinds := kinds b
  enabled := enabled b
  gen s k := (gen b s k).map fun (e, t) => (e, t.keepStable)
  guide c s := (kindsWith (c.clients b tr s) b s).filter (c.worth tr)
  step c s e _ :=
    let items := project tr.nodes s e
    (c.consume tr items).orElse fun _ => c.consumeCut tr items
  skip c s := c.queries tr s ++ c.idleFaults tr s
  done c _ := c.cut.isEmpty && (List.range tr.seqs.length).all fun j => (c.head tr j).isNone
  progress c := c.pos.foldl (· + ·) 0
  rank c s e t := c.rank tr s e t

/-- The validator of a trace: the cluster within the trace's bounds (computed once, as they
read the whole trace), monitored.

upstream: none (the monitor of trace validation) -/
def validator (tr : Trace) : Validator State Kind Event Config :=
  validatorWith tr.bounds tr.index

/-- Where a validation starts: every node down, nothing consumed, and the protocol
version's string known.

upstream: none (the monitor of trace validation) -/
def Trace.start (tr : Trace) : State × Config :=
  (initialDown tr.bounds,
   { pos := tr.seqs.map fun _ => 0, labels := tr.labels })

end PcmkVerif.Model.Attrd
