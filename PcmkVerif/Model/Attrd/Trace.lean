-- SPDX-License-Identifier: GPL-2.0-or-later
import PcmkVerif.Model.Validate
import PcmkVerif.Model.Attrd.Cluster

/-!
# Traces of the attribute manager

What a run of the test bed shows of the attribute managers, as the model can say it: for
every node, the sequence of its attribute manager's log lines that the model follows (one
`Obs` each, in the node's order), and one more sequence of the faults the driver injected.
Each observation carries the time it was logged, in milliseconds.

A transition of the model makes the observations of `project`: the notes its handler logged
(`Note`), the delivery it processed (`Processed <task> request from peer`, or a peer that
joined or left the process group), the client request it took, or the fault it is. Some
transitions make none (losing or voting again in the abstract election, a no-vote, a start
before connecting): the trace does not constrain them. A query (`Query arrived from`, with
the reply) is not a transition: it is checked against the values the node holds.

The monitor (`validator`) consumes the observations of every transition, in order, from the
sequences they belong to. Across sequences it keeps the order of the times: an observation
may be consumed only when no sequence still has one logged more than a millisecond before
it (`Config.inOrder`), as times are cut to milliseconds. The model's values are numbers of
requests; the trace's are strings: the monitor learns which request of the trace is which
request of the model, and the string each value stands for, when it consumes a client's
request, and compares values through that table. The model's values of different requests
differ, so a trace whose requests set strings that Pacemaker would take for equal (it
compares them ignoring case) is not read (`PcmkVerif.Cli.AttrdTrace`).

What the reducer of the test bed's traces must bridge, and what makes a trace rejected
rather than accepted wrongly:

* a partition's groups are those of the attribute managers' process group that split (the
  driver names corosync nodes, among them nodes whose manager is down), and one merge of the
  model stands for each `merge` (a heal that joins three parts at once is rejected);
* a step with undefined behaviour (`Out.ub`) logs nothing in the model, though Pacemaker
  logs what came before it, and sync responses that change a write delay log a change the
  model does not make: such traces are rejected.
-/

namespace PcmkVerif.Model.Attrd

open PcmkVerif.Model.Validate

/-- The task of a message between attribute managers, as `Processed <task> request` names
it.

upstream: daemons/attrd/attrd_messages.c:attrd_handle_request @ Pacemaker-2.1.11 -/
inductive Task where
  | update
  | updateDelay
  | syncResponse
  | confirm
  deriving BEq, Hashable, Repr, DecidableEq

/-- One observation, with values of type `V` (`Option Val` from the model, `Option String`
from a trace) and the numbers of requests (the model's, or those the trace gives).

* `set`, `same`, `kept`, `newWriter`, `otherWriter`, `lostWriter`, `electionStarted`,
  `syncTo`, `protocolTo`, `delay`, `alert`, `timedOut`, `won`: the notes (`Note`);
* `processed`: the node processed a message with that task from a peer;
* `peer`: a peer joined (`Node <peer> is now a peer`) or left (`is no longer a peer`);
* `client`: a client's request, from the driver's command and the line `Broadcasting`:
  `writer` is whether the line says ` (writer)`, or none when nothing was broadcast (a delay
  for an unknown attribute); `delay` for `attrd_updater -Y`;
* `crash`, `daemonCrash`, `hang`, `resume`, `partition`, `merge`: the driver's faults (the
  groups of a partition, each sorted, sorted by their first node);
* `query`: a query's reply, of the values of `attr` (on `host` only, if given).

upstream: none (the observations trace validation compares; the notes are traced) -/
inductive Obs (V : Type) where
  | set (attr : AttrId) (host : NodeId) (old new : V)
  | same (attr : AttrId) (host : NodeId) (value : V)
  | kept (attr : AttrId) (host : NodeId) (mine theirs : V)
  | processed (task : Task) (peer : NodeId)
  | peer (node : NodeId) (joined : Bool)
  | client (request : Nat) (attr : AttrId) (host : NodeId) (value : V)
      (wait : Option SyncPoint) (delay : Bool) (writer : Option Bool)
  | alert (request : Nat) (syncPoint : SyncPoint)
  | timedOut (request : Nat)
  | won
  | newWriter (peer : NodeId)
  | otherWriter (peer : NodeId)
  | lostWriter (peer : NodeId)
  | electionStarted
  | syncTo (peer : Option NodeId)
  | protocolTo (peer : Option NodeId)
  | delay (attr : AttrId)
  | crash (node : NodeId)
  | daemonCrash (node : NodeId)
  | hang (node : NodeId)
  | resume (node : NodeId)
  | partition (groups : List (List NodeId))
  | merge
  | query (attr : AttrId) (host : Option NodeId) (values : List (NodeId × V))
  deriving BEq, Hashable, Repr

/-- An observation with the time it was logged, in milliseconds.

upstream: none (the observations trace validation compares) -/
structure Timed where
  t : Nat
  obs : Obs (Option String)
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

/-- The bounds of the model for a trace: its nodes and attributes, as many client requests
and faults of each kind as it shows.

upstream: none (the observations trace validation compares) -/
def Trace.bounds (tr : Trace) : Bounds :=
  let all := tr.seqs.flatten.map (·.obs)
  let count (p : Obs (Option String) → Bool) := (all.filter p).length
  { nodes := tr.nodes, attrs := tr.attrs,
    clientOps := count fun | .client _ _ _ _ _ false _ => true | _ => false,
    delayOps := count fun | .client _ _ _ _ _ true _ => true | _ => false,
    crashReboot := count fun | .crash _ => true | _ => false,
    daemonCrash := count fun | .daemonCrash _ => true | _ => false,
    hang := count fun | .hang _ => true | _ => false,
    partition := count fun | .partition _ => true | _ => false }

/-- The task of a message, if processing it is logged (a no-vote is not a request).

upstream: daemons/attrd/attrd_corosync.c:attrd_peer_message @ Pacemaker-2.1.11 -/
def Msg.task : Msg → Option Task
  | .update (.delay ..) .. => some .updateDelay
  | .update .. => some .update
  | .syncResponse .. => some .syncResponse
  | .confirm .. => some .confirm
  | .noVote => none

/-- The observation of a note (`broadcast` makes the `client` observation instead).

upstream: none (the observations of the notes) -/
def Note.obs : Note → Option (Obs (Option Val))
  | .set a h o n => some (.set a h o n)
  | .same a h v => some (.same a h v)
  | .kept a h m t => some (.kept a h m t)
  | .newWriter p => some (.newWriter p)
  | .otherWriter p => some (.otherWriter p)
  | .lostWriter p => some (.lostWriter p)
  | .electionStarted => some .electionStarted
  | .syncTo p => some (.syncTo p)
  | .protocolTo p => some (.protocolTo p)
  | .delay a => some (.delay a)
  | .alert r sp => some (.alert r sp)
  | .timedOut r => some (.timedOut r)
  | .won => some .won
  | .broadcast _ => none

/-- What a transition from `s` makes observable, with the sequence of each observation
(the driver's is `driver`).

upstream: none (the observations trace validation compares) -/
def project (driver : Nat) (s : State) (e : Event) : List (Nat × Obs (Option Val)) :=
  let notes (n : NodeId) := e.notes.filterMap fun x => x.obs.map (n, ·)
  let writer : Option Bool := e.notes.findSome? fun | .broadcast w => some w | _ => none
  let id := s.requests.length + 1
  match e.action with
  | .deliver n (.msg src m _) => notes n ++ ((m.task.map fun t => (n, .processed t src)).toList)
  | .deliver n (.joined p) => (n, .peer p true) :: notes n
  | .deliver n (.lost p) => (n, .peer p false) :: notes n
  | .update n a h v w => (n, .client id a h v w false writer) :: notes n
  | .updateDelay n a h w => (n, .client id a h none w true writer) :: notes n
  | .timeout n _ | .win n | .connect n | .start n => notes n
  | .lose .. | .revote _ | .boot .. => []
  | .crash n => [(driver, .crash n)]
  | .daemonCrash n => [(driver, .daemonCrash n)]
  | .hang n => [(driver, .hang n)]
  | .resume n => [(driver, .resume n)]
  | .partition part g => [(driver, .partition (normParts [g, part.filter (!g.contains ·)]))]
  | .merge .. => [(driver, .merge)]

/-- How far the monitor has consumed each sequence, which request of the trace is which
request of the model, and which string each value of the model stands for.

upstream: none (the monitor of trace validation) -/
structure Config where
  pos : List Nat
  reqs : List (Nat × Nat) := []
  labels : List (Val × String) := []
  deriving BEq, Hashable, Repr

/-- Whether a value of the model is the value of the trace.

upstream: none (the monitor of trace validation) -/
def Config.val (c : Config) : Option Val → Option String → Bool
  | none, none => true
  | some x, some y => c.labels.lookup x == some y
  | _, _ => false

/-- Whether the trace's request `r` is the model's request `m`.

upstream: none (the monitor of trace validation) -/
def Config.req (c : Config) (m r : Nat) : Bool := c.reqs.lookup r == some m

/-- Match an observation of the model with one of the trace, learning what a client's
request tells.

upstream: none (the monitor of trace validation) -/
def Config.unify (c : Config) : Obs (Option Val) → Obs (Option String) → Option Config
  | .set a h o n, .set a' h' o' n' =>
    if a == a' && h == h' && c.val o o' && c.val n n' then some c else none
  | .same a h v, .same a' h' v' => if a == a' && h == h' && c.val v v' then some c else none
  | .kept a h m t, .kept a' h' m' t' =>
    if a == a' && h == h' && c.val m m' && c.val t t' then some c else none
  | .client m a h v w d wr, .client r a' h' v' w' d' wr' =>
    if a == a' && h == h' && w == w' && d == d' && wr == wr' &&
        !(c.reqs.any fun (r₀, m₀) => r₀ == r || m₀ == m) then
      let c := { c with reqs := (r, m) :: c.reqs }
      match v, v' with
      | none, none => some c
      | some x, some y => if c.labels.any (·.1 == x) then none
        else some { c with labels := (x, y) :: c.labels }
      | _, _ => none
    else none
  | .alert m sp, .alert r sp' => if c.req m r && sp == sp' then some c else none
  | .timedOut m, .timedOut r => if c.req m r then some c else none
  | .processed t p, .processed t' p' => if t == t' && p == p' then some c else none
  | .peer p j, .peer p' j' => if p == p' && j == j' then some c else none
  | .won, .won | .electionStarted, .electionStarted | .merge, .merge => some c
  | .newWriter p, .newWriter p' | .otherWriter p, .otherWriter p'
  | .lostWriter p, .lostWriter p' | .crash p, .crash p' | .daemonCrash p, .daemonCrash p'
  | .hang p, .hang p' | .resume p, .resume p' | .delay p, .delay p' =>
    if p == p' then some c else none
  | .syncTo p, .syncTo p' | .protocolTo p, .protocolTo p' => if p == p' then some c else none
  | .partition g, .partition g' => if g == g' then some c else none
  | _, _ => none

/-- The next observation of sequence `j`.

upstream: none (the monitor of trace validation) -/
def Config.head (tr : Trace) (c : Config) (j : Nat) : Option Timed :=
  (tr.seqs.getD j [])[c.pos.getD j 0]?

/-- Whether an observation logged at `t` may be consumed now: no sequence still has one
logged more than a millisecond before.

upstream: none (the monitor of trace validation) -/
def Config.inOrder (tr : Trace) (c : Config) (t : Nat) : Bool :=
  (List.range tr.seqs.length).all fun j => match c.head tr j with
    | some o => t ≤ o.t + 1
    | none => true

/-- Consume the observations of a transition, in order; then check their times.

upstream: none (the monitor of trace validation) -/
def Config.consume (tr : Trace) (c : Config) (items : List (Nat × Obs (Option Val))) :
    Option Config := do
  let (c, ts) ← items.foldlM (init := (c, ([] : List Nat))) fun (c, ts) (j, m) => do
    let o ← c.head tr j
    let c ← c.unify m o.obs
    pure ({ c with pos := c.pos.modify j (· + 1) }, o.t :: ts)
  if ts.all (c.inOrder tr) then some c else none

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
def Config.queries (tr : Trace) (c : Config) (s : State) : List Config :=
  (List.range tr.nodes).filterMap fun n => do
    let o ← c.head tr n
    let .query a h vs := o.obs | none
    let mine := s.reply n a h
    let vs := sortReply vs
    if mine.length == vs.length &&
        (mine.zip vs).all (fun ((h₁, v₁), (h₂, v₂)) => h₁ == h₂ && c.val v₁ v₂) &&
        c.inOrder tr o.t
    then some { c with pos := c.pos.modify n (· + 1) } else none

/-- Whether a kind of event may consume the next observations: a client's request, a
timeout, a win, a connection or start, or a fault only when its sequence's next observation
is one.

upstream: none (the monitor of trace validation) -/
def Config.worth (tr : Trace) (c : Config) : Kind → Bool
  | .update n a h set w => match ((c.head tr n).map (·.obs) : Option (Obs (Option String))) with
    | some (.client _ a' h' v w' false _) => a == a' && h == h' && set == v.isSome && w == w'
    | _ => false
  | .updateDelay n a h w => match ((c.head tr n).map (·.obs) : Option (Obs (Option String))) with
    | some (.client _ a' h' _ w' true _) => a == a' && h == h' && w == w'
    | _ => false
  | .timeout n _ => (c.head tr n).any fun o => (o.obs matches .timedOut _)
  | .win n => (c.head tr n).any fun o => (o.obs matches .won)
  | .connect n => (c.head tr n).any fun o => o.obs == .protocolTo (some n)
  | .start n => (c.head tr n).any fun o => o.obs == .protocolTo none
  | .crash n => (c.head tr tr.nodes).any fun o => o.obs == .crash n
  | .daemonCrash n => (c.head tr tr.nodes).any fun o => o.obs == .daemonCrash n
  | .hang n => (c.head tr tr.nodes).any fun o => o.obs == .hang n
  | .resume n => (c.head tr tr.nodes).any fun o => o.obs == .resume n
  | .partition .. => (c.head tr tr.nodes).any fun o => (o.obs matches .partition _)
  | .merge .. => (c.head tr tr.nodes).any fun o => (o.obs matches .merge)
  | .deliver _ | .lose .. | .revote _ | .boot .. => true

/-- The validator of a trace: the cluster within the trace's bounds (`next`), monitored.

upstream: none (the monitor of trace validation) -/
def validator (tr : Trace) : Validator State Kind Event Config where
  kinds := kinds tr.bounds
  gen s k := (gen tr.bounds s k).map fun (e, t) => (e, t.keepStable)
  worth c _ k := c.worth tr k
  step c s e _ := c.consume tr (project tr.nodes s e)
  skip c s := c.queries tr s
  done c _ := (List.range tr.seqs.length).all fun j => (c.head tr j).isNone
  progress c := c.pos.foldl (· + ·) 0

/-- Where a validation starts: every node down, nothing consumed, and the protocol
version's string known.

upstream: none (the monitor of trace validation) -/
def Trace.start (tr : Trace) : State × Config :=
  (initialDown tr.bounds,
   { pos := tr.seqs.map fun _ => 0, labels := [(protocolVersion, tr.protocol)] })

end PcmkVerif.Model.Attrd
