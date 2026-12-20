-- SPDX-License-Identifier: GPL-2.0-or-later
import PcmkVerif.Model.Validate
import PcmkVerif.Model.Cib.Cluster

/-!
# Traces of the CIB managers

What a run of the test bed shows of the CIB managers, as the model can say it: for every
node, the sequence of the log lines of its CIB manager and controller that the model follows
(one `Obs` each, in the node's order), and one more sequence of the faults the driver
injected, each with the time it was logged in milliseconds (a fault: with the span of time in
which it took effect, `Timed.span`).

The requests of a trace are numbered, and the trace lists them as the model's requests
(`Trace.requests`): every update that a daemon or a client made, as a `Request.patch` or a
`Request.transaction` of the elements it set or removed. The model may make each of them once
(`Trace.bounds`). A transition of the model makes the observations of `project`: a node's
sending of a request (`forwarded`, "Forwarding %s operation for section %s to all"), a node's
processing of one (`applied`, "Completed %s operation ... version=", with the version its CIB
reached), what became of a copy of a CIB that replaces a node's (`replaced`, `notApplied`), the
controller of a node that won an election taking over as DC (`setDc`), the DC accepting a
node's offer in its join (`offered`) and finalizing the join with the CIB of a node
(`finalized`), and the faults. Other transitions make none (corosync ordering a message, a DC
starting an election again, a CIB manager stepping down from primary, the primary's digests,
writes to disk, a DC offering a join again): the trace does not constrain them, but what they
lead to shows in the copies the nodes receive and in the versions they reach.

The monitor (`validator`) consumes the observations of every transition, in order, from the
sequences they belong to. Across sequences it keeps the order of the times at which the steps
began, that is, of the first observation of each: a step may be taken only when no sequence
still has an observation logged more than a millisecond before that (`Config.inOrder`), or a
fault that had taken effect by then.

What the reducer of the test bed's traces must bridge, and what makes a trace rejected rather
than accepted wrongly:
* the model's content is a map from keys to values: the reducer gives the elements that the
  daemons set keys and the values they set numbers, so that two requests that set an element
  to the same contents set its key to the same number. A request that the reducer maps to the
  wrong keys or values makes the trace rejected where the model counts the version otherwise,
  or accepted with a content that differs from the real one in elements whose versions agree;
* a request of a transaction logs a line of its own, with the version of the working copy
  (`Note.applied`): the reducer drops those lines and keeps the commit's. It drops as well the
  lines of the observed forms that are not updates: the forwarding of a request to sync from
  another node (`cib_sync` to a host) or of an upgrade, and the processing of a copy of a CIB
  ("Completed cib_replace", where `replaced` and `notApplied` are the observations);
* a partition or merge takes effect when corosync forms the new membership, seconds after the
  driver injects it: the span the reducer gives the fault must reach that far, or the monitor
  makes the model take it before steps the cluster still took in the old membership, and the
  trace is rejected;
* a commit that counts the version for changes of order alone (`applyTransaction`) makes the
  trace rejected;
* the join, where the model is coarser than the controller, makes a trace rejected: the model
  takes a node's offer with the version of its CIB when the DC accepts it (`offered`), where
  upstream the node read it when it sent its request, which an update in between makes older;
  it has the DC accept each request once after it offers the join (two requests in flight are
  both accepted upstream), and no request the DC refuses (which logs no acceptance but lets the
  DC finalize); and the bound on offering a join again may be too low (`Bounds.reoffers`);
* the line of the DC taking over is kept on the DC only: the other nodes' lines that set the DC
  come from messages of the controller, which the model does not have.
-/

namespace PcmkVerif.Model.Cib

open PcmkVerif.Model.Validate

/-- An observation, with the requests of the model (`R` is `Request`) or the numbers of the
trace's requests (`R` is `Nat`) where it is applied:
* `forwarded req`: the node sent request number `req` to every node;
* `applied src req ver`: the node processed request `req`, which `src` sent, and its CIB
  reached version `ver`;
* `replaced src old new` and `notApplied src new old`: `Note.replaced` and `Note.notApplied`;
* `setDc dc`: the node's controller took over as DC (`dc` is the node);
* `offered dc member` and `finalized dc host`: `Note.offered` and `Note.finalized`, on the DC's
  sequence;
* `partition groups`, `merge part`, `crash node`, `boot node`: the faults, on the driver's
  sequence (`groups` as the model orders parts, `part` the sorted nodes of the merged part).

upstream: none (the observations trace validation compares) -/
inductive Obs (R : Type) where
  | forwarded (req : Nat)
  | applied (src : NodeId) (req : R) (ver : Version)
  | replaced (src : NodeId) (old new : Version)
  | notApplied (src : NodeId) (new old : Version)
  | setDc (dc : NodeId)
  | offered (dc member : NodeId)
  | finalized (dc host : NodeId)
  | partition (groups : List (List NodeId))
  | merge (part : List NodeId)
  | crash (node : NodeId)
  | boot (node : NodeId)
  deriving BEq, Hashable, Repr

/-- An observation of the trace, logged at `t` milliseconds; a fault took effect between `t`
and `t + span`.

upstream: none (the observations trace validation compares) -/
structure Timed where
  t : Nat
  span : Nat := 0
  obs : Obs Nat
  deriving BEq, Hashable, Repr

/-- A trace: the number of nodes, the requests by number, how many rounds of digests the
primaries may start, and the sequences: one per node, then the driver's.

upstream: none (the observations trace validation compares) -/
structure Trace where
  nodes : Nat
  requests : List Request
  pings : Nat
  seqs : List (List Timed)
  deriving Repr

/-- The bounds of the model for a trace: its nodes, its requests (each made at most once), the
rounds of digests, as many faults of each kind as it shows, as many elections that a DC
starts again as there are DCs taking over (each needs an election since, which shows, so
this loses no run), and as many offers that a DC makes again to a node and to itself as there
are acceptances of offers by DCs (`Bounds.reoffers`, which may be too few). Clients make no other
modification or replacement.

upstream: none (the observations trace validation compares) -/
def Trace.bounds (tr : Trace) : Bounds :=
  let all := tr.seqs.flatten.map (·.obs)
  let count (p : Obs Nat → Bool) := (all.filter p).length
  { nodes := tr.nodes, configKeys := 0, statusKeys := 0, modifies := 0, replaces := 0,
    pings := tr.pings,
    crashReboot := count fun | .crash _ => true | _ => false,
    partition := count fun | .partition _ => true | _ => false,
    daemon := tr.requests.map some,
    reelections := count fun | .setDc _ => true | _ => false,
    reoffers := count fun | .offered .. => true | _ => false }

/-- The CIB a CIB manager creates when it finds none on disk: version 0.0.0, no elements.

upstream: lib/cib/cib_utils.c:createEmptyCib @ Pacemaker-2.1.11 (as
daemons/based/based_io.c:readCibXmlFile calls it, with epoch 0) -/
def emptyCib : Cib := { version := ⟨0, 0, 0⟩ }

/-- Where a run of the test bed starts: every node down, with no CIB on disk.

upstream: none (the test bed starts every node with an empty disk) -/
def initialDown (bounds : Bounds) : State :=
  { nodes := (nodeIds bounds.nodes).map fun _ =>
      { status := .down, cib := emptyCib, disk := emptyCib },
    parts := [], budget := bounds }

/-- The number of the request that a step made: the first entry of the bounds that the step
used (`Kind.daemon`), comparing the budgets before (`s`) and after (`t`).

upstream: none (the observations trace validation compares) -/
def usedRequest (s t : State) : Option Nat :=
  (List.range s.budget.daemon.length).find? fun i =>
    (s.budget.daemon[i]?.bind id).isSome && (t.budget.daemon[i]?.bind id).isNone

/-- The observation of a note of node `n`'s step, `r` being the request it processed, if any.

upstream: none (the observations trace validation compares) -/
def noteObs (r : Option Request) : Note → Option (Obs Request)
  | .applied src ver => r.map fun r => .applied src r ver
  | .replaced src o nw => some (.replaced src o nw)
  | .notApplied src nw o => some (.notApplied src nw o)
  | .setDc dc => some (.setDc dc)
  | .offered dc m => some (.offered dc m)
  | .finalized dc h => some (.finalized dc h)

/-- The observations of a step from `s` to `t`, each with its sequence: the node's, or the
driver's (number `nodes`).

upstream: none (the observations trace validation compares) -/
def project (nodes : Nat) (s : State) (e : Event) (t : State) : List (Nat × Obs Request) :=
  let notes (n : NodeId) (r : Option Request) := e.notes.filterMap fun x => (noteObs r x).map (n, ·)
  match e.action with
  | .deliver n (.msg _ (.request r) _) => notes n (some r)
  | .deliver n _ => notes n none
  | .daemon n _ => (usedRequest s t).toList.map fun i => (n, .forwarded i)
  | .elect n => notes n none
  | .offer d _ => notes d none
  | .finalize d => notes d none
  | .crash n => [(nodes, .crash n)]
  | .boot n _ _ => [(nodes, .boot n)]
  | .partition part g => [(nodes, .partition (normParts [g, part.filter (!g.contains ·)]))]
  | .merge a b => [(nodes, .merge (sortNodes (a ++ b)))]
  | _ => []

/-- How far the monitor has consumed each sequence.

upstream: none (the monitor of trace validation) -/
structure Config where
  pos : List Nat
  deriving BEq, Hashable, Repr

/-- Whether an observation of the model is the trace's: equal, with the trace's request
number standing for the request the trace lists under that number. Requests with the same
content from the same node are interchangeable when they are applied (they have the same
effect); which entry a node sent is still fixed (`usedRequest`).

upstream: none (the monitor of trace validation) -/
def Trace.unify (tr : Trace) : Obs Request → Obs Nat → Bool
  | .forwarded i, .forwarded j => i == j
  | .applied s r v, .applied s' i v' => s == s' && v == v' && tr.requests[i]? == some r
  | .replaced s o n, .replaced s' o' n' => s == s' && o == o' && n == n'
  | .notApplied s n o, .notApplied s' n' o' => s == s' && n == n' && o == o'
  | .setDc d, .setDc d' => d == d'
  | .offered d m, .offered d' m' => d == d' && m == m'
  | .finalized d h, .finalized d' h' => d == d' && h == h'
  | .partition g, .partition g' => g == g'
  | .merge p, .merge p' => p == p'
  | .crash n, .crash n' => n == n'
  | .boot n, .boot n' => n == n'
  | _, _ => false

/-- The next observation of sequence `j`.

upstream: none (the monitor of trace validation) -/
def Config.head (tr : Trace) (c : Config) (j : Nat) : Option Timed :=
  (tr.seqs.getD j [])[c.pos.getD j 0]?

/-- Whether a step that began at `t` may be consumed now: no sequence still has an
observation that happened (`Timed.span`) more than a millisecond before.

upstream: none (the monitor of trace validation) -/
def Config.inOrder (tr : Trace) (c : Config) (t : Nat) : Bool :=
  (List.range tr.seqs.length).all fun j => match c.head tr j with
    | some o => t ≤ o.t + o.span + 1
    | none => true

/-- Consume the observations of a transition: on each sequence, as many as it makes, in
order; then check the time of the first on each, when the step began.

upstream: none (the monitor of trace validation) -/
def Config.consume (tr : Trace) (c : Config) (items : List (Nat × Obs Request)) :
    Option Config := do
  let (c, ts) ← (items.map (·.1)).eraseDups.foldlM (init := (c, ([] : List Nat)))
    fun (c, ts) j => do
      let mine := (items.filter (·.1 == j)).map (·.2)
      let window := ((tr.seqs.getD j []).drop (c.pos.getD j 0)).take mine.length
      if window.length != mine.length then none
      if !(mine.zip window).all fun (m, o) => tr.unify m o.obs then none
      pure ({ c with pos := c.pos.modify j (· + mine.length) },
        ts ++ (window.head?.map (·.t)).toList)
  if ts.all (c.inOrder tr) then some c else none

/-- Whether a kind of event is enabled (one of `kinds`).

upstream: none (the transition relation of the model) -/
def enabled (bounds : Bounds) (s : State) (k : Kind) : Bool := decide (k ∈ kinds bounds s)

/-- Whether a kind of event may make a transition the monitor allows, by the next observation
of the sequence it would be observed on: a daemon's request only as the next `forwarded` of its
node, an election only as the next `setDc` of its node, a DC's acceptance of an offer only as
the next `offered` of the DC for that node, a finalization only as the next `finalized` of the
DC, and a fault only as the next of its kind on the driver's sequence. Other kinds pass, among
them the steps that no observation shows (a DC starting an election again or offering a join
again). The monitor refuses every transition of a kind this refuses, so the search need not try
them (`Validator.guide`).

upstream: none (the monitor of trace validation) -/
def worth (heads : List (Option Timed)) (driver : Nat) : Kind → Bool
  | .daemon n i => (heads.getD n none).any (·.obs == .forwarded i)
  | .elect n => (heads.getD n none).any (·.obs == .setDc n)
  | .offer d m => (heads.getD d none).any (·.obs == .offered d m)
  | .finalize d => (heads.getD d none).any fun o => match o.obs with
    | .finalized d' _ => d' == d
    | _ => false
  | .boot n _ _ => (heads.getD driver none).any (·.obs == .boot n)
  | .crash n => (heads.getD driver none).any (·.obs == .crash n)
  | .partition .. => (heads.getD driver none).any fun o => match o.obs with
    | .partition _ => true
    | _ => false
  | .merge .. => (heads.getD driver none).any fun o => match o.obs with
    | .merge _ => true
    | _ => false
  | _ => true

/-- The next observation of every sequence.

upstream: none (the monitor of trace validation) -/
def Config.heads (tr : Trace) (c : Config) : List (Option Timed) :=
  (tr.seqs.zip c.pos).map fun (seq, p) => seq[p]?

/-- How early the search tries a transition among those that consume as much: last the steps
that no observation shows and that a run rarely needs to explain the trace (a digest round, a
write to disk, a primary stepping down, a DC starting an election again or offering a join
again), so that the search does not go through their orders first. Only the order of the
search changes
(`Validator.rank`).

upstream: none (the monitor of trace validation) -/
def rank (e : Event) : Nat :=
  match e.action with
  | .ping _ | .write _ | .demote _ => 0
  | .reelect _ | .reoffer .. => 1
  | _ => 2

/-- The cluster within bounds `b`, monitored against a trace.

upstream: none (the monitor of trace validation) -/
def validatorWith (b : Bounds) (tr : Trace) : Validator State Kind Event Config where
  kinds := kinds b
  enabled := enabled b
  gen := gen
  guide c s := (kinds b s).filter (worth (c.heads tr) tr.nodes)
  step c s e t := c.consume tr (project tr.nodes s e t)
  skip _ _ := []
  done c _ := (List.range tr.seqs.length).all fun j => (c.head tr j).isNone
  progress c := c.pos.foldl (· + ·) 0
  rank _ _ e _ := rank e

/-- The validator of a trace: the cluster within the trace's bounds, monitored.

upstream: none (the monitor of trace validation) -/
def validator (tr : Trace) : Validator State Kind Event Config :=
  validatorWith tr.bounds tr

/-- Where a validation starts: every node down, nothing consumed.

upstream: none (the monitor of trace validation) -/
def Trace.start (tr : Trace) : State × Config :=
  (initialDown tr.bounds, { pos := tr.seqs.map fun _ => 0 })

end PcmkVerif.Model.Cib
