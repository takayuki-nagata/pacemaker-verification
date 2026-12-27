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
(`Trace.bounds`). A transition of the model makes the observations of `project`: a node's sending
of a request (`forwarded`, "Forwarding %s operation for section %s to all"), a node's processing
of one (`applied`, "Completed %s operation ... version=", with the version its CIB reached), what
became of a copy of a CIB that replaces a node's (`replaced`, `notApplied`), the controller of a
node that won an election taking over as DC (`setDc`), a node answering an offer of a join by the
DC (`answered`), the DC accepting a node's offer in its join
(`offered`) and finalizing the join with the CIB of a node (`finalized`), a node's write of its
CIB to disk that changes the version there (`wrote`), its CIB manager ceasing to be the primary
(`demoted`), a DC giving up a join whose copy its CIB manager refused (`syncFailed`), a node answering
a primary's request for digests (`digested`, "Reporting our current digest to"), a primary finding
that the digest of a peer differs from its own (`differs`, "Local CIB ... differs from"), and the faults.
Other transitions make none (corosync ordering a message, a DC starting an election again for
another reason, a primary asking for digests or getting one that does not differ, writes to disk that leave the version there, a DC offering a join
again, a DC's CIB manager acting on a request to sync late that a join asked for): the trace does
not constrain them, but what they lead to shows in the copies the nodes receive and in the
versions they reach.

The monitor (`validator`) consumes the observations of every transition, in order, from the
sequences they belong to. An observation that a node processed a request or took a copy may have the
changes that the node logged for it (`Timed.changes`, the patchset of its CIB): these must take the
content that the node's CIB has in the model before the step to the one it has after
(`Timed.contentFits`). So the contents are compared at each step that has them, and not only the
versions. An answer to a request for digests has the digest (`Timed.digest`, a number): the CIBs of
all answers of the trace with one digest, of any node at any time, must be alike in the model (`Config.learn`,
`sameDigest`). And a primary finds a difference exactly where the trace shows it: where it compares the
digest of a peer whose CIB differs from its own in the model, the trace must have a `differs`.
Across sequences it keeps the order of the times at which the steps
began, that is, of the first observation of each: a step may be taken only when no sequence
still has an observation logged more than a millisecond before that (`Config.inOrder`), or a
fault that had taken effect by then.

What the reducer of the test bed's traces must bridge, and what makes a trace rejected rather
than accepted wrongly:
* the model's content is a map from keys to values: the reducer gives the elements that the
  daemons set keys and the values they set numbers, so that two requests that set an element
  to the same contents set its key to the same number. A request that the reducer maps to the
  wrong keys or values makes the trace rejected where the model counts the version otherwise, or
  where a node's changes show another content;
* an update may name elements by a condition that holds on some nodes only, as after a restart,
  which drops the status section: one that refuses the update where the element is missing, or a
  removal by an XPath that matches nothing there. The reducer gives the request that condition
  (`needs` of `Request.patch`) for the forms its documentation lists, from the changes the other
  nodes made, or for one form from the command that the test bed's driver ran; an update with
  another condition, or one in a transaction, whose outcome differs between the nodes makes the
  trace rejected;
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
  trace rejected, except in the first transaction after a refused replacement
  (`movedTransactions`);
* a node's answer to an offer has the version of its CIB at the line of its controller that says
  so, though the CIB manager read it for the controller a little before: with an update between the
  two, the model takes the newer version, or the reducer refuses the run when the DC logs the older;
* the join, where the model is coarser than the controller, makes a trace rejected: it has the DC
  accept each request once after it offers the join (two requests in flight are
  both accepted upstream), and no request the DC refuses (which logs no acceptance but lets the
  DC finalize); the bound on offering a join again may be too low (`Bounds.reoffers`); and where
  upstream offers the join to a node alone when its controller starts, the model offers it to
  the DC too (`State.starting`);
* two CIBs of the model that differ have different digests, but for the attributes that the
  trace names (`Trace.undigested`): where the model's contents have something that Pacemaker's digest
  leaves out and the trace does not name, answers with one digest make the trace rejected;
* a trace that ends with a copy of a CIB that a join asked for still to come is rejected when
  the join asked more than `copyGrace` before (`Trace.copiesCame`), also when the node was
  stopped or cut off for that long;
* the line of a write to disk comes from a child process, which writes the CIB as it was when it
  started, while the CIB manager goes on: the reducer keeps only the lines that show another
  version than the one before on that node, and puts each right after the node's last
  observation of that version's `admin_epoch` and `epoch`. The disk holds nothing of an update
  that leaves both, so where among those observations the write took place makes no difference,
  unless one of them is a copy with the same two but another configuration: a run in which the
  node crashes before a further write settles which was written is not supported. The line comes
  before the file is put in place: a node that crashes in between starts from the version before,
  and the run is not supported, or the trace goes on with the wrong disk, which may make it
  rejected;
* the CIB manager of a DC that takes over learns that it is the primary a little before the controller
  logs that it took over, or after it when it is slow or paused, and ignores from then on the
  answers to a request for digests made before; the model has both in one step, after which the
  answers may be ignored or not. So a trace may be rejected when an answer comes between the two and
  the CIB manager, which knows already, ignores it, or when it makes a request for digests between
  the two and learns only then, and so ignores the answers to that one;
* a sync that failed is an observation only when the DC's own CIB manager refused the copy as older;
  the reducer puts it right after the last copy from that node that the DC refused before the line (a
  guess, when it refused several), as one step of the model makes both. Pacemaker has one callback
  for each finalization, which logs the failure whatever became of the join. The model keeps only the
  last node asked, until a copy from it comes or the join ends. So the trace is rejected where the
  controller had given up the join before the refusal, as when it lost an election; where the DC
  asked one node twice before the first copy came, took the first copy and refused the second; and
  where it had asked another node since. A sync that failed for another reason makes no
  observation;
* the line of the DC taking over is kept on the DC only: the other nodes' lines that set the DC
  come from messages of the controller, which the model does not have.

Besides `copyGrace`, which excuses a copy that never came, seven things make the monitor accept
traces that no run of Pacemaker gives:

* a request is what the nodes that processed it logged that they changed: the log does not show the
  contents that the client asked for. So the comparison of contents tests what the nodes held before
  and that they agree, not whether Pacemaker did what it was asked: a wrong change that all these
  nodes made alike, or that the only one made, passes, whether Pacemaker or the reducer is wrong.
  One form of a request is taken from the command that the test bed's driver ran instead, a guess that
  passes unnoticed when it is wrong but the element it names had the value already and was missing where
  the request failed;
* a node's changes are compared by what they lead to: a change that sets an element to the value it
  has in the model already, or removes one that is not there, passes, as Pacemaker logs an attribute
  that only moved among those of its element too. So a content of the model that differs from the
  real one shows only when the changes of a step touch the elements that differ, or should. The
  order of elements and the attributes of `cib` that record versions and the last change are not
  compared at all, nor is a copy that the trace has no changes for, as its node logged no end of it;
* digests that differ are taken for a different order of elements or attributes where the model finds
  no other difference: a primary may find a difference (`differs`) between CIBs that are alike in the
  model, as many times as the trace shows one (`Bounds.reorders`), and nothing checks that the orders
  differ. So a difference of contents at one version that the model or the reducer has lost, of which
  such a line is the sign, passes too: `pcmk-model validate` tells how many a run found needed
  (`reordered`), each to be looked at. Nor does anything check answers with different digests at one
  version that no primary compared;
* what the trace lacks of the end of a primary and of a failed sync does not count against it: a node
  that lost an election may be the primary for ever, and before a refused copy that has no
  `syncFailed` the DC may have started an election again (`Kind.reelect`);
* the trace does not show when the controller of a node starts, later than its CIB manager. After
  a start of a node, DCs may finalize joins without an offer of the node, any number of times
  until a DC accepts one or the node becomes the DC, also when its controller already ran
  (`State.starting`);
* an update that every node that processed it refused, as an element was missing, does not show
  which element. The reducer gives it one that no request creates, so the trace is accepted also
  when the update should not have failed;
* a node may answer an offer of a join that no DC made (`Kind.answer`): the line of a DC taking over
  may come after the answers of other nodes to it. And an answer stays until that DC accepts it or
  its node crashes, also over a partition, an election and a new round of the join, where upstream's
  DC ignores an answer to another round. Only the reducer sees to that: it matches the answers to
  the acceptances by the DC, the number of the join and the second, lists only those that a DC
  accepted, and of several that it may have accepted, the latest.
-/

namespace PcmkVerif.Model.Cib

open PcmkVerif.Model.Validate

/-- An observation, with the requests of the model (`R` is `Request`) or the numbers of the
trace's requests (`R` is `Nat`) where it is applied:
* `forwarded req`: the node sent request number `req` to every node;
* `applied src req ver`: the node processed request `req`, which `src` sent, and its CIB
  reached version `ver`;
* `failed src req ver`: the node refused request `req` of `src`, as an element it changes is
  missing (`Note.failed`), and its CIB stayed at version `ver`;
* `replaced src old new` and `notApplied src new old`: `Note.replaced` and `Note.notApplied`;
* `setDc dc`: the node's controller took over as DC (`dc` is the node);
* `answered dc`: `Note.answered`, on the sequence of the node that answered;
* `offered dc member` and `finalized dc host`: `Note.offered` and `Note.finalized`, on the DC's
  sequence;
* `wrote ver`: `Note.wrote`;
* `demoted`: the node's CIB manager is no longer the primary;
* `syncFailed host`: the node, a DC, starts over as the sync from `host` that its join asked for
  failed: its CIB manager refused the copy as older (`afterSync`);
* `digested src ver`: the node answered the request for digests of `src`, with its CIB at `ver`;
* `differs src own other`: `Note.differs`, on the sequence of the primary;
* `partition groups`, `merge part`, `crash node`, `boot node`: the faults, on the driver's
  sequence (`groups` as the model orders parts, `part` the sorted nodes of the merged part).

upstream: none (the observations trace validation compares) -/
inductive Obs (R : Type) where
  | forwarded (req : Nat)
  | applied (src : NodeId) (req : R) (ver : Version)
  | failed (src : NodeId) (req : R) (ver : Version)
  | replaced (src : NodeId) (old new : Version)
  | notApplied (src : NodeId) (new old : Version)
  | setDc (dc : NodeId)
  | answered (dc : NodeId)
  | offered (dc member : NodeId)
  | finalized (dc host : NodeId)
  | wrote (ver : Version)
  | demoted
  | syncFailed (host : NodeId)
  | digested (src : NodeId) (ver : Version)
  | differs (src : NodeId) (own other : Version)
  | partition (groups : List (List NodeId))
  | merge (part : List NodeId)
  | crash (node : NodeId)
  | boot (node : NodeId)
  deriving BEq, Hashable, Repr

/-- An observation of the trace, logged at `t` milliseconds; a fault took effect between `t`
and `t + span`. `changes` are those the node logged for its CIB in processing a request or taking a
copy (`none`: the trace does not say). `digest` is the digest that it answered a request with,
numbered so that equal digests have the same number.

upstream: none (the observations trace validation compares) -/
structure Timed where
  t : Nat
  span : Nat := 0
  obs : Obs Nat
  changes : Option (List (Key × Option Val)) := none
  digest : Option Nat := none
  deriving BEq, Hashable, Repr

/-- A trace: the number of nodes, the requests by number, how many rounds of digests the
primaries may start, the keys that stand for attributes that a digest leaves out, for each node the
times of its writes to disk that left the version there (`Config.rewriteDue`: they only guide the
search), and the sequences: one per node, then the driver's.

upstream: none (the observations trace validation compares) -/
structure Trace where
  nodes : Nat
  requests : List Request
  pings : Nat
  seqs : List (List Timed)
  undigested : List Key := []
  rewrites : List (List Nat) := []
  deriving Repr

/-- The bounds of the model for a trace: its nodes, its requests (each made at most once), the
rounds of digests, as many faults of each kind as it shows, as many elections that a DC
starts again as there are DCs taking over (each needs an election since, which shows, so
this loses no run), and as many offers that a DC makes again to a node and to itself as there
are acceptances of offers by DCs (`Bounds.reoffers`, which may be too few), and as many requests
to sync that a DC's CIB manager acts on after the step that finalizes (`Bounds.lateSyncs`) as
there are finalizations (each needs one, so this loses no run), and as many transactions that
count moves (`Bounds.moves`) as there are refused replacements (each needs one before it, so
this loses no run either), and as many digests that differ though the CIBs do not in the model
(`Bounds.reorders`) as the trace shows digests that differ. A node's answer to an offer of a join is a step of its own
(`Bounds.answers`), which it makes only where the trace shows it, and so is a CIB manager's ceasing
to be the primary, which may come before another node takes over (`Bounds.earlyDemotes`). Clients make no other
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
    reoffers := count fun | .offered .. => true | _ => false,
    moves := count fun | .notApplied .. => true | _ => false,
    lateSyncs := count fun | .finalized .. => true | _ => false,
    reorders := count fun | .differs .. => true | _ => false,
    undigested := tr.undigested,
    answers := true, earlyDemotes := true, takeoverMarks := true }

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
  (s.budget.daemon.zip t.budget.daemon).findIdx? fun (r, r') => r.isSome && r'.isNone

/-- The observation of a note of node `n`'s step, `r` being the request it processed, if any.

upstream: none (the observations trace validation compares) -/
def noteObs (r : Option Request) : Note → Option (Obs Request)
  | .applied src ver => r.map fun r => .applied src r ver
  | .failed src ver => r.map fun r => .failed src r ver
  | .replaced src o nw => some (.replaced src o nw)
  | .notApplied src nw o => some (.notApplied src nw o)
  | .setDc dc => some (.setDc dc)
  | .answered dc => some (.answered dc)
  | .offered dc m => some (.offered dc m)
  | .finalized dc h => some (.finalized dc h)
  | .wrote v => some (.wrote v)
  | .differs src o v => some (.differs src o v)

/-- The observations of a step from `s` to `t`, each with its sequence: the node's, or the
driver's (number `nodes`).

upstream: none (the observations trace validation compares) -/
def project (nodes : Nat) (s : State) (e : Event) (t : State) : List (Nat × Obs Request) :=
  let notes (n : NodeId) (r : Option Request) := e.notes.filterMap fun x => (noteObs r x).map (n, ·)
  match e.action with
  | .deliver n (.msg _ (.request r) _) => notes n (some r)
  | .deliver n (.msg src (.replace _) _) => notes n none ++
      -- Only a failed sync leaves a node unjoined in this step (`afterSync`).
      if t.unjoined.contains n && !s.unjoined.contains n then [(n, .syncFailed src)] else []
  | .deliver n (.msg src (.ping _) _) => [(n, .digested src (s.node n).cib.version)]
  | .deliver n _ => notes n none
  | .daemon n _ => (usedRequest s t).toList.map fun i => (n, .forwarded i)
  | .elect n => notes n none
  | .answer n _ => notes n none
  | .offer d _ => notes d none
  | .finalize d => notes d none
  | .write n => notes n none
  | .demote n => [(n, .demoted)]
  | .crash n => [(nodes, .crash n)]
  | .boot n _ _ => [(nodes, .boot n)]
  | .partition part g => [(nodes, .partition (normParts [g, part.filter (!g.contains ·)]))]
  | .merge a b _ => [(nodes, .merge (sortNodes (a ++ b)))]
  | _ => []

/-- How far the monitor has consumed each sequence, and what the CIB was that had each digest
(`Timed.digest`), as far as it has seen one, sorted by the digest.

upstream: none (the monitor of trace validation) -/
structure Config where
  pos : List Nat
  digests : List (Nat × Cib) := []
  deriving BEq, Hashable, Repr

/-- A trace with what the monitor looks up at every step: what is left of each sequence from each
position on, and the requests by number. `Trace.index` makes it, once for a search.

upstream: none (the monitor of trace validation) -/
structure Indexed extends Trace where
  rests : Array (Array (List Timed))
  byNumber : Array Request

/-- The trace with its index.

upstream: none (the monitor of trace validation) -/
def Trace.index (tr : Trace) : Indexed :=
  { tr with rests := allSuffixes tr.seqs, byNumber := tr.requests.toArray }

-- A trace used as an indexed one is indexed at each such place: what looks up often takes an
-- `Indexed` or binds one.
instance : Coe Trace Indexed := ⟨Trace.index⟩

/-- What the monitor has not consumed yet of sequence `j`.

upstream: none (the monitor of trace validation) -/
def Config.rest (tr : Indexed) (c : Config) (j : Nat) : List Timed :=
  Validate.rest tr.rests j (c.pos.getD j 0)

/-- Whether an observation of the model is the trace's: equal, with the trace's request
number standing for the request the trace lists under that number. Requests with the same
content from the same node are interchangeable when they are applied (they have the same
effect); which entry a node sent is still fixed (`usedRequest`).

upstream: none (the monitor of trace validation) -/
def Indexed.unify (tr : Indexed) : Obs Request → Obs Nat → Bool
  | .forwarded i, .forwarded j => i == j
  | .applied s r v, .applied s' i v' => s == s' && v == v' && tr.byNumber[i]? == some r
  | .failed s r v, .failed s' i v' => s == s' && v == v' && tr.byNumber[i]? == some r
  | .replaced s o n, .replaced s' o' n' => s == s' && o == o' && n == n'
  | .notApplied s n o, .notApplied s' n' o' => s == s' && n == n' && o == o'
  | .setDc d, .setDc d' => d == d'
  | .answered d, .answered d' => d == d'
  | .offered d m, .offered d' m' => d == d' && m == m'
  | .finalized d h, .finalized d' h' => d == d' && h == h'
  | .wrote v, .wrote v' => v == v'
  | .demoted, .demoted => true
  | .syncFailed h, .syncFailed h' => h == h'
  | .digested s v, .digested s' v' => s == s' && v == v'
  | .differs s o v, .differs s' o' v' => s == s' && o == o' && v == v'
  | .partition g, .partition g' => g == g'
  | .merge p, .merge p' => p == p'
  | .crash n, .crash n' => n == n'
  | .boot n, .boot n' => n == n'
  | _, _ => false

/-- The next observation of sequence `j`.

upstream: none (the monitor of trace validation) -/
def Config.head (tr : Indexed) (c : Config) (j : Nat) : Option Timed :=
  (c.rest tr j).head?

/-- Whether a step that began at `t` may be consumed now: no sequence still has an
observation that happened (`Timed.span`) more than a millisecond before.

upstream: none (the monitor of trace validation) -/
def Config.inOrder (tr : Indexed) (c : Config) (t : Nat) : Bool :=
  (List.range tr.seqs.length).all fun j => match c.head tr j with
    | some o => t ≤ o.t + o.span + 1
    | none => true

/-- Whether the changes that the trace has for the observation `o` of node `j`, if any, take the
content of the node's CIB before a step (`s`) to that after it (`t`).

upstream: none (the monitor of trace validation) -/
def Timed.contentFits (o : Timed) (j : NodeId) (s t : State) : Bool :=
  o.changes.all fun cs => applyChanges (s.node j).cib.content cs == (t.node j).cib.content

/-- Record that the CIB `x` had digest number `d`; none if the monitor saw it with a CIB that differs
from `x` (`sameDigest`).

upstream: none (the monitor of trace validation) -/
def Config.learn (tr : Indexed) (c : Config) (d : Nat) (x : Cib) : Option Config :=
  match c.digests.find? (·.1 == d) with
  | some (_, y) => if sameDigest tr.undigested x y then some c else none
  | none => some { c with
      digests := c.digests.filter (·.1 < d) ++ (d, x) :: c.digests.filter (d < ·.1) }

/-- Consume the observations of a transition from `s` to `t`: on each sequence, as many as it makes,
in order, with the changes of the contents that they show (`Timed.contentFits`) and the digests of the
CIBs after it (`Config.learn`); then check the time
of the first on each, when the step began.

upstream: none (the monitor of trace validation) -/
def Config.consume (tr : Indexed) (c : Config) (s t : State) (items : List (Nat × Obs Request)) :
    Option Config := do
  let (c, ts) ← (items.map (·.1)).eraseDups.foldlM (init := (c, ([] : List Nat)))
    fun (c, ts) j => do
      let mine := (items.filter (·.1 == j)).map (·.2)
      let window := (c.rest tr j).take mine.length
      if window.length != mine.length then none
      if !(mine.zip window).all fun (m, o) => tr.unify m o.obs && o.contentFits j s t then none
      let c ← (window.filterMap (·.digest)).foldlM (fun c d => c.learn tr d (t.node j).cib) c
      pure ({ c with pos := c.pos.modify j (· + mine.length) },
        ts ++ (window.head?.map (·.t)).toList)
  if ts.all (c.inOrder tr) then some c else none

/-- Whether a kind of event may make a transition the monitor allows, by the next observation of
the sequence it would be observed on: a daemon's request only as the next `forwarded` of its node,
an election only as the next `setDc` of its node, an answer only as the next `answered` of its
node to that DC, a DC's acceptance of an offer only as the next
`offered` of the DC for that node, a finalization only as the next `finalized` of the DC, a write
to disk that changes the version there only as the next `wrote` of its node, a CIB manager's ceasing
to be the primary only as the next `demoted` of its node, and a fault only as
the next of its kind on the driver's sequence. Other kinds pass, among them the steps that no
observation shows (a write to disk that leaves the version, a DC starting an election again or
offering a join again, or its CIB manager acting on a request to sync late). The monitor refuses
every transition of a kind this refuses, so the search need not try them (`Validator.guide`).

upstream: none (the monitor of trace validation) -/
def worth (heads : List (Option Timed)) (driver : Nat) (s : State) : Kind → Bool
  | .daemon n i => (heads.getD n none).any (·.obs == .forwarded i)
  | .elect n => (heads.getD n none).any (·.obs == .setDc n)
  | .answer n d => (heads.getD n none).any (·.obs == .answered d)
  | .offer d m => (heads.getD d none).any (·.obs == .offered d m)
  | .finalize d => (heads.getD d none).any fun o => match o.obs with
    | .finalized d' _ => d' == d
    | _ => false
  | .write n =>
    let ver := (writeDisk (s.node n)).disk.version
    ver == (s.node n).disk.version || (heads.getD n none).any (·.obs == .wrote ver)
  | .demote n => (heads.getD n none).any (·.obs == .demoted)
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
def Config.heads (tr : Indexed) (c : Config) : List (Option Timed) :=
  (List.range tr.seqs.length).map (c.head tr)

/-- The kinds of the daemons' requests that `worth` lets pass: for each node, at most the one that its
next observation shows, if it is enabled.

upstream: none (the monitor of trace validation) -/
def daemonsNext (heads : List (Option Timed)) (b : Bounds) (s : State) : List Kind :=
  (nodeIds b.nodes).filterMap fun n => match (heads.getD n none).map Timed.obs with
    | some (Obs.forwarded i) => if daemonEnabled b s n i then some (.daemon n i) else none
    | _ => none

/-- An observation of what a node did with a message that every node shows (`applied`, `failed`,
`replaced`, `notApplied`, `digested`): the node that sent it, and the version of the node's CIB after.

upstream: none (the monitor of trace validation) -/
def Obs.processed {R : Type} : Obs R → Option (NodeId × Version)
  | .applied src _ v | .failed src _ v => some (src, v)
  | .replaced src _ new => some (src, new)
  | .notApplied src _ old => some (src, old)
  | .digested src v => some (src, v)
  | _ => none

/-- The request that an observation shows a node processing, with the node that sent it.

upstream: none (the monitor of trace validation) -/
def Obs.request {R : Type} : Obs R → Option (NodeId × R)
  | .applied src r _ | .failed src r _ => some (src, r)
  | _ => none

/-- The version of the copy that an observation shows from node `src`, if it shows one.

upstream: none (the monitor of trace validation) -/
def Obs.copyFrom {R : Type} (src : NodeId) : Obs R → Option Version
  | .replaced s _ new => if s == src then some new else none
  | .notApplied s new _ => if s == src then some new else none
  | _ => none

/-- Whether processing a message always leaves an observation (a request, a copy of a CIB or a
request for digests; an answer with a digest leaves one only when it differs).

upstream: none (the monitor of trace validation) -/
def Msg.shows : Msg → Bool
  | .request _ | .replace _ | .ping _ => true
  | _ => false

/-- How many of the deliveries in an inbox leave an observation when they are processed.

upstream: none (the monitor of trace validation) -/
def shown (inbox : List Delivery) : Nat :=
  inbox.countP fun
    | .msg _ m _ => m.shows
    | .change => false

/-- The observations of processed messages that the monitor has not consumed on sequence `j`,
after the first `k`: at most `horizon` observations of the sequence are read.

upstream: none (the monitor of trace validation) -/
def Config.ahead (tr : Indexed) (c : Config) (j k : Nat) (horizon : Nat := 200) : List (Obs Nat) :=
  ((c.rest tr j).take horizon).filterMap (fun o =>
    if o.obs.processed.isSome then some o.obs else none) |>.drop k

/-- Whether a copy that node `n` would take of its CIB at version `v`, once its CIB manager has
processed `k` more messages that show, is the next copy from `n` that the trace shows `n`
processing after those.

upstream: none (the monitor of trace validation) -/
def Config.copyFits (tr : Indexed) (c : Config) (n k : Nat) (v : Version) : Bool :=
  match (c.ahead tr n k).findSome? (Obs.copyFrom n) with
  | some v' => v == v'
  | none => false

/-- Whether a copy of the CIB of node `n` to all nodes is on its way that `n` has not processed yet.

upstream: none (the monitor of trace validation) -/
def Node.copySent (node : Node) (n : NodeId) : Bool :=
  node.inbox.any (fun
      | .msg src (.replace _) false => src == n
      | _ => false) || node.outbox.any (fun
      | (none, .replace _) => true
      | _ => false)

/-- Whether node `n` making request `i` now comes too early: the trace shows `n` processing it only
after the next copy of its own CIB, which is not on its way yet. A node's messages keep their
order, so the copy goes first.

upstream: none (the monitor of trace validation) -/
def Config.beforeCopy (tr : Indexed) (c : Config) (s : State) (n : NodeId) (i : Nat) : Bool :=
  let mine (o : Obs Nat) : Bool := o.request == some (n, i)
  let ahead := c.ahead tr n 0
  let before := ahead.takeWhile fun o => (o.copyFrom n).isNone
  !before.any mine && (ahead.drop before.length).any mine && !(s.node n).copySent n

/-- Whether an observation shows a node answering a request for digests of `n`.

upstream: none (the monitor of trace validation) -/
def Obs.answersPing {R : Type} (n : NodeId) : Obs R → Bool
  | .digested src _ => src == n
  | _ => false

/-- Whether a request for digests of node `n` is on its way that `n` has not processed yet.

upstream: none (the monitor of trace validation) -/
def Node.pingSent (node : Node) (n : NodeId) : Bool :=
  node.inbox.any (fun
      | .msg src (.ping _) _ => src == n
      | _ => false) || node.outbox.any fun
      | (_, .ping _) => true
      | _ => false

/-- Whether node `n` making request `i` now comes too early: the trace shows `n` processing it only
after its next answer to a request for digests of its own, which is not on its way yet (as for
`Config.beforeCopy`).

upstream: none (the monitor of trace validation) -/
def Config.beforePing (tr : Indexed) (c : Config) (s : State) (n : NodeId) (i : Nat) : Bool :=
  let ahead := c.ahead tr n 0
  let before := ahead.takeWhile fun o => !o.answersPing n
  !before.any (·.request == some (n, i)) &&
    (ahead.drop before.length).any (·.request == some (n, i)) && !(s.node n).pingSent n

/-- Whether node `n`, a primary, should ask for digests now: it has processed all messages that
corosync delivered to it and sent all of its own (an update that it processes after asking
would keep it from comparing the digests), and the next message that the nodes of its part show, after
those in their inboxes, is such a request of `n`. One node must show the request; a node whose trace
shows no further message, or shows another one only after some node answered, as when it was starting
or crashed before it could answer, does not count against it.

upstream: none (the monitor of trace validation) -/
def Config.pingDue (tr : Indexed) (c : Config) (s : State) (n : NodeId) : Bool :=
  let node := s.node n
  let nexts := (s.partOf n).filterMap fun j =>
    (((c.rest tr j).take 200).filter (·.obs.processed.isSome))[
      shown (s.node j).inbox]?
  shown node.inbox = 0 && node.outbox.isEmpty &&
    match (nexts.filter (·.obs.answersPing n)).map (·.t) |>.min? with
    | some t => nexts.all fun o => o.obs.answersPing n || t < o.t
    | none => false

/-- Whether the CIB manager of node `n` should take the copy of its CIB now that the trace shows
next from it: the CIB has the version of that copy, and the node has made every request of its
own that the trace shows it processing before the copy (a node's messages keep their order, so
the copy follows them, and goes before the requests it makes later); and no other copy to all
nodes from it is on its way.

upstream: none (the monitor of trace validation) -/
def Config.copyDue (tr : Indexed) (c : Config) (s : State) (n : NodeId) : Bool :=
  let node := s.node n
  let before := (c.ahead tr n 0).takeWhile fun o => (o.copyFrom n).isNone
  !node.copySent n && c.copyFits tr n 0 node.cib.version && before.all fun o => o.request.all
    fun (src, i) => src != n || (s.budget.daemon[i]?.bind id).isNone

/-- Whether the CIB manager of the DC `d` should act now on a request to sync from `host`: for its
own CIB, when the copy is due (`Config.copyDue`); for that of another node, when `d` has made
every request of its own that the trace shows `host` processing until its CIB has the version of
its next copy, as the request to sync goes after them.

upstream: none (the monitor of trace validation) -/
def Config.syncDue (tr : Indexed) (c : Config) (s : State) (d host : NodeId) : Bool :=
  if host == d then c.copyDue tr s d else
    let ahead := c.ahead tr host 0
    match ahead.findSome? (Obs.copyFrom host) with
    | none => true
    | some v => (s.node host).cib.version == v ||
      let before := ahead.takeWhile fun o => !o.processed.any (·.2 == v)
      (ahead.take (before.length + 1)).all fun o => o.request.all fun (src, i) =>
        src != d || (s.budget.daemon[i]?.bind id).isNone

/-- Those of `os` that come after the first `k` of processed messages and before the next one.

upstream: none (the monitor of trace validation) -/
def afterProcessed : Nat → List (Obs Nat) → List (Obs Nat)
  | _, [] => []
  | 0, os => os.takeWhile (·.processed.isNone)
  | k + 1, o :: os => afterProcessed (if o.processed.isSome then k else k + 1) os

/-- Whether node `n` is still to get an answer with a digest before the next message that every node
shows: once it has processed those in its inbox, the trace shows it finding that the digest of a node
differs before it processes a further one, which might keep it from comparing the digest
(`Node.pingModified`), and no answer of that node is in its inbox.

upstream: none (the monitor of trace validation) -/
def Config.awaitsAnswer (tr : Indexed) (c : Config) (s : State) (n : NodeId) : Bool :=
  let inbox := (s.node n).inbox
  let coming := ((c.rest tr n).take 200).map (·.obs)
  (afterProcessed (shown inbox) coming).any fun
    | .differs src .. => !inbox.any fun
      | .msg src' (.pong ..) _ => src' == src
      | _ => false
    | _ => false

/-- Whether corosync ordering a message now, which takes the cluster from `s` to `t`, fits what
the trace shows next: every node whose inbox the message reaches shows it as the next message
it processes after those in its inbox (a message that no observation shows, except a request to
sync, fits anywhere); a request to sync fits when the copy that the node asked takes when it
gets there has the version of the next copy the trace shows from it. A node whose trace shows
no further message (within the horizon of `Config.ahead`) does not count against a request or a
copy. Nor does a message that every node shows fit before an answer with a digest that a primary is
to compare first (`Config.awaitsAnswer`).

upstream: none (the monitor of trace validation) -/
def Config.orderFits (tr : Indexed) (c : Config) (s t : State) : Bool :=
  (List.range tr.nodes).all fun j =>
    let inbox := (s.node j).inbox
    if (t.node j).inbox.length ≤ inbox.length then true
    else if shown (t.node j).inbox > shown inbox && c.awaitsAnswer tr s j then false
    else match (t.node j).inbox.getLast? with
      | some (.msg src (.request r) _) => match c.ahead tr j (shown inbox) with
        | o :: _ => o.request.any fun (src', i) => src == src' && tr.byNumber[i]? == some r
        | [] => true
      | some (.msg src (.replace x) _) => match c.ahead tr j (shown inbox) with
        | o :: _ => o.copyFrom src == some x.version
        | [] => true
      | some (.msg src (.ping _) _) => match c.ahead tr j (shown inbox) with
        | o :: _ => o.answersPing src
        | [] => true
      | some (.msg _ (.syncToAll host _) _) =>
        if host != j then true else
          let k := shown inbox
          let v := if k = 0 then (s.node j).cib.version else
            (((c.ahead tr j 0)[k - 1]?.bind Obs.processed).map (·.2)).getD (s.node j).cib.version
          c.copyFits tr j k v
      | _ => true

/-- The nodes whose offers the trace shows the DC `d` accepting next, before it finalizes or takes
over again.

upstream: none (the monitor of trace validation) -/
def Config.offersComing (tr : Indexed) (c : Config) (d : NodeId) : List NodeId :=
  (c.rest tr d).takeWhile (fun o => match o.obs with
      | .finalized .. | .setDc _ => false
      | _ => true) |>.filterMap fun o => match o.obs with
    | .offered _ m => some m
    | _ => none

/-- Whether the DC of `part` offering a join to a node that appears, and to itself too if
`reoffer`, does not fit the offers that the trace shows it accepting next.

upstream: none (the monitor of trace validation) -/
def Config.offerMisfit (tr : Indexed) (c : Config) (s : State) (part : List NodeId)
    (reoffer : Bool) : Bool :=
  match s.dcOf part with
  | some d =>
    let coming := c.offersComing tr d
    !coming.isEmpty && coming.contains d != reoffer
  | none => false

/-- Whether what node `n` is offered when it starts in `part` (`Kind.boot`) does not fit the trace:
its controller should start later just when the DC of the part, or the node of it that the trace
shows taking over next when it has none, finalizes next without having accepted an offer of `n`.

upstream: none (the monitor of trace validation) -/
def Config.bootOfferMisfit (tr : Indexed) (c : Config) (s : State) (n : NodeId) (part : List NodeId)
    (offers : Option Bool) : Bool :=
  let coming (d : NodeId) := c.rest tr d
  -- Whether a join whose observations these are is finalized without an offer of `n`.
  let skips (os : List Timed) : Bool := (os.find? fun o => match o.obs with
      | .finalized .. | .setDc _ => true
      | .offered _ m => m == n
      | _ => false).any (·.obs matches .finalized ..)
  let late := match (if part.any s.unjoined.contains then none else s.dcOf part) with
    | some d => skips (coming d)
    | none =>
      let takes := part.filterMap fun d =>
        match (coming d).dropWhile (fun o => !(o.obs matches .setDc _)) with
        | o :: rest => some (o.t, rest)
        | [] => none
      match takes.foldl (fun best x => match best with
          | some (t, _) => if x.1 < t then some x else best
          | none => some x) none with
      | some (_, rest) => skips rest
      | none => false
  match offers with
  | none => !late
  | some reoffer => late || c.offerMisfit tr s part reoffer

/-- Whether the DC `d` should offer its join to node `n` again now: the next observation of the
DC is its acceptance of an offer, the trace shows it accepting one of `n` before it finalizes
or takes over again, and the join does not wait for an offer of `n`. An offer to another node
makes the DC offer anew too, so the DC itself is offered to alone only when no other node is.

upstream: none (the monitor of trace validation) -/
def Config.reofferDue (tr : Indexed) (c : Config) (s : State) (d n : NodeId) : Bool :=
  let coming := c.offersComing tr d
  let waits (m : NodeId) := (s.node d).join.any fun j =>
    !j.finalized && j.members.contains m && !j.offered.any (·.1 == m)
  ((c.head tr d).any fun o => o.obs matches .offered ..) && coming.contains n && !waits n &&
    (n != d || coming.all fun m => m == d || waits m)

/-- How much the search prefers a transition among those that consume as much (`Validator.rank`).
First a DC's CIB manager acting on a request to sync, in the step that finalizes or later, when
that is due (`Config.syncDue`), then corosync ordering a message that fits what the trace shows
(`Config.orderFits`), then the other steps, then a DC starting an election again, then the steps
that no observation shows and that a run rarely needs to explain the trace (a digest round, a write
to disk that leaves the version there), and last acting on a request to sync that is not due, an
ordering that does not fit and an offer of a join made again that is not due (`Config.reofferDue`;
a due one goes before all others, `Config.turn`). The trace shows neither when a message was
ordered nor when a copy was taken, only what came of it, often many observations later: a wrong
guess sends the search far down a path that the trace refutes only there. These are guesses, as a
message may be lost at a change of membership: only the order of the search changes.

upstream: none (the monitor of trace validation) -/
def Config.rank (tr : Indexed) (c : Config) (s : State) (e : Event) (t : State) : Nat :=
  let sync (d host : NodeId) : Nat := if c.syncDue tr s d host then 5 else 0
  match e.action with
  | .finalize d =>
    if (t.node d).lateSyncs.length > (s.node d).lateSyncs.length then 3
    else (e.notes.findSome? fun
      | .finalized _ host => some (sync d host)
      | _ => none).getD 3
  | .syncLate d => ((s.node d).lateSyncs.head?.map (sync d)).getD 0
  | .order _ => if c.orderFits tr s t then 4 else 0
  | .reoffer d n => if c.reofferDue tr s d n then 4 else 0
  | .ping _ | .write _ => 1
  | .reelect _ => 2
  | _ => 3

/-- Whether a split of `part` into the group `g` and the rest comes too early: before the next
fault of the driver that is not a split, the trace shows a node of one side processing a message that a node of the
other sent and that is not in its inbox yet, so corosync ordered it before the split.

upstream: none (the monitor of trace validation) -/
def Config.splitEarly (tr : Indexed) (c : Config) (s : State) (part g : List NodeId) : Bool :=
  let driver := c.rest tr tr.nodes
  let until_ := (driver.find? fun o => !(o.obs matches .partition _)).map (·.t)
  part.any fun m =>
    let coming := ((c.rest tr m).takeWhile fun o =>
      until_.all (o.t < ·)).filterMap (·.obs.processed)
    (coming.drop (shown (s.node m).inbox)).any fun (src, _) =>
      part.contains src && g.contains src != g.contains m

/-- Whether two observations may be of one message that several nodes processed: the same request,
a copy of the same version from the same node, or a request for digests of the same node.

upstream: none (the monitor of trace validation) -/
def Obs.sameMessage (o o' : Obs Nat) : Bool :=
  if o.request.isSome || o'.request.isSome then o.request == o'.request
  else o.processed.any fun (src, _) =>
    ((o.copyFrom src).isSome && o.copyFrom src == o'.copyFrom src) ||
      (o.answersPing src && o'.answersPing src)

/-- Whether a start of node `n` in `part` does not fit the first message that the trace shows `n`
processing after it: its sender is not in the part; or it is a request, which every node of the
part gets, and a node of the part does not show it, or a running node of another part does, unless
the driver's next fault after the start is a merge of the two before `n` processes it; or the start
comes too early, as a node of the part shows that it processes another message, not in its inbox
yet, before that one, so corosync ordered it before `n` was there.

upstream: none (the monitor of trace validation) -/
def Config.bootMisfit (tr : Indexed) (c : Config) (s : State) (n : NodeId) (part : List NodeId) :
    Bool :=
  let coming := (c.rest tr n).take 200
  match coming.find? (·.obs.processed.isSome) with
  | none => false
  | some { t, obs := first, .. } =>
    let merges (m : NodeId) := ((c.rest tr tr.nodes)[1]?).any
      fun o => o.t ≤ t && match o.obs with
        | .merge p => p.contains n && p.contains m
        | _ => false
    first.processed.any (fun (src, _) => src != n && !part.contains src) ||
      (first.request.isSome && (List.range tr.nodes).any fun m =>
        m != n && s.running m && !part.contains m && !merges m &&
          (c.ahead tr m 0).any first.sameMessage) ||
      part.any fun m =>
    match (c.ahead tr m (shown (s.node m).inbox)).findIdx? first.sameMessage with
    | some i => i != 0
    | none => first.request.isSome

/-- Whether a merge of `a` and `b` comes too early: the next request that a node of one side
processes, after those in its inbox, is one that a node of the other does not show, so corosync
ordered it before the merge.

upstream: none (the monitor of trace validation) -/
def Config.mergeEarly (tr : Indexed) (c : Config) (s : State) (a b : List NodeId) : Bool :=
  let early (p q : List NodeId) := p.any fun m =>
    match (c.ahead tr m (shown (s.node m).inbox)).find? (·.request.isSome) with
    | some o => q.any fun n => !(c.ahead tr n 0).any fun o' => o'.request == o.request
    | none => false
  early a b || early b a

/-- Whether the nodes of `part` should not elect a DC next: the trace shows a join go on (a DC of
the part accepts an offer or finalizes) before one of them takes over as DC, or shows none of them
taking over.

upstream: none (the monitor of trace validation) -/
def Config.electMisfit (tr : Indexed) (c : Config) (part : List NodeId) : Bool :=
  let next (p : Obs Nat → Bool) : Option Nat := (part.filterMap fun n =>
    ((c.rest tr n).find? fun o => p o.obs).map (·.t)).min?
  match next (· matches .setDc _) with
  | none => true
  | some t => (next (· matches .offered .. | .finalized ..)).any (· < t)

/-- Whether the trace tells of a write of node `n` to its disk that left the version there, after the
last observation consumed of `n` and before the driver next crashes it.

upstream: none (the monitor of trace validation) -/
def Config.rewriteDue (tr : Indexed) (c : Config) (n : NodeId) : Bool :=
  let since := match c.pos.getD n 0 with
    | 0 => 0
    | p + 1 => ((Validate.rest tr.rests n p).head?.map (·.t)).getD 0
  let crash := ((c.rest tr tr.nodes).find? (·.obs == .crash n)).map (·.t)
  (tr.rewrites.getD n []).any fun w => since ≤ w && crash.all (w ≤ ·)

/-- The turn of a transition in the search (`Validator.turn`). Before those that consume more (turn
2) go a DC's CIB manager acting on a request to sync that is due (`Config.syncDue`), as a request
the node makes before that would go before the copy in the total order; and a DC offering a join
again when it is due (`Config.reofferDue`), as an offer accepted before that would have to be made
again; and a primary asking for digests when that is due (`Config.pingDue`), as a request that it
makes before would go before that too; and a write to disk that the trace shows next, or that
changes the disk though not the version there, as after a change of the CIB's own attributes
(`have-quorum`), when the node logged such a write from then on and before it next crashes
(`Config.rewriteDue`): it changes nothing but what the node starts from after a crash, and a wrong
guess shows only there. After all others (turn 0) goes a
split of the membership that comes too early (`Config.splitEarly`), or a start of a node that does
or that joins another part than the trace shows (`Config.bootMisfit`), or a merge that comes too
early (`Config.mergeEarly`); a DC starting an election again that the trace does not show, or a
merge with an election where it shows none or the reverse (`Config.electMisfit`); a primary asking
for digests when that is not due and the next request that the trace shows it making need not wait
for it, as its request stays in the way of the messages that the trace shows first; an offer to the
DC itself at a start or a merge that does not fit the offers it accepts next
(`Config.offerMisfit`), or an offer to a node that starts whose controller the join does not wait
for (`Config.bootOfferMisfit`); and a join offered again that is not due: a fault takes effect at
some time in seconds, and the search would else take it as soon as the times allow. So does a
request that a node makes before the copy of its CIB that goes first (`Config.beforeCopy`), as it
would precede the copy in the total order, or before its request for digests that goes first
(`Config.beforePing`). The trace refutes a wrong guess only later.

upstream: none (the monitor of trace validation) -/
def Config.turn (tr : Indexed) (c : Config) (s : State) (e : Event) (t : State) : Nat :=
  match e.action with
  | .syncLate d => if (s.node d).lateSyncs.head?.any (c.syncDue tr s d) then 2 else 1
  | .reoffer d n => if c.reofferDue tr s d n then 2 else 0
  | .partition part g => if c.splitEarly tr s part g then 0 else 1
  | .boot n part offers =>
    if c.bootMisfit tr s n part || c.bootOfferMisfit tr s n part offers then 0 else 1
  | .reelect d => if c.electMisfit tr (s.partOf d) then 0 else 1
  | .merge a b offers =>
    if c.mergeEarly tr s a b || c.electMisfit tr (a ++ b) == offers.isNone ||
        offers.any (c.offerMisfit tr s (a ++ b)) then 0 else 1
  | .write n =>
    if !e.notes.isEmpty || ((t.node n).disk != (s.node n).disk && c.rewriteDue tr n) then 2 else 1
  | .ping n => if c.pingDue tr s n then 2 else
      if (c.head tr n).any fun o => match o.obs with
        | .forwarded i => c.beforePing tr s n i
        | _ => false
      then 1 else 0
  | .daemon n _ =>
    if (usedRequest s t).any fun i => c.beforeCopy tr s n i || c.beforePing tr s n i then 0 else 1
  | _ => 1

/-- How long after a finalization a trace may end without the copy that it asked for, in
milliseconds: longer than the test bed delays a node's messages (seconds) or stops a daemon
(`MAX_STOP` in testbed/probe.py).

upstream: none (the monitor of trace validation) -/
def copyGrace : Nat := 15000

/-- Whether node `d` has a copy of its own CIB for all nodes that its CIB manager has not taken
yet, that corosync has not ordered yet or that the node itself has not processed yet: a pending
`Node.lateSyncs`, a request to sync from it in its inbox or in the outbox of a node of its part,
or the copy itself in its outbox or inbox.

upstream: none (the monitor of trace validation) -/
def State.copyOwed (s : State) (d : NodeId) : Bool :=
  let asks : Msg → Bool := fun
    | .syncToAll h _ => h == d
    | _ => false
  (List.range s.nodes.length).any (fun n => (s.node n).lateSyncs.contains d) ||
    (s.node d).outbox.any (fun
      | (none, .replace _) => true
      | _ => false) ||
    (s.node d).inbox.any (fun
      | .msg src (.replace _) false => src == d
      | .msg _ m _ => asks m
      | .change => false) ||
    (s.partOf d).any fun n => (s.node n).outbox.any (asks ·.2)

/-- Whether the trace may end in state `s`: no node still owes a copy of its CIB
(`State.copyOwed`), unless the trace ends within `copyGrace` of the last finalization, by any
DC, that asked for the CIB of that node. The steps before the node processes the copy make no
observation, so without this a trace in which the copy never came would be accepted, with the
copy never taken. A finalization near the end excuses earlier copies of the node too.

upstream: none (the monitor of trace validation) -/
def Trace.copiesCame (tr : Trace) (s : State) : Bool :=
  let last := tr.seqs.foldl (fun m seq => max m ((seq.getLast?.map (·.t)).getD 0)) 0
  let asked (d : NodeId) := tr.seqs.flatten.foldl (fun m o => match o.obs with
    | .finalized _ h => if h == d then max m o.t else m
    | _ => m) 0
  (List.range tr.nodes).all fun d => !s.copyOwed d || last ≤ asked d + copyGrace

/-- The cluster within bounds `b`, monitored against a trace.

upstream: none (the monitor of trace validation) -/
def validatorWith (b : Bounds) (tr : Indexed) : Validator State Kind Event Config where
  kinds := kinds b
  enabled := enabled b
  gen := gen
  guide c s :=
    let heads := c.heads tr
    (kindsWith (daemonsNext heads b s) b s).filter (worth heads tr.nodes s)
  step c s e t := c.consume tr s t (project tr.nodes s e t)
  skip _ _ := []
  done c s := ((List.range tr.seqs.length).all fun j => (c.head tr j).isNone) && tr.copiesCame s
  progress c := c.pos.foldl (· + ·) 0
  rank c s e t := c.rank tr s e t
  turn c s e t := c.turn tr s e t

/-- The validator of a trace: the cluster within the trace's bounds, monitored.

upstream: none (the monitor of trace validation) -/
def validator (tr : Trace) : Validator State Kind Event Config :=
  validatorWith tr.bounds tr.index

/-- Where a validation starts: every node down, nothing consumed.

upstream: none (the monitor of trace validation) -/
def Trace.start (tr : Trace) : State × Config :=
  (initialDown tr.bounds, { pos := tr.seqs.map fun _ => 0 })

end PcmkVerif.Model.Cib
