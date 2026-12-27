-- SPDX-License-Identifier: GPL-2.0-or-later
import PcmkVerif.Model.Cib.Types

/-!
# The replicated CIB: one node

What one node's CIB manager does with a delivery or a timer, and what the controller of the
DC does in a join. Each handler takes the node's state and returns the new state, the
messages it sends (to its outbox) and what it logged.

**Versions.** A change that a client asked for counts the version as
`xml_create_patchset` does: a change of the configuration section sets `epoch` to one more
and `num_updates` to 0, any other change adds one to `num_updates`, and a request that
changes nothing leaves the version (`bump`). A copy of a CIB that a node sends to replace
others (`sync_our_cib`) keeps its version: it is marked as an update, so the receiver does
not count (`manage_counters` false). Whether a replacement is taken at all is decided by
`replaceCheck` (`Version`'s model of the comparison in `cib_process_replace`), whose digest the
model always finds intact. The arithmetic does not overflow here: the versions of a bounded
exploration stay far below `INT_MAX` (finding F-0011 is outside this model).

**Disk.** The CIB manager writes its CIB to disk after a change of the configuration
section, after every replacement of the whole CIB and every transaction that succeeds,
whatever it changed (operations with `cib__op_attr_writes_through`), and when it starts
(`startCib`), in a later step (`cib_writer`, a low-priority trigger): the write takes the CIB
as it is then, with `num_updates` 0 and without the status section (but with the attributes of
the element `cib` itself, `savedOf`), so that a node started from disk holds the version `a.e.0`.
The model takes the write in one step, where upstream a child process writes while the CIB manager
goes on, and leaves out writes that fail.
-/

namespace PcmkVerif.Model.Cib

/-- What a handler returns: the node's new state, the messages it sent (`dest` none for a
broadcast) and what it logged.

upstream: none (one step of one node) -/
structure Out where
  node : Node
  sends : List (Option NodeId × Msg) := []
  notes : List Note := []

/-- Count the version of a CIB after a client's change: `epoch` one more and `num_updates` 0
when the configuration section changed, else `num_updates` one more.

upstream: lib/common/patchset.c:xml_create_patchset @ Pacemaker-2.1.11 (with
`manage_version`) -/
def bump (v : Version) (config : Bool) : Version :=
  if config then { v with epoch := v.epoch + 1, numUpdates := 0 }
  else { v with numUpdates := v.numUpdates + 1 }

/-- Apply `cibadmin --modify` of `k` to `v` to a CIB: the new CIB and whether its
configuration section changed. A request that sets an element to the value it has changes
nothing, and the version stays (the document is not dirty). A missing element is created, as
with `--allow-create` (`cib_can_create`; without it, Pacemaker refuses the request with
`-ENXIO`, which the model does not cover).

upstream: lib/cib/cib_utils.c:cib_perform_op @ Pacemaker-2.1.11 (with `cib_process_modify`
and `xml_create_patchset`) -/
def applyModify (c : Cib) (k : Key) (v : Val) : Cib × Bool :=
  if lookup c.content k == some v then (c, false)
  else ({ version := bump c.version (!k.status), content := setKey k v c.content }, !k.status)

/-- Apply a daemon's request of `changes` to a CIB: the new CIB and whether its configuration
section changed. As for `applyModify`, a request that changes nothing leaves the version; else
the version is counted once for the whole request.

upstream: lib/cib/cib_utils.c:cib_perform_op @ Pacemaker-2.1.11 (with `cib_process_modify`,
`cib_process_delete` and `xml_create_patchset`) -/
def applyPatch (c : Cib) (changes : List (Key × Option Val)) : Cib × Bool :=
  let content := applyChanges c.content changes
  if content == c.content then (c, false)
  else
    let config := configOf content != configOf c.content
    ({ version := bump c.version config, content }, config)

/-- Apply a daemon's transaction of requests `subs` to a CIB: the new CIB and whether its
configuration section changed. Each request is applied to a working copy in turn and counts its
version there as `applyPatch` does (`cib_perform_op` without a copy, under `cib_transaction`);
committing the working copy then counts the version once more if any request changed it,
because the commit finds the changes by comparing the copy with the CIB (it no longer tracks
them), and the version the requests counted is among them. A transaction whose requests
change nothing leaves the CIB as it was. (Upstream, that comparison may also report moves of
elements that no request made, and count the version for them; the model, which has no order,
does so only in `movedTransactions`.)

upstream: daemons/based/based_transaction.c:based_commit_transaction @ Pacemaker-2.1.11 (with
`process_transaction_requests`, lib/cib/cib_utils.c:cib_perform_op, `xml_calculate_changes`
and `xml_create_patchset`) -/
def applyTransaction (c : Cib) (subs : List (List (Key × Option Val))) : Cib × Bool :=
  let w := subs.foldl (fun w ch => (applyPatch w ch).1) c
  if w == c then (c, false)
  else
    let config := configOf w.content != configOf c.content
    ({ w with version := bump w.version config }, config)

/-- The other results that a transaction of requests `subs` may have when the node refused a
replacement as older and has neither changed nor replaced its CIB since (`Node.refused`). To
refuse it, `cib_perform_op` first compares the replacement with the CIB it keeps, which leaves
marks (`pcmk__xf_skip`) on the elements of the kept CIB; when the transaction is committed,
`xml_calculate_changes` leaves the marked elements out of the positions it compares, and so
reports moves that no request made. They count the version once even if no request changed
anything, and count it as a change of the configuration, which is new in no other way, if an
element there is among them. Which elements do depends on their order, which the model does not
have: it allows both.

upstream: lib/common/xml.c:mark_xml_changes @ Pacemaker-2.1.11 (with `pcmk__xml_position`,
`mark_child_moved` and lib/cib/cib_utils.c:cib_perform_op) -/
def movedTransactions (c : Cib) (subs : List (List (Key × Option Val))) : List Cib :=
  let w := subs.foldl (fun w ch => (applyPatch w ch).1) c
  (if w == c then [{ w with version := bump w.version false }] else []) ++
    if configOf w.content == configOf c.content then [{ w with version := bump w.version true }]
    else []

/-- Apply `cibadmin --replace` of the whole CIB with `input`: refused (none) when
`replaceCheck` finds the input older; else the input, its version counted as a client's
change when it differs from the existing CIB (the replacement is compared with the existing
CIB to find what changed, and the configuration section changed when its entries differ).

upstream: lib/cib/cib_utils.c:cib_perform_op @ Pacemaker-2.1.11 (with
`cib_process_replace`, `xml_calculate_changes` and `xml_create_patchset`) -/
def applyClientReplace (existing input : Cib) : Option Cib :=
  if replaceCheck existing.version input.version != .ok then none
  else if input == existing then some input
  else some { input with
    version := bump input.version (configOf input.content != configOf existing.content) }

/-- Process a client's request that `src` broadcast: the node applies it to its CIB. Any
request it processes may change the CIB, so the digest of a running ping no longer counts
(`ping_modified_since`); a change of the configuration section, or any replacement taken or
transaction, even one that changes nothing, is to be written to disk. It logs the version it
reached (`Note.applied`, the line of `cib_process_request`), or what became of a replacement. A
request whose elements are not there (`Request.patch`'s `needs`) changes nothing: it fails if it
is `strict` (`cib_process_modify` answers `-ENXIO`), and succeeds otherwise (`cib_process_delete`
by an XPath that matches nothing).

upstream: daemons/based/based_callbacks.c:cib_process_command @ Pacemaker-2.1.11 (and
`cib_process_request`, which logs) -/
def processRequest (n : Node) (src : NodeId) (r : Request) : Out :=
  let n := { n with pingModified := true }
  match r with
  | .modify k v =>
    let (c, config) := applyModify n.cib k v
    { node := { n with cib := c, dirty := n.dirty || config },
      notes := [.applied src c.version] }
  | .patch changes needs strict =>
    if needs.all fun (k, v) => lookup n.cib.content k == some v then
      let (c, config) := applyPatch n.cib changes
      { node := { n with cib := c, dirty := n.dirty || config },
        notes := [.applied src c.version] }
    else
      { node := n,
        notes := [if strict then .failed src n.cib.version else .applied src n.cib.version] }
  | .transaction subs =>
    let (c, _) := applyTransaction n.cib subs
    { node := { n with cib := c, dirty := true },
      notes := [.applied src c.version] }
  | .replace input =>
    match applyClientReplace n.cib input with
    | none =>
      { node := n, notes := [.notApplied src input.version n.cib.version] }
    | some c =>
      { node := { n with cib := c, dirty := true },
        notes := [.replaced src n.cib.version input.version] }

/-- Process a request that `host` send its CIB to all nodes: only `host` acts on it, by
broadcasting a copy of its CIB as it is now.

upstream: daemons/based/based_messages.c:cib_process_sync @ Pacemaker-2.1.11 (which calls
`sync_our_cib` with `all`) -/
def processSyncToAll (self : NodeId) (n : Node) (host : NodeId) : Out :=
  if host == self then { node := n, sends := [(none, .replace n.cib)] } else { node := n }

/-- Process a copy of `src`'s CIB `c` that replaces the node's: taken unless `replaceCheck`
finds it older, keeping its version, and then to be written to disk.

upstream: lib/cib/cib_ops.c:cib_process_replace @ Pacemaker-2.1.11 (as
daemons/based/based_messages.c:cib_process_replace_svr calls it for a sync) -/
def processCopy (n : Node) (src : NodeId) (c : Cib) : Out :=
  let n := { n with pingModified := true }
  if replaceCheck n.cib.version c.version == .ok then
    { node := { n with cib := c, dirty := true },
      notes := [.replaced src n.cib.version c.version] }
  else
    { node := n, notes := [.notApplied src c.version n.cib.version] }

/-- Answer `src`'s ping of round `seq` with the node's digest and CIB.

upstream: daemons/based/based_messages.c:cib_process_ping @ Pacemaker-2.1.11 -/
def processPing (n : Node) (src : NodeId) (seq : Nat) : Out :=
  { node := n, sends := [(some src, .pong seq n.cib)] }

/-- Whether two CIBs have the same digest, as far as the model tells: the same version and the same
elements, but for those of `skip`, which stand for attributes that a digest leaves out
(`Bounds.undigested`). The digests of such CIBs may still differ, by the order of the elements or of
the attributes of one.

upstream: lib/common/digest.c:calculate_xml_versioned_digest @ Pacemaker-2.1.11 (with
`pcmk__xa_filterable`) -/
def sameDigest (skip : List Key) (a b : Cib) : Bool :=
  if skip.isEmpty then a == b
  else a.version == b.version &&
    a.content.filter (!skip.contains ·.1) == b.content.filter (!skip.contains ·.1)

/-- Process `src`'s answer to the ping of round `seq`: if it answers the latest round, the
CIB has not changed since that round began and the digests differ, send `src` a copy of the
node's CIB. The digests differ when the CIBs do (`sameDigest`), and if `reordered`, which says that
their elements are in different orders.

upstream: daemons/based/based_callbacks.c:process_ping_reply @ Pacemaker-2.1.11 -/
def processPong (n : Node) (src : NodeId) (seq : Nat) (c : Cib) (skip : List Key := [])
    (reordered : Bool := false) : Out :=
  if seq == n.pingSeq && !n.pingModified && (reordered || !sameDigest skip c n.cib) then
    { node := n, sends := [(some src, .replace n.cib)], notes := [.differs src n.cib.version c.version] }
  else { node := n }

/-- Whether a node's CIB may still have the marks of a comparison with a replacement that it refused
as older (`Node.refused`), after a step from `n` with the outcome `out`: it refused one in the
step, or it had them before and neither changed its CIB, nor took a copy, nor processed a
transaction.

upstream: lib/cib/cib_utils.c:cib_perform_op @ Pacemaker-2.1.11 (which compares a replacement with
the CIB it keeps) -/
def marksStay (n : Node) (out : Out) (transaction : Bool) : Bool :=
  out.notes.any (· matches .notApplied ..) || (n.refused && out.node.cib == n.cib &&
    !out.notes.any (· matches .replaced ..) && !transaction)

/-- Process one delivery (`skip` as for `sameDigest`).

upstream: daemons/based/based_callbacks.c:cib_peer_callback @ Pacemaker-2.1.11 (with
`parse_peer_options_v2`, which picks the handler) -/
def deliver (self : NodeId) (n : Node) (d : Delivery) (skip : List Key := []) : Out :=
  match d with
  | .msg src (.request r) _ => processRequest n src r
  | .msg _ (.syncToAll host _) _ => processSyncToAll self n host
  | .msg src (.replace c) _ => processCopy n src c
  | .msg src (.ping seq) _ => processPing n src seq
  | .msg src (.pong seq c) _ => processPong n src seq c skip
  | .change => { node := n }

/-- The primary's timer for digests fires: it starts a new round and asks every node for its
digest.

upstream: daemons/based/based_callbacks.c:cib_digester_cb @ Pacemaker-2.1.11 -/
def pingTimer (n : Node) : Out :=
  let seq := n.pingSeq + 1
  { node := { n with pingSeq := seq, pingModified := false }, sends := [(none, .ping seq)] }

/-- The pending write to disk takes place: the disk holds the CIB as it is now, with
`num_updates` 0 and without its status section (as `cib_file_prepare_xml` writes it out, in
`cib_file_write_with_digest`).

upstream: daemons/based/based_io.c:write_cib_contents @ Pacemaker-2.1.11 -/
def writeDisk (n : Node) : Node :=
  { n with disk := { version := { n.cib.version with numUpdates := 0 },
                     content := savedOf n.cib.content },
           dirty := false }

/-- The CIB manager starts: it reads the CIB from disk without its status section (which the
cluster rebuilds), holds nothing else, and is to write that CIB to disk again.

upstream: daemons/based/pacemaker-based.c:startCib @ Pacemaker-2.1.11 (with `readCibXmlFile`,
which discards the status section, and `activateCibXml` with `to_disk`) -/
def startFromDisk (disk : Cib) : Node :=
  { cib := { disk with content := savedOf disk.content }, disk, dirty := true }

/-- Compare two versions as the DC compares generation tuples: the first of `admin_epoch`,
`epoch`, `num_updates` that differs decides; negative when `a` is lower.

upstream: daemons/controld/controld_join_dc.c:compare_int_fields @ Pacemaker-2.1.11 (over
the fields in the order `do_dc_join_filter_offer` takes them) -/
def compareVersions (a b : Version) : Ordering :=
  if a.adminEpoch != b.adminEpoch then compare a.adminEpoch b.adminEpoch
  else if a.epoch != b.epoch then compare a.epoch b.epoch
  else compare a.numUpdates b.numUpdates

/-- The best offer after the DC `dc` receives the offer of `m` with version `v`: the first
offer, then a later one whose version is higher, or the same when it is the DC's own.

upstream: daemons/controld/controld_join_dc.c:do_dc_join_filter_offer @ Pacemaker-2.1.11
(how it updates `max_generation_from`) -/
def betterOffer (dc : NodeId) (best : Option (NodeId × Version)) (m : NodeId) (v : Version) :
    Option (NodeId × Version) :=
  match best with
  | none => some (m, v)
  | some (b, bv) => match compareVersions bv v with
    | .lt => some (m, v)
    | .eq => if m == dc then some (m, v) else some (b, bv)
    | .gt => some (b, bv)

/-- The node whose offer is best among offers received in order, starting with none.

upstream: daemons/controld/controld_join_dc.c:do_dc_join_filter_offer @ Pacemaker-2.1.11
(its updates of `max_generation_from`, one offer after another) -/
def bestOffer (dc : NodeId) (offers : List (NodeId × Version)) : Option NodeId :=
  (offers.foldl (fun best (m, v) => betterOffer dc best m v) none).map (·.1)

/-- The DC `self` finalizes its join: it asks for the CIB of the best offer to be sent to all
nodes. When that is its own (or no node offered), its CIB manager broadcasts its CIB; else it
broadcasts the request, for the node that made the best offer (which may have left since: then
no node acts on it), with the versions `held` that the running nodes of its part hold (recorded
for the property `join-highest` only), and records that node until the answer arrives
(`Join.syncFrom`). The request reaches the DC's own CIB
manager over IPC, so upstream it may take its snapshot after other steps; the model takes it
in this step, or, in trace validation, may take it later (`Kind.syncLate`), as it may forward
the request for the CIB of another node later.

upstream: daemons/controld/controld_join_dc.c:do_dc_join_finalize @ Pacemaker-2.1.11 (with
`cib_sync_from` and daemons/based/based_callbacks.c:parse_local_options_v2) -/
def finalize (self : NodeId) (n : Node) (j : Join) (held : List (NodeId × Version)) : Out :=
  let n := { n with join := some { j with finalized := true } }
  match j.best.map (·.1) with
  | some host => if host == self then { node := n, sends := [(none, .replace n.cib)] }
    else { node := { n with join := some { j with finalized := true,
                                                  syncFrom := some host } },
           sends := [(none, .syncToAll host held)] }
  | none => { node := n, sends := [(none, .replace n.cib)] }

end PcmkVerif.Model.Cib
