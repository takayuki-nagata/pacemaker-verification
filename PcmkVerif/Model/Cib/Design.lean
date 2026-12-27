-- SPDX-License-Identifier: GPL-2.0-or-later
import PcmkVerif.Model.Cib.Version

/-!
# The replicated CIB: design properties

Statements of what the C code of the CIB manager and of the DC's join always does, read from
the code and written without a procedure: each says what holds of one step, not how the step
computes it. They are our reading of the implementation, **not** what Pacemaker should do
(that is `PcmkVerif.Spec`), and a disagreement with the specification is no error here.

They exist to find errors of the model of the copies (`PcmkVerif.Model.Cib.Node` and
`PcmkVerif.Model.Cib.Cluster`), which this module does not import: `PcmkVerif.Proofs.CibDesign`
shows that steps of the model satisfy them, and that the model has steps for what they say can
happen; `testbed/design_cib.py` checks those that the logs of the test bed show, without the
model. `coverage/design/cib.json` lists which of these checks each property has, and why one
is missing. The properties are the definitions with the prefix `design`.

Scope: the CIB managers outside the legacy mode (`cib_legacy_mode`), requests by privileged
clients that no access control list restricts, that do not write the version attributes
themselves, and that are no dry run and do not set `cib_inhibit_bcast`; versions below
`INT_MAX`. A request is well formed, asks for no feature set newer than the CIB manager's and
leaves a CIB that its schema allows, and a CIB sent to replace another has the digest it was sent
with: `cib_perform_op` and `cib_process_replace` refuse a request that does not, whatever else
holds. A transaction has only `modify` and `delete` requests. Writes to disk succeed, and a CIB
manager finds the CIB it wrote usable when it starts: after a write that fails it writes no more,
and it takes a backup, or an empty CIB, for one that is unusable.
-/

namespace PcmkVerif.Model.Cib.Design

/-- What a request that a CIB manager processes does: change or remove elements in the CIB it has
(`modify`, `delete`), replace the whole CIB for a client (`replace`) or with a copy that a peer
sent (`sync`, marked `PCMK__XA_CIB_UPDATE`), or commit a transaction.

upstream: lib/cib/cib_ops.c:cib_ops @ Pacemaker-2.1.11 (some of
its operations: not `cib_create`, `cib_erase` or `cib_upgrade`, for example) -/
inductive Op where
  | modify
  | delete
  | replace
  | sync
  | commit
  deriving DecidableEq, Repr

/-- What differs between the CIB before and after an operation, versions aside: nothing, something
outside the configuration section only, or something in it.

upstream: lib/common/patchset.c:is_config_change @ Pacemaker-2.1.11 (and `xml_document_dirty`) -/
inductive Change where
  | none
  | other
  | config
  deriving DecidableEq, Repr

/-- One request processed by one CIB manager, seen from outside.

* `before`, `after`: the version of the CIB in memory;
* `change`: what differs in its contents;
* `ok`: whether the operation succeeded;
* `input`: for `replace` and `sync`, the version of the CIB that is to replace it;
* `found`: whether what a `modify` or `delete` names is in the CIB; `mayCreate`: whether a
  `modify` may create it (`cib_can_create`);
* `writeBefore`, `writeAfter`: whether a write to disk is pending.

upstream: daemons/based/based_callbacks.c:cib_process_command @ Pacemaker-2.1.11 -/
structure Processed where
  op : Op
  before : Version
  after : Version
  change : Change
  ok : Bool
  input : Version := before
  found : Bool := true
  mayCreate : Bool := false
  writeBefore : Bool := false
  writeAfter : Bool := false

/-- Version `a` is lower than `b`: the first of `admin_epoch`, `epoch` and `num_updates` that
differs decides.

upstream: lib/cib/cib_ops.c:cib_process_replace @ Pacemaker-2.1.11 (its comparison) -/
def Lower (a b : Version) : Prop :=
  a.adminEpoch < b.adminEpoch ∨ (a.adminEpoch = b.adminEpoch ∧ (a.epoch < b.epoch ∨
    (a.epoch = b.epoch ∧ a.numUpdates < b.numUpdates)))

/-- The version of `v` counted once for a change `c`: `epoch` one more and `num_updates` 0 for the
configuration, else `num_updates` one more, and nothing for no change.

upstream: lib/common/patchset.c:xml_create_patchset @ Pacemaker-2.1.11 -/
def counted (v : Version) : Change → Version
  | .none => v
  | .other => { v with numUpdates := v.numUpdates + 1 }
  | .config => { v with epoch := v.epoch + 1, numUpdates := 0 }

/-- **The version never goes down** while a CIB manager runs, whatever it processes. (Upstream,
a request that writes `num_updates` itself can lower that field: outside the scope above.)

upstream: lib/cib/cib_utils.c:cib_perform_op @ Pacemaker-2.1.11 (with `cib_process_replace`) -/
def designVersionKept (p : Processed) : Prop := ¬ Lower p.after p.before

/-- **How a version is counted**: a change by a `modify` or `delete` counts once, by what it
changed, so an operation that changes nothing leaves the version.

upstream: lib/common/patchset.c:xml_create_patchset @ Pacemaker-2.1.11 -/
def designCounted (p : Processed) : Prop :=
  p.ok → (p.op = .modify ∨ p.op = .delete) → p.after = counted p.before p.change

/-- **A commit counts its requests and once more**, stated as a lower bound: one that changes the
configuration raises `epoch` by two or more and leaves `num_updates` 0, and one that changes only
other sections raises `num_updates` by two or more or, when its requests changed the
configuration and changed it back, `epoch`. (A commit after a refused replacement may count more,
for moves of elements that no request made: finding F-0014.)

upstream: daemons/based/based_transaction.c:based_commit_transaction @ Pacemaker-2.1.11 (and
lib/cib/cib_utils.c:cib_perform_op, around it and within it) -/
def designCommitCounted (p : Processed) : Prop :=
  p.ok → p.op = .commit → p.after.adminEpoch = p.before.adminEpoch ∧
    (p.change = .config → p.before.epoch + 2 ≤ p.after.epoch ∧ p.after.numUpdates = 0) ∧
    (p.change = .other → (p.after.epoch = p.before.epoch ∧
        p.before.numUpdates + 2 ≤ p.after.numUpdates) ∨ p.before.epoch < p.after.epoch)

/-- **An operation that fails changes nothing**: not the version, the contents or whether a write
is pending. (Upstream works on a copy of the CIB, except for the status section, where an
operation of several elements that fails at a later one is outside this statement: `Op` has
no such request.)

upstream: lib/cib/cib_utils.c:should_copy_cib @ Pacemaker-2.1.11 (and
daemons/based/based_callbacks.c:cib_process_command, which activates only a success) -/
def designFailureKeeps (p : Processed) : Prop :=
  p.ok = false → p.after = p.before ∧ p.change = .none ∧ p.writeAfter = p.writeBefore

/-- **When a `modify` or `delete` succeeds**: a `modify` of an element that is not there fails
unless it may create it, and changes nothing then; a `delete` succeeds whether or not
anything is there, and changes nothing when nothing is.

upstream: lib/cib/cib_ops.c:cib_process_modify @ Pacemaker-2.1.11 (and `cib_process_delete`,
`cib_process_xpath`) -/
def designMissing (p : Processed) : Prop :=
  (p.op = .modify → (p.ok = true ↔ p.found = true ∨ p.mayCreate = true)) ∧
  (p.op = .delete → p.ok = true ∧ (p.found = false → p.change = .none))

/-- **When a whole CIB is replaced**: exactly when the new one's version is not lower, so also
when it is equal. A copy that a peer sent then keeps its version. A client's replacement is
counted once from its own version, by whether it changed the configuration, unless it is the CIB
that was there: a different version alone is a change outside the configuration. (After a refused
replacement a client's next one may count more, or as a change of the configuration, for the same
reason as a commit, see `designCommitCounted`.)

upstream: lib/cib/cib_ops.c:cib_process_replace @ Pacemaker-2.1.11 (and
daemons/based/based_callbacks.c:cib_process_command, its `manage_counters`) -/
def designReplaced (p : Processed) : Prop :=
  (p.op = .replace ∨ p.op = .sync → (p.ok = true ↔ ¬ Lower p.input p.before)) ∧
  (p.ok → p.op = .sync → p.after = p.input) ∧
  (p.ok → p.op = .replace → p.after =
    if p.change = .none ∧ p.input = p.before then p.input
    else counted p.input (if p.change = .config then .config else .other))

/-- **What makes a write to disk pending**: a success that changed the configuration, and every
success of an operation that writes through (`cib__op_attr_writes_through`: replacements and
commits), whatever it changed; nothing else does.

upstream: daemons/based/based_callbacks.c:cib_process_command @ Pacemaker-2.1.11 (and
lib/cib/cib_ops.c:cib_ops, the flags) -/
def designWritePending (p : Processed) : Prop :=
  p.writeAfter = true ↔ p.writeBefore = true ∨ (p.ok = true ∧
    (p.change = .config ∨ p.op = .replace ∨ p.op = .sync ∨ p.op = .commit))

/-- The CIB on disk and in memory around a write or a start (`sameRoot`: the attributes of the
element `cib` itself are the same in both, but for the versions, those that record the last write and
who made the last change, and `dc-uuid`, which a write keeps and a start removes).

upstream: lib/cib/cib_file.c:cib_file_write_with_digest @ Pacemaker-2.1.11 -/
structure Disk where
  memory : Version
  disk : Version
  diskHasStatus : Bool
  memoryHasStatus : Bool
  sameConfig : Bool
  sameRoot : Bool
  writePending : Bool

/-- **What a write leaves on disk**: the configuration in memory at its version with `num_updates`
0, with the attributes of the element `cib` itself (`have-quorum`, say; `Disk.sameRoot` tells which
are left out), and no status section.

upstream: lib/cib/cib_file.c:cib_file_prepare_xml @ Pacemaker-2.1.11 -/
def designWritten (d : Disk) : Prop :=
  d.disk = { d.memory with numUpdates := 0 } ∧ d.diskHasStatus = false ∧ d.sameConfig = true ∧
    d.sameRoot = true

/-- **What a start reads**: the CIB on disk at its version, with the attributes of the element `cib`
itself (all but `dc-uuid`), without anything in the status section, and a write of it is pending at
once. It says nothing of a CIB on disk that lacks its schema or a version, which the start adds.

upstream: daemons/based/based_io.c:readCibXmlFile @ Pacemaker-2.1.11 (and
daemons/based/pacemaker-based.c:startCib) -/
def designStarted (d : Disk) : Prop :=
  d.memory = d.disk ∧ d.memoryHasStatus = false ∧ d.sameConfig = true ∧
    d.sameRoot = true ∧ d.writePending = true

/-- What may bear on the best offer that a DC holds: a new round of the whole join, an offer to
some nodes only (`do_dc_join_offer_one`: to one that asks and the DC, or to those not confirmed
yet), a node's leaving, and the acceptance of a node's request with the version of its CIB.

upstream: daemons/controld/controld_join_dc.c:do_dc_join_filter_offer @ Pacemaker-2.1.11 (and
`start_join_round`, `do_dc_join_offer_one`) -/
inductive JoinStep where
  | round
  | offerOne
  | leave
  | accept (node : Nat) (isDc : Bool) (version : Version)

/-- **The best offer**: only a new round of the whole join forgets it. An accepted request becomes
the best when none is held, when its version is higher, or when it is equal and the DC's own.

upstream: daemons/controld/controld_join_dc.c:start_join_round @ Pacemaker-2.1.11 (and
`do_dc_join_filter_offer`, which set `max_generation_from`) -/
def designBestOffer (step : JoinStep) (before after : Option (Nat × Version)) : Prop :=
  match step with
  | .round => after = none
  | .offerOne | .leave => after = before
  | .accept n isDc v => match before with
    | none => after = some (n, v)
    | some (b, bv) => (Lower bv v ∨ (bv = v ∧ isDc = true) → after = some (n, v)) ∧
        (¬ (Lower bv v ∨ (bv = v ∧ isDc = true)) → after = some (b, bv))

/-- A node's request to join, from the node's answer to the DC's offer to the DC's acceptance: the
versions of the node's CIB when it answered (when its CIB manager answered the controller's query)
and when the DC accepted the request, and the version the DC compares.

upstream: daemons/controld/controld_join_client.c:join_query_callback @ Pacemaker-2.1.11 (which
puts the attributes of the CIB it queried in the request, as its generation tuple) -/
structure JoinRequest where
  answered : Version
  accepted : Version
  compared : Version

/-- **The version of an offer** is the one that the node's CIB had when the node answered, not the
one it has when the DC accepts the request: an update in between makes the offer older than the
CIB.

upstream: daemons/controld/controld_join_client.c:join_query_callback @ Pacemaker-2.1.11 (and
daemons/controld/controld_join_dc.c:do_dc_join_filter_offer, which reads the request) -/
def designOfferVersion (r : JoinRequest) : Prop := r.compared = r.answered

/-- **Whose CIB a finalized join asks for**: that of the node with the best offer, the DC's own when
it holds none.

upstream: daemons/controld/controld_join_dc.c:do_dc_join_finalize @ Pacemaker-2.1.11 -/
def designFinalized (dc source : Nat) (best : Option (Nat × Version)) : Prop :=
  source = (best.map (·.1)).getD dc

/-- **When a CIB manager stops being the primary**: when its controller has lost an election, which it
tells the CIB manager at once (or disconnects from it as it stops, which is left out). So this may be while the election still goes on (`electing`) and the
controller counts as the DC (`dc`), before another node takes over, and not only after that.

upstream: daemons/controld/controld_election.c:do_election_count_vote @ Pacemaker-2.1.11 (and
daemons/controld/controld_fsa.c:do_state_transition on entering `S_PENDING`, which call
`set_secondary`; the CIB manager does it in
daemons/based/based_messages.c:cib_process_readwrite) -/
def designStepDown (electing dc : Bool) : Prop := electing = true ∨ dc = false

/-- The answer of a peer to a primary's request for digests, when the primary processes it.

* `latest`: it answers the last request that the primary made;
* `modified`: the primary processed an update since that request, whatever came of it, or was told
  to be the primary, as at every takeover of its controller as DC, also when it was already
  (`cib_primary` counts as a request that modifies);
* `digestsDiffer`: the digest in the answer is not that of the primary's CIB;
* `alike`: the CIB that the peer had when it answered and the primary's have the same version and
  the same elements and attributes with the same values, but for the attributes that a digest leaves
  out (`crm-debug-origin` and those that record who made the last change), whatever their order;
* `copied`: the primary sends the peer a copy of its CIB.

upstream: daemons/based/based_callbacks.c:process_ping_reply @ Pacemaker-2.1.11 (with
`cib_process_command`, lib/cib/cib_ops.c and lib/common/digest.c:pcmk__xa_filterable) -/
structure DigestAnswer where
  latest : Bool
  modified : Bool
  digestsDiffer : Bool
  alike : Bool
  copied : Bool

/-- **When a primary repairs a peer after comparing digests**: exactly when the answer is to its last
request, it was not marked as modified since (`DigestAnswer.modified`), and the digests differ. They do when the versions or
contents differ (collisions aside), and may when only the order of the elements or attributes does: the
digest is that of the text of the CIB, unsorted.

upstream: daemons/based/based_callbacks.c:process_ping_reply @ Pacemaker-2.1.11 (and
lib/common/digest.c:calculate_xml_digest_v2) -/
def designDigestCopy (a : DigestAnswer) : Prop :=
  (a.copied = true ↔ a.latest = true ∧ a.modified = false ∧ a.digestsDiffer = true) ∧
  (a.alike = false → a.digestsDiffer = true)

/-- Ten of the states of the controller: those that the join and the election use, and
`S_RECOVERY`, where the end of a phase without a join leads. Those of starting, stopping and
halting are left out.

upstream: daemons/controld/controld_fsa.h:S_INTEGRATION @ Pacemaker-2.1.11 (and the other
states). -/
inductive FsaState where
  | idle | election | integration | finalizeJoin | notDc | policyEngine | releaseDc | pending
  | transitionEngine | recovery
  deriving DecidableEq, Repr

/-- Seven of the inputs of the controller that start, advance or end a join: a node that appeared
(`nodeJoin`), a request to join, a lost DC or a vote to answer (`election`), an election won or
a failed sync (`electionDc`), the end of the two phases, and the release of the role.

Others do too and are left out, so the table does not say all that can start a join: `I_FAIL`,
`I_JOIN_RESULT`, `I_RESTART` and `I_RECOVERED`.

upstream: daemons/controld/controld_fsa.h:I_NODE_JOIN @ Pacemaker-2.1.11 (and the other inputs) -/
inductive Input where
  | nodeJoin | joinRequest | election | electionDc | integrated | finalized | releaseDc
  deriving DecidableEq, Repr

/-- What the controller does for the join on an input: offer to all (a new round) or to one node,
process a request, finalize, or none of these.

upstream: daemons/controld/controld_fsa.h:A_DC_JOIN_OFFER_ALL @ Pacemaker-2.1.11 (and
`A_DC_JOIN_OFFER_ONE`, `A_DC_JOIN_PROCESS_REQ`, `A_DC_JOIN_FINALIZE`) -/
inductive JoinAction where
  | none | offerAll | offerOne | processRequest | finalize
  deriving DecidableEq, Repr

/-- **The table of the join**: the state that an input leads to and what the controller does for
the join. A DC in whose cluster a node appears goes back to integration and offers it a join,
without an election and without a new round; a won election starts a new round, and so
does a failed sync.

upstream: daemons/controld/controld_matrix.c:fsa_next_states @ Pacemaker-2.1.11 (and
`fsa_actions`; tests/scripts/test_design_cib.py compares every entry) -/
def designTable : FsaState → Input → FsaState × JoinAction
  | .recovery, _ | .pending, .integrated | .pending, .finalized => (.recovery, .none)
  | .election, .nodeJoin | .election, .joinRequest => (.election, .none)
  | .notDc, .nodeJoin | .notDc, .joinRequest => (.notDc, .none)
  | .releaseDc, .nodeJoin | .releaseDc, .joinRequest => (.releaseDc, .none)
  | .pending, .nodeJoin | .pending, .joinRequest => (.pending, .none)
  | .integration, .joinRequest => (.integration, .processRequest)
  | _, .nodeJoin | _, .joinRequest => (.integration, .offerOne)
  | .releaseDc, .election => (.releaseDc, .none)
  | _, .election => (.election, .none)
  | .election, .electionDc | .integration, .electionDc | .finalizeJoin, .electionDc =>
    (.integration, .offerAll)
  | .releaseDc, .electionDc => (.releaseDc, .none)
  | .pending, .electionDc => (.pending, .none)
  | _, .electionDc => (.integration, .none)
  | .integration, .integrated => (.finalizeJoin, .finalize)
  | s, .integrated => (s, .none)
  | .finalizeJoin, .finalized => (.policyEngine, .none)
  | s, .finalized => (s, .none)
  | .notDc, .releaseDc => (.notDc, .none)
  | .pending, .releaseDc => (.pending, .none)
  | _, .releaseDc => (.releaseDc, .none)

end PcmkVerif.Model.Cib.Design
