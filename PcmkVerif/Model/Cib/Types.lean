-- SPDX-License-Identifier: GPL-2.0-or-later
import PcmkVerif.Model.Cib.Version

/-!
# The replicated CIB: data

The data of the model of the CIB managers (`pacemaker-based`) of a cluster, which hold one
copy each of the CIB and keep them alike, and of the part of the controller
(`pacemaker-controld`) that tells them which copy wins when nodes join (the join).

**The content of a CIB** is abstracted to a map from keys to values: a key stands for an
element of the configuration section or of the status section, or for an attribute of the element
`cib` itself, a value for its contents.
Two CIBs that differ in the version or the map have different digests
(`calculate_xml_versioned_digest` covers the version attributes and the whole tree, but for the
attributes it filters out, which record who made the last change: trace validation names those that
are in the map, `Bounds.undigested`). The digest also depends on the order of the elements in the
tree, which the map does not hold: two nodes with the same version that created the same elements
of one parent in different orders have different digests, and a primary whose CIB has not changed
since it asked for the digests then sends its copy to the other. Requests that each set a value of
their own do not rule this out: two elements that the nodes created in different orders, as on the
two sides of a partition, are enough, until a copy replaces one of the two CIBs. In explorations two
CIBs with the same version and map have the same digest, so the model does not do that there; in trace
validation their digests may differ (`Bounds.reorders`), without the model knowing whether the
orders do. The model does not represent the XML itself, the
schema, access control or the other sections.

**Modes.** The model follows the CIB managers in the mode in which every node applies every
change itself (not `cib_legacy_mode`): a client's change is broadcast and each node applies
it in the order corosync delivers it, counting its own version.
-/

namespace PcmkVerif.Model.Cib

/-- A node, by index.

upstream: none (the model's names of the nodes) -/
abbrev NodeId := Nat

/-- An element of the CIB: in the configuration section, or outside it (`status`), with a number
to tell elements of one section apart. Outside the configuration are the elements of the status
section and, marked `root`, the attributes of the element `cib` itself (`have-quorum`, say): a
change of either counts `num_updates` (`is_config_change`), but a write to disk and a start keep the
attributes of `cib`, where they drop the status section (`savedOf`). The exception is `dc-uuid`,
which a start removes (`readCibXmlFile`): it belongs with the status section here. No key of the
configuration is marked `root`.

upstream: include/crm/common/xml_names.h:PCMK_XE_CONFIGURATION @ Pacemaker-2.1.11
(and `PCMK_XE_STATUS`, the two sections the model has elements in, and `PCMK_XE_CIB`) -/
structure Key where
  status : Bool
  id : Nat
  root : Bool := false
  deriving BEq, Hashable, Repr, DecidableEq

/-- The contents of an element, abstracted to a number.

upstream: none (the model's abstraction of the contents of an element) -/
abbrev Val := Nat

/-- Whether key `a` sorts before key `b`: configuration before status, status before the attributes
of `cib`, then by number.

upstream: none (canonical form of the model's maps) -/
def Key.lt (a b : Key) : Bool :=
  (!a.status && b.status) || (a.status == b.status &&
    ((!a.root && b.root) || (a.root == b.root && a.id < b.id)))

/-- A CIB: its version and its content, a map from keys to values held as a list sorted by
key without repeated keys (`setKey` keeps it so), so that equal maps are equal lists.

upstream: lib/cib/cib_utils.c:cib_version_details @ Pacemaker-2.1.11 (the version; the
content is the model's abstraction of the tree) -/
structure Cib where
  version : Version
  content : List (Key × Val) := []
  deriving Repr, DecidableEq

/-- The hash of a CIB: of its version only, as the content may have hundreds of elements in a trace.
CIBs of one version may differ, as those of two parts do that each made changes; the rest of the state
usually tells such states apart, and where it does not, a search only makes a comparison more.

upstream: none (for the sets of states of the searches) -/
def Cib.hashVersion (c : Cib) : UInt64 := hash c.version

instance : Hashable Cib := ⟨Cib.hashVersion⟩

/-- The value of `k` in a content, if any.

upstream: none (access to the model's maps) -/
def lookup (content : List (Key × Val)) (k : Key) : Option Val :=
  (content.find? (·.1 == k)).map (·.2)

/-- Set `k` to `v` in a sorted content, keeping it sorted.

upstream: none (access to the model's maps) -/
def setKey (k : Key) (v : Val) : List (Key × Val) → List (Key × Val)
  | [] => [(k, v)]
  | (k', v') :: rest =>
    if k == k' then (k, v) :: rest
    else if k.lt k' then (k, v) :: (k', v') :: rest
    else (k', v') :: setKey k v rest

/-- Remove `k` from a sorted content, if it is there.

upstream: none (access to the model's maps) -/
def eraseKey (k : Key) (content : List (Key × Val)) : List (Key × Val) :=
  content.filter (·.1 != k)

/-- Apply changes to a content in order: set a key to a value, or (none) remove it.

upstream: none (access to the model's maps) -/
def applyChanges (content : List (Key × Val)) (changes : List (Key × Option Val)) :
    List (Key × Val) :=
  changes.foldl (fun c (k, v) => match v with
    | some v => setKey k v c
    | none => eraseKey k c) content

/-- The configuration section of a content: its entries whose keys are not outside it.

upstream: none (access to the model's maps) -/
def configOf (content : List (Key × Val)) : List (Key × Val) :=
  content.filter (!·.1.status)

/-- What a node starts with of a content that was written to disk: all but the status section, so the
configuration section and the attributes of `cib` itself. (The write keeps `dc-uuid`, which counts
as part of the status section here, and only the start removes it. The model drops it at the write,
which makes no difference, as only a start reads the disk.)

upstream: lib/cib/cib_file.c:cib_file_prepare_xml @ Pacemaker-2.1.11 (and
daemons/based/based_io.c:readCibXmlFile) -/
def savedOf (content : List (Key × Val)) : List (Key × Val) :=
  content.filter fun (k, _) => !k.status || k.root

/-- What a node's CIB manager is asked to do on behalf of a client, broadcast to every node:

* `modify k v`: `cibadmin --modify` of the element `k`, which sets it to `v`;
* `replace c`: `cibadmin --replace` of the whole CIB with `c`;
* `patch changes needs strict`: one request of a daemon that sets several elements, or removes
  them (none), as the controller removes a node's transient attributes (`cib_delete` with
  `cib_multiple`), and that changes nothing in a CIB without the elements `needs`, each with its
  value: it then fails if it is `strict` (`cib_modify` of a missing element without
  `cib_can_create`), and else succeeds (`cib_delete` by an XPath that names an attribute's value);
* `transaction subs`: a daemon's transaction (`cib_commit_transact`) of requests `subs`, each of
  them the changes of a `patch` without conditions, as the attribute manager writes the values of
  an attribute for every node.

upstream: lib/cib/cib_ops.c:cib_process_modify @ Pacemaker-2.1.11
(and `cib_process_replace`, `cib_process_delete` and
daemons/based/based_messages.c:cib_process_commit_transaction, the operations of the requests) -/
inductive Request where
  | modify (k : Key) (v : Val)
  | replace (c : Cib)
  | patch (changes : List (Key × Option Val)) (needs : List (Key × Val) := [])
      (strict : Bool := false)
  | transaction (subs : List (List (Key × Option Val)))
  deriving BEq, Hashable, Repr

/-- A message between CIB managers:

* `request r`: a client's change, broadcast by the node the client asked
  (`forward_request`), which every node applies;
* `syncToAll host held`: the request of the controller of the DC that `host` send its CIB to
  all nodes (`cib_sync_from`, op `PCMK__CIB_REQUEST_SYNC_TO_ALL` with `PCMK__XA_CIB_HOST`),
  which only `host` acts on. `held` is not part of the message upstream: it records, for the
  property `join-highest` (`PcmkVerif.Model.Cib.Properties`), the versions of the CIBs that the
  running nodes of the DC's part held when it asked, less those of nodes that have left the
  part of the node asked since (`State.forgetHeld`); no step of the model reads it, but states
  that differ only in it are distinct, which enlarges the explored state space;
* `replace c`: a copy of the sender's whole CIB `c` that replaces the receiver's
  (`sync_our_cib`, marked as an update so that the receiver keeps the version of `c`), sent to
  every node at a join or to one node after a ping;
* `ping seq`: the primary's request for digests (`cib_digester_cb`), round `seq`;
* `pong seq c`: a node's answer to the ping of round `seq`, with its digest and its CIB `c`
  (`cib_process_ping`); the model compares the CIBs for the digests (`sameDigest`).

upstream: daemons/based/based_messages.c:sync_our_cib @ Pacemaker-2.1.11 (and
`cib_digester_cb`, `cib_process_ping`, `forward_request`, which build them) -/
inductive Msg where
  | request (r : Request)
  | syncToAll (host : NodeId) (held : List (NodeId × Version))
  | replace (c : Cib)
  | ping (seq : Nat)
  | pong (seq : Nat) (c : Cib)
  deriving BEq, Hashable, Repr

/-- What corosync delivers to a CIB manager: a message from `src` (`direct` when it was sent
to this node only), or a change of the membership (`change`). The CIB manager does nothing
with a change of membership that the model covers, but the change keeps its place in the
order of deliveries: corosync delivers every message of a membership before its change,
which bounds what a node may miss at a split (see `Cluster`).

upstream: daemons/based/based_callbacks.c:cib_peer_callback @ Pacemaker-2.1.11 (and
lib/cluster/cpg.c, the delivery of messages and of changes of membership) -/
inductive Delivery where
  | msg (src : NodeId) (m : Msg) (direct : Bool)
  | change
  deriving BEq, Hashable, Repr

/-- The join that the DC runs (`controld_join_dc.c`): the nodes it waits for (`members`), those
of them that have made their offer in this round, each with the version of its CIB in the
offer (`offered`, the generation tuple of its join request), the best offer so far with the
node that made it (`max_generation_from` and `max_generation_xml`: the version of that node's
CIB as it read it when it made the offer, the generation tuple of its join request), and
whether it has finalized the join (asked for the sync of the best CIB), and, once it has asked
another node for its CIB, that node (`syncFrom`, until the copy reaches the DC's CIB manager:
the callback of `cib_sync_from`).
Only a new round of a full join forgets the best offer (`start_join_round`): a join offered to
one node keeps it.

upstream: daemons/controld/controld_join_dc.c:do_dc_join_filter_offer @ Pacemaker-2.1.11
(the join phases, `max_generation_from` and `max_generation_xml`) -/
structure Join where
  members : List NodeId
  offered : List (NodeId × Version) := []
  best : Option (NodeId × Version) := none
  finalized : Bool := false
  syncFrom : Option NodeId := none
  deriving BEq, Hashable, Repr

/-- Whether a node runs or is down.

upstream: none (the fault model of docs/METHODOLOGY.md) -/
inductive Status where
  | running
  | down
  deriving BEq, Hashable, Repr, DecidableEq

/-- The state of one node: of its CIB manager and of the part of its controller that the
join uses, and what corosync has delivered to it but it has not processed yet.

* `cib`: the CIB in memory (`the_cib`);
* `disk`: the CIB on disk, which the node reads when it starts;
* `dirty`: a write of the CIB to disk is pending (`cib_writer` triggered);
* `primary`: whether the CIB manager is the primary instance (`based_is_primary`), as the
  controller of the DC sets it;
* `pingSeq`: the last round of digests it requested (`ping_seq`); `pingModified`: whether
  its CIB may have changed since (`ping_modified_since`);
* `dc`: whether its controller is the DC; `join`: the join it runs as DC, if any;
* `lateSyncs`: the nodes whose CIB its controller, as DC, has asked to be sent to all nodes, in
  order, by requests that its CIB manager has not processed yet (`Bounds.lateSyncs`);
* `answers`: the answers to offers of a join that its controller sent and the DC has not accepted
  yet, in order, each with the DC it is for and the version its CIB had then (`Bounds.answers`;
  empty when that is false);
* `refused`: whether its CIB manager refused a replacement as older, and since then neither
  changed its CIB, nor took a copy, nor processed a transaction (`Bounds.moves`; false when that
  is 0);
* `inbox`: what corosync delivered and it has not processed yet;
* `outbox`: the messages it sent that corosync has not put in its total order yet (`dest`
  none for a broadcast), lost when it stops.

upstream: daemons/based/pacemaker-based.c:main @ Pacemaker-2.1.11 (the daemon's globals,
and those of daemons/controld/controld_join_dc.c the join uses) -/
structure Node where
  status : Status := .running
  cib : Cib
  disk : Cib
  dirty : Bool := false
  primary : Bool := false
  pingSeq : Nat := 0
  pingModified : Bool := false
  dc : Bool := false
  join : Option Join := none
  lateSyncs : List NodeId := []
  answers : List (NodeId × Version) := []
  refused : Bool := false
  inbox : List Delivery := []
  outbox : List (Option NodeId × Msg) := []
  deriving BEq, Hashable, Repr

/-- What a step logs, as far as trace validation will need it:

* `replaced src old new`: `cib_process_replace` applied a replacement from `src` (line 391,
  "Replaced %d.%d.%d with %d.%d.%d from %s");
* `notApplied src new old`: it refused one as older (line 385, "Replacement %d.%d.%d from
  %s not applied to %d.%d.%d");
* `setDc dc`: the controller set its DC (`update_dc`, "Set DC to %s");
* `offered dc member`: the controller of the DC `dc` accepted the offer of `member` in its join
  (`do_dc_join_filter_offer`, "Accepting join-%d request from %s", logged at debug in one of
  three forms: the first offer of the round, a better one than the best so far, or another; a
  request it refuses logs no such line);
* `answered dc`: the node's controller answered an offer of a join by the DC `dc`
  (`join_query_callback`, "Respond to join offer join-%s from %s", logged at debug), with the
  version of its CIB then;
* `finalized dc host`: the controller of the DC `dc` finalized its join, asking for the CIB of
  `host` (`do_dc_join_finalize`, "Finalizing join-%d for %d node%s", logged at debug with
  "(sync'ing from local CIB)" when `host` is `dc`, at notice with "(sync'ing CIB from %s)"
  otherwise);
* `applied src ver`: the CIB manager processed a modification, a daemon's request or a
  transaction that `src` broadcast, leaving its CIB at version `ver` (`cib_process_request`,
  "Completed %s operation for section %s: %s (rc=%d, origin=%s/%s/%s, version=%s.%s.%s)", logged
  at info for every successful update). The CIB manager logs that line for replacements too,
  and for each request of a transaction (with the version of the working copy after that
  request): the model
  notes replacements by `replaced` and `notApplied`, and the requests of a transaction not at
  all;
* `wrote ver`: the CIB manager wrote its CIB to disk, and the disk now holds version `ver`, which
  it did not before (`cib_file_write_with_digest`, "Wrote version %s.%s.0 of the CIB to disk
  (digest: %s)", logged at info for every write; the model notes no write that leaves the
  version on disk);
* `failed src ver`: the CIB manager refused a daemon's or client's request that `src` broadcast,
  as an element it changes is missing, leaving its CIB at version `ver` (`cib_process_request`,
  the line of `applied` with rc=-6, "No such device or address");
* `differs src own other`: the primary found that the digest in the answer of `src` to its last
  request is not its own, where its CIB has version `own` and that of `src` had `other`
  (`process_ping_reply`, "Local CIB %s.%s.%s.%s differs from %s: %s.%s.%s.%s %p", logged at notice),
  and sends `src` a copy.

upstream: lib/cib/cib_ops.c:cib_process_replace @ Pacemaker-2.1.11 (and
daemons/controld/controld_utils.c:update_dc, daemons/based/based_callbacks.c:cib_process_request,
daemons/based/based_callbacks.c:process_ping_reply,
daemons/controld/controld_join_client.c:join_query_callback,
daemons/controld/controld_join_dc.c:do_dc_join_filter_offer,
daemons/controld/controld_join_dc.c:do_dc_join_finalize,
lib/cib/cib_file.c:cib_file_write_with_digest) -/
inductive Note where
  | replaced (src : NodeId) (old new : Version)
  | notApplied (src : NodeId) (new old : Version)
  | setDc (dc : NodeId)
  | applied (src : NodeId) (ver : Version)
  | offered (dc member : NodeId)
  | answered (dc : NodeId)
  | finalized (dc host : NodeId)
  | wrote (ver : Version)
  | failed (src : NodeId) (ver : Version)
  | differs (src : NodeId) (own other : Version)
  deriving BEq, Repr

end PcmkVerif.Model.Cib
