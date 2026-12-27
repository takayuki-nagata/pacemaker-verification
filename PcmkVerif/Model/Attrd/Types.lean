-- SPDX-License-Identifier: GPL-2.0-or-later
import PcmkVerif.Model.Basic

/-!
# The attribute manager: data

The data of `pacemaker-attrd` (`daemons/attrd/`) that the model keeps, and the messages
between the nodes. Names, attribute names and values are numbers here:

* a node is its index (`NodeId`), which is also its name;
* attribute 0 is `#attrd-protocol`, the others are attributes that clients set;
* a value that a client sets is the number of its request (from 1), so that every request
  sets a value of its own; `#attrd-protocol` always has the value `protocolVersion`.

The CIB, dampening (the delay of writes to the CIB; requests that change only the delay are
modelled, as updates that change no value), regular expressions, value expansion (`++`),
private attributes, utilization sets, Pacemaker Remote nodes and the operations other than
updates are not modelled.
-/

namespace PcmkVerif.Model.Attrd

/-- A cluster node, by index; its index is also its name.

upstream: none (nodes are named by numbers in the model) -/
abbrev NodeId := Nat

/-- An attribute name, by number; 0 is `#attrd-protocol`.

upstream: none (attribute names are numbered in the model) -/
abbrev AttrId := Nat

/-- An attribute value: the number of the request that set it, or `protocolVersion`.

upstream: none (values are numbered in the model) -/
abbrev Val := Nat

/-- The attribute by which each attribute manager announces its protocol version.

upstream: include/crm/crm.h:CRM_ATTR_PROTOCOL @ Pacemaker-2.1.11 -/
def protocolAttr : AttrId := 0

/-- The protocol version (`"6"` upstream; the model only needs one value that every node
announces, and that supports confirmations and multiple operations).

upstream: daemons/attrd/pacemaker-attrd.h:ATTRD_PROTOCOL_VERSION @ Pacemaker-2.1.11 -/
def protocolVersion : Val := 0

/-- The value an attribute manager holds for one attribute and node: `current` (`none` is
`NULL`) and the flag `attrd_value_from_peer`.

upstream: daemons/attrd/pacemaker-attrd.h:attribute_value_s @ Pacemaker-2.1.11 -/
structure Value where
  current : Option Val
  fromPeer : Bool
  deriving BEq, Hashable, Repr

/-- The values one attribute manager holds, for attribute `attr` and node `host`, kept
sorted by `(attr, host)` with one entry per pair (the hash tables `attributes` and their
`values`).

upstream: daemons/attrd/pacemaker-attrd.h:attribute_value_s @ Pacemaker-2.1.11 -/
structure Entry where
  attr : AttrId
  host : NodeId
  value : Value
  deriving BEq, Hashable, Repr

/-- A sync point a client waits for (`--wait=local` or `--wait=cluster`).

upstream: daemons/attrd/pacemaker-attrd.h:attrd_sync_point @ Pacemaker-2.1.11 -/
inductive SyncPoint where
  | local
  | cluster
  deriving BEq, Hashable, Repr, DecidableEq

/-- The state of the election of the writer, as `election_state(writer)` reports it
(`none` is `election_start`: the node has not taken part in an election yet).

upstream: include/crm/cluster/election_internal.h:election_result @ Pacemaker-2.1.11 -/
inductive Election where
  | none
  | inProgress
  | lost
  | won
  deriving BEq, Hashable, Repr, DecidableEq

/-- One value in a message: the XML element of `attrd_add_value_xml` (or of a client's
request), with the attribute, the node and the value (`none`: no value attribute).

upstream: daemons/attrd/attrd_attributes.c:attrd_add_value_xml @ Pacemaker-2.1.11 -/
structure ValueXml where
  attr : AttrId
  host : NodeId
  value : Option Val
  /-- The attribute's write delay in seconds (`PCMK__XA_ATTR_DAMPENING`; 0 also when the
  element has none). -/
  delay : Nat := 0
  deriving BEq, Hashable, Repr

/-- The body of an update: the request itself carries the value (`single`), or it has
child elements, each with its element name and its value (`children`). The peer applies
only children named `op` (`attrd_peer_update`); `attrd_broadcast_value` sends one child
named `attrd_add_value_xml`.

Three more forms: `both`, a request of task `update-both` (`attrd_updater -B`), whose value is
applied as that of `single`, after its write delay; `allHosts`, a value without a node, which
the peer applies to every node it holds a value of the attribute for (only
`attrd_send_protocol` sends one, while the daemon does not know its own name yet); and `delay`,
a request of task `update-delay` (`attrd_updater -Y`), which only changes the attribute's write
delay.

Write delays are whole seconds, as `attrd_add_value_xml` sends them.

upstream: daemons/attrd/attrd_corosync.c:attrd_peer_update @ Pacemaker-2.1.11 -/
inductive Body where
  | single (v : ValueXml)
  | children (cs : List (String × ValueXml))
  | allHosts (attr : AttrId) (value : Option Val)
  | both (v : ValueXml)
  | delay (attr : AttrId) (host : NodeId) (delay : Nat)
  deriving BEq, Hashable, Repr

/-- A message between attribute managers, sent with `attrd_send_message`. Every message
carries `writer`, whether its sender's election state was `won` (`attrd_xml_add_writer`).

* `update`: task `update` (or `update-both`, `update-delay`: see `Body`), with the call ID
  (only a request with a sync point has one), the sync point and whether the sender asks for a
  confirmation (`PCMK__XA_CONFIRM`);
* `syncResponse`: task `sync-response` with the values as children;
* `confirm`: task `confirm` for a call ID;
* `vote`, `noVote`: the messages of the election of the writer (`election_vote`,
  `send_no_vote` of lib/cluster/election.c), which carry no `writer`: a node's candidacy
  in its round `round` of the election, and the answer of a node that lost to that vote,
  sent to the candidate only. The vote's CPU time is not modelled (see `Ctx`).

upstream: daemons/attrd/attrd_messages.c:attrd_send_message @ Pacemaker-2.1.11 -/
inductive Msg where
  | update (body : Body) (callid : Option Nat) (sync : Option SyncPoint) (confirm : Bool)
      (writer : Bool)
  | syncResponse (values : List ValueXml) (writer : Bool)
  | confirm (callid : Nat) (writer : Bool)
  | vote (round : Nat)
  | noVote (round : Nat)
  deriving BEq, Hashable, Repr

/-- What kind of message a message is, as the log line of its sending shows it: the task in
its payload (`task`, one of the attribute manager's commands `PCMK__ATTRD_CMD_*` of
include/crm_internal.h, or `crm_task`, `CRM_OP_VOTE` or `CRM_OP_NOVOTE`, for the election's),
`update` with any body but those of `updateBoth` (an update with a write delay) and
`updateDelay` (a write delay only).

upstream: lib/cluster/cpg.c:send_cpg_text @ Pacemaker-2.1.11 (its line `Queueing CPG
message`, which shows the start of the payload) -/
inductive MsgKind where
  | update
  | updateBoth
  | updateDelay
  | syncResponse
  | confirm
  | vote
  | noVote
  deriving BEq, Hashable, Repr, DecidableEq

/-- The kind of a message.

upstream: daemons/attrd/attrd_messages.c:attrd_send_message @ Pacemaker-2.1.11 -/
def Msg.kind : Msg → MsgKind
  | .update (.delay ..) .. => .updateDelay
  | .update (.both ..) .. => .updateBoth
  | .update .. => .update
  | .syncResponse .. => .syncResponse
  | .confirm .. => .confirm
  | .vote _ => .vote
  | .noVote _ => .noVote

/-- What corosync delivers to a node's attribute manager, in order: a message from a node
(`direct` when it was sent to this node only, as CPG sends a message to one node: a
multicast in the total order that only that node delivers), or a change of a peer's
membership in the attribute manager's process group: it joined or left.

The library derives a peer's state from its process in the group (`crm_update_peer_proc`
with `autoreap`, which the attribute manager leaves on): when the peer's attribute manager
leaves, whether its node was lost or only its process, the callback hears first that the
process is gone (`crm_status_processes`) and then that the peer is lost
(`crm_status_nstate`); when it joins, that the process is there and the peer a member. One
delivery stands for both.

upstream: daemons/attrd/attrd_corosync.c:attrd_peer_change_cb @ Pacemaker-2.1.11 (and
lib/cluster/membership.c:crm_update_peer_proc) -/
inductive Delivery where
  | msg (src : NodeId) (m : Msg) (direct : Bool)
  | joined (peer : NodeId)
  | lost (peer : NodeId)
  deriving BEq, Hashable, Repr

/-- A client waiting for a sync point: the waitlist of `attrd_sync.c`, keyed by `key`. The
client is the one that sent request `request` (the model's number of the request; upstream,
`client_id`).

upstream: daemons/attrd/attrd_sync.c:waitlist_node @ Pacemaker-2.1.11 -/
structure Waiting where
  key : Nat
  syncPoint : SyncPoint
  request : Nat
  deriving BEq, Hashable, Repr

/-- An update that waits for confirmations from the `respondents` (the table
`expected_confirmations`, keyed by the call ID). When none is left, the client of
`request` that waits for the cluster sync point is acknowledged.

upstream: daemons/attrd/attrd_sync.c:confirmation_action @ Pacemaker-2.1.11 -/
structure Expected where
  callid : Nat
  respondents : List NodeId
  request : Nat
  deriving BEq, Hashable, Repr

/-- Whether a node runs, is frozen (it takes no step and is not a member, but keeps its
state), or is down; or whether its attribute manager is starting: it has joined the process
group (`joining`), and has then sent its protocol version to itself (`connected`), but does
not process deliveries yet (its main loop has not started), while the members may already
send to it; or whether its attribute manager has met undefined behaviour and is ending
(`failed`): it has lost its state and takes no step, but its process is still a member of the
group until it exits.

upstream: none (the fault model of docs/METHODOLOGY.md) -/
inductive Status where
  | running
  | hung
  | down
  | joining
  | connected
  | failed
  deriving BEq, Hashable, Repr, DecidableEq

/-- The state of one node's attribute manager, and what corosync has delivered to it but
it has not processed yet (`inbox`).

* `values`: the attribute values (sorted, see `Entry`);
* `attrs`: the attributes the node knows (the table `attributes`, sorted), which outlive
  their values: `attrd_peer_remove` removes only values;
* `delays`: the write delays of the attributes that have one (`timeout_ms`, in seconds,
  sorted by attribute);
* `timers`: the attributes whose write delay is running (`timer`, sorted), or was: the model
  takes the end of one only where it starts an election (`Node.electingTimers`);
* `peers`: the nodes of the peer cache that are active, itself included (sorted), as the
  changes of membership it has processed leave them;
* `writer`: `peer_writer`; `election`: the state of the election; `round`: its counter of
  the elections it started; `voted`: the nodes whose votes for it it has recorded in the
  current round (sorted; none when there is no table);
* `protocolPeers`: the nodes in `peer_protocol_vers` (sorted);
* `waitKey`: `waitlist_client`, the last key given to a waiting client;
* `waitlist`, `expected`: the tables of `attrd_sync.c`;
* `inbox`: what corosync delivered to the node and it has not processed yet;
* `outbox`: the messages it sent that corosync has not put in its total order yet (`dest`
  none for a broadcast), lost when it stops.

upstream: daemons/attrd/pacemaker-attrd.c:main @ Pacemaker-2.1.11 (the daemon's globals) -/
structure Node where
  status : Status := .running
  values : List Entry := []
  attrs : List AttrId := []
  delays : List (AttrId × Nat) := []
  timers : List AttrId := []
  peers : List NodeId := []
  writer : Option NodeId := none
  election : Election := .none
  round : Nat := 0
  voted : Option (List NodeId) := none
  protocolPeers : List NodeId := []
  waitKey : Nat := 0
  waitlist : List Waiting := []
  expected : List Expected := []
  inbox : List Delivery := []
  outbox : List (Option NodeId × Msg) := []
  deriving BEq, Repr

/-- The hash of the first `n` elements of a list, without making a list of them.

upstream: none (for the sets of states of the searches) -/
def hashFirst {α : Type} [Hashable α] : Nat → List α → UInt64
  | n + 1, a :: l => mixHash (hash a) (hashFirst n l)
  | _, _ => 7

/-- The hash of a node's state, with only the first four entries of `waitlist` and `expected`, which
have hundreds in a trace: nodes that differ only in the others have the same hash, which costs a
search only a comparison. (Explorations have no more than a few.)

upstream: none (for the sets of states of the searches) -/
def Node.hashShort (n : Node) : UInt64 :=
  mixHash (hash n.status) <| mixHash (hash n.values) <| mixHash (hash n.attrs) <|
    mixHash (hash n.delays) <| mixHash (hash n.timers) <| mixHash (hash n.peers) <|
    mixHash (hash n.writer) <| mixHash (hash n.election) <| mixHash (hash n.round) <|
    mixHash (hash n.voted) <| mixHash (hash n.protocolPeers) <| mixHash (hash n.waitKey) <|
    mixHash (hashFirst 4 n.waitlist) <| mixHash (hashFirst 4 n.expected) <|
    mixHash (hash n.inbox) (hash n.outbox)

instance : Hashable Node := ⟨Node.hashShort⟩

end PcmkVerif.Model.Attrd
