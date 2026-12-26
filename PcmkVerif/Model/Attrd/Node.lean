-- SPDX-License-Identifier: GPL-2.0-or-later
import PcmkVerif.Model.Attrd.Types

/-!
# The attribute manager: one node

What one node's `pacemaker-attrd` does with a client's update, a message from a peer, a
change of membership and a timer, following the C functions named in each docstring. A
handler changes the node and records what it sends and which clients it answers (`Out`).

What the model leaves out of those functions: the CIB (writing, with the timer that retries a
failed write, the node XML IDs; of the write delay, the model keeps what starts elections and
what peers are told), the shutdown attribute, the comparison of the nodes' CPU time in an
election (see `Ctx`), logging (but see `Note`), and the checks of malformed XML. Only the
update, update-both and update-delay operations of clients are modelled, with the host always
given (`handle_missing_host` fills in the local node otherwise). -/

namespace PcmkVerif.Model.Attrd

/-- What a node makes of a vote or a no-vote: it records it (`Recorded`); ignores it, as the
sender is not an active peer (`Peer is not part of our cluster`) or as it has no election in
progress (`Not counting`); starts a new round, as it beats the vote (`pass`); or loses to
it (`lost`). (A vote or no-vote for a former
round of its own is ignored without a log line at debug level.)

upstream: lib/cluster/election.c:election_count_vote @ Pacemaker-2.1.11 -/
inductive Count where
  | recorded
  | foreign
  | ignored
  | pass
  | lost
  deriving BEq, Hashable, Repr, DecidableEq

/-- What a handler logs that trace validation compares with Pacemaker's log: one item per
log call that the model follows, with the model's values.

* `set`: a value changed (`Setting <attr>[<host>]: <old> -> <new> | from <peer>`);
* `same`: a value came again (`<attr>[<host>] from <peer> is unchanged`, at trace level);
* `kept`: a sync response's other value for the node itself was not taken (`local value
  ... takes priority over ... from <peer>`); these three with the peer whose message it was;
* `newWriter`, `otherWriter`, `lostWriter`: `Recorded new attribute writer`, `Detected
  another attribute writer`, `Lost attribute writer`;
* `lostVoter`: a peer that was not the writer left during an election (`Checking election status
  upon loss of voter`);
* `electionStarted`: `Starting an election to determine the writer`;
* `syncTo`, `protocolTo`: `Syncing values to` a peer or all, `Sending` (to a peer) or
  `Broadcasting` (to all) `attrd protocol version`;
* `delay`: an attribute's write delay changed (`Update attribute ... delay`);
* `broadcast`: a client's request is sent to the cluster (`Broadcasting <attr>[<host>]=<value>`,
  with ` (writer)` when the node has won);
* `alert`: the client of a request is answered at its sync point (`Alerting client ... for
  reached <sync point> sync point`);
* `gaveUp`: a client on the waitlist closed its connection, leaving so many on the waitlist (`<n>
  clients now on waitlist`);
* `timedOut`: confirmations for a request were awaited in vain (`Timed out waiting for
  confirmations for client`);
* `won`: `Recorded local node as attribute writer`;
* `sent`: a message was queued for the process group, to one node or to all (`Queueing CPG
  message <id> to <target>`, at trace level, with the start of the payload, which shows its
  kind; lib/cluster/cpg.c:send_cpg_text), with the state of the sender's election that every
  message but a vote or a no-vote carries (`attr_writer`, attrd_xml_add_writer);
* of the election (`lib/cluster/election.c`): `voteStarted`, a vote was sent (`Started
  election-attrd round ...`); `counted`, what came of a vote or a no-vote from a node
  (`Count`); `waiting`, how many of how many votes are missing (`still waiting on ... of
  ... votes`); `electionTimedOut`; and `presumed`, `Election lost, presuming ... is writer
  for now`.

upstream: daemons/attrd/attrd_corosync.c:update_attr_on_host @ Pacemaker-2.1.11 (and the
other functions named in the handlers that emit them) -/
inductive Note where
  | voteStarted (round : Nat)
  | counted (peer : NodeId) (round : Nat) (noVote : Bool) (result : Count)
  | waiting (missing members : Nat)
  | electionTimedOut
  | presumed (peer : NodeId)
  | set (attr : AttrId) (host : NodeId) (old new : Option Val) (peer : NodeId)
  | same (attr : AttrId) (host : NodeId) (value : Option Val) (peer : NodeId)
  | kept (attr : AttrId) (host : NodeId) (mine theirs : Option Val) (peer : NodeId)
  | newWriter (peer : NodeId)
  | otherWriter (peer : NodeId)
  | lostWriter (peer : NodeId)
  | lostVoter (peer : NodeId)
  | electionStarted
  | syncTo (peer : Option NodeId)
  | protocolTo (peer : Option NodeId)
  | delay (attr : AttrId) (delay : Nat)
  | broadcast (writer : Bool)
  | alert (request : Nat) (syncPoint : SyncPoint)
  | timedOut (request : Nat)
  | gaveUp (left : Nat)
  | won
  | sent (dest : Option NodeId) (kind : MsgKind) (election : Option Election)
  deriving BEq, Hashable, Repr, DecidableEq

/-- What a node's handlers emit: messages (`dest = none` broadcasts, `some p` sends to `p`
only), the answers to clients (the request and whether it succeeded), and whether the C
code has undefined behaviour on the way (see `doNotExpectFromPeer`).

upstream: daemons/attrd/attrd_messages.c:attrd_send_message @ Pacemaker-2.1.11 (and the
answers of `attrd_send_ack` and `pcmk__ipc_send_ack`) -/
structure Out where
  sends : List (Option NodeId × Msg) := []
  acks : List (Nat × Bool) := []
  ub : Bool := false
  notes : List Note := []
  deriving Repr

/-- The handlers work on the node, what they emit, and the node's own name. What depends on
something the model leaves out is a choice of the step (`choice`): whether the node loses to
another node's vote, which upstream compares the CPU time the two have used, and which a node
also loses to for some 2 seconds after its last loss (`LOSS_DAMPEN`) unless the writer has
left since. The outcomes of different comparisons need not fit together in the model, nor do
they always upstream: the CPU times grow, and a node reuses its own for some seconds.

upstream: none (the model's way of threading state through the handlers) -/
structure Ctx where
  self : NodeId
  node : Node
  out : Out := {}
  choice : Bool := false

/-- The handlers' monad.

upstream: none (the model's way of threading state through the handlers) -/
abbrev M := StateM Ctx

/-- Insert into a sorted list of distinct numbers.

upstream: none (canonical form of the model's sets) -/
def insertSorted (x : Nat) : List Nat → List Nat
  | [] => [x]
  | y :: ys => if x < y then x :: y :: ys else if x = y then y :: ys else y :: insertSorted x ys

/-- The entry for `(attr, host)`, if any.

upstream: none (lookup in the hash tables `attributes` and `a->values`) -/
def findEntry (values : List Entry) (attr : AttrId) (host : NodeId) : Option Value :=
  (values.find? fun e => e.attr = attr && e.host = host).map (·.value)

/-- Set the entry for `(attr, host)`, keeping the list sorted by `(attr, host)`.

upstream: none (`g_hash_table_replace` on `a->values`) -/
def setEntry (attr : AttrId) (host : NodeId) (v : Value) : List Entry → List Entry
  | [] => [{ attr, host, value := v }]
  | e :: es =>
    if attr < e.attr || (attr = e.attr && host < e.host) then { attr, host, value := v } :: e :: es
    else if attr = e.attr && host = e.host then { attr, host, value := v } :: es
    else e :: setEntry attr host v es

/-- Log a note, unless undefined behaviour (`Out.ub`) came before: what would follow it is
not known, and the step ends the daemon (`State.run`).

upstream: none (the model's record of the log calls it follows) -/
def note (n : Note) : M Unit :=
  modify fun c => if c.out.ub then c else { c with out.notes := c.out.notes ++ [n] }

/-- Emit a message, logging that it was queued (`Note.sent`), with the state of the node's
election unless it is a vote or a no-vote, which the election sends itself
(`lib/cluster/election.c`).

upstream: daemons/attrd/attrd_messages.c:attrd_send_message @ Pacemaker-2.1.11 -/
def send (dest : Option NodeId) (m : Msg) : M Unit := do
  modify fun c => { c with out.sends := c.out.sends ++ [(dest, m)] }
  let election := (← get).node.election
  note (.sent dest m.kind (if m matches .vote _ | .noVote _ then none else some election))

/-- Change the node's values.

upstream: none (the model's way of threading state through the handlers) -/
def modifyValues (f : List Entry → List Entry) : M Unit :=
  modify fun c => { c with node.values := f c.node.values }

/-- Whether the node's election state is `won`, which every message it sends carries.

upstream: daemons/attrd/attrd_elections.c:attrd_election_won @ Pacemaker-2.1.11 -/
def electionWon : M Bool := do
  return (← get).node.election = .won

/-- Start a round of the election: forget the votes recorded and send a vote to every node,
itself included. (Upstream first checks that the node itself is an active member, which it
is as soon as the model's node processes anything.)

upstream: lib/cluster/election.c:election_vote @ Pacemaker-2.1.11 -/
def electionVote : M Unit := do
  let round := (← get).node.round + 1
  modify fun c => { c with node.voted := none, node.election := .inProgress, node.round := round }
  send none (.vote round)
  note (.voteStarted round)

/-- Start an election unless the writer is known or one is in progress.

upstream: daemons/attrd/attrd_elections.c:attrd_start_election_if_needed @ Pacemaker-2.1.11 -/
def startElectionIfNeeded : M Unit := do
  let c ← get
  if c.node.writer.isNone && c.node.election != .inProgress then
    note .electionStarted
    electionVote

/-- Write an attribute to the CIB when this node is the writer (not modelled), or else make
sure that there will be a writer.

upstream: daemons/attrd/attrd_cib.c:attrd_write_or_elect_attribute @ Pacemaker-2.1.11 -/
def writeOrElectAttribute : M Unit := do
  unless ← electionWon do startElectionIfNeeded

/-- The client of `request` closes its connection: it is removed from the waitlist and from the
expected confirmations.

upstream: daemons/attrd/attrd_ipc.c:attrd_ipc_closed @ Pacemaker-2.1.11 -/
def closeClient (request : Nat) : M Unit :=
  modify fun c => { c with
    node.waitlist := c.node.waitlist.filter (·.request != request),
    node.expected := c.node.expected.filter (·.request != request) }

/-- A client gets its answer and closes its connection (in the model, at once).

upstream: daemons/attrd/attrd_ipc.c:attrd_ipc_closed @ Pacemaker-2.1.11 -/
def answerClient (request : Nat) (ok : Bool) : M Unit := do
  modify fun c => { c with out.acks := c.out.acks ++ [(request, ok)] }
  closeClient request

/-- Answer the client waiting for `syncPoint` under the key `callid`, if there is one. The
key is that of the node that sent the update, but it is looked up in this node's waitlist.

upstream: daemons/attrd/attrd_sync.c:attrd_ack_waitlist_clients @ Pacemaker-2.1.11 -/
def ackWaitlistClients (syncPoint : SyncPoint) (callid : Option Nat) : M Unit := do
  let some key := callid | return
  let some w := (← get).node.waitlist.find? (·.key = key) | return
  if w.syncPoint != syncPoint then return
  note (.alert w.request syncPoint)
  answerClient w.request true

/-- The next free key of the waitlist after `waitKey` (at most `fuel` tries; the waitlist
has fewer entries than that).

upstream: daemons/attrd/attrd_sync.c:next_key @ Pacemaker-2.1.11 -/
def nextKey (waitlist : List Waiting) : Nat → Nat → Nat
  | 0, k => k + 1
  | fuel + 1, k => if waitlist.any (·.key = k + 1) then nextKey waitlist fuel (k + 1) else k + 1

/-- Put the client of `request` on the waitlist for `syncPoint`; returns the key, which
becomes the request's call ID.

upstream: daemons/attrd/attrd_sync.c:attrd_add_client_to_waitlist @ Pacemaker-2.1.11 -/
def addClientToWaitlist (syncPoint : SyncPoint) (request : Nat) : M Nat := do
  let c ← get
  let key := nextKey c.node.waitlist (c.node.waitlist.length + 1) c.node.waitKey
  let w : Waiting := { key, syncPoint, request }
  set { c with node.waitKey := key, node.waitlist := c.node.waitlist ++ [w] }
  return key

/-- Wait for confirmations of the update with `callid` from every node in
`peer_protocol_vers` (all of them support confirmations in the model), unless they are
already awaited for that call ID.

upstream: daemons/attrd/attrd_sync.c:attrd_expect_confirmations @ Pacemaker-2.1.11 -/
def expectConfirmations (callid : Nat) (request : Nat) : M Unit :=
  modify fun c =>
    if c.node.expected.any (·.callid = callid) then c
    else
      let e : Expected := { callid, respondents := c.node.protocolPeers, request }
      { c with node.expected := c.node.expected ++ [e] }

/-- `host` confirmed the update with `callid`; when every respondent has, the client
waiting for the cluster sync point is answered (`attrd_cluster_sync_point_update`).

upstream: daemons/attrd/attrd_sync.c:attrd_handle_confirmation @ Pacemaker-2.1.11 -/
def handleConfirmation (callid : Nat) (host : NodeId) : M Unit := do
  let some a := (← get).node.expected.find? (·.callid = callid) | return
  unless a.respondents.contains host do return
  let rest := a.respondents.erase host
  if rest.isEmpty then
    ackWaitlistClients .cluster (some callid)
    modify fun c => { c with node.expected := c.node.expected.filter (·.callid != callid) }
  else
    modify fun c => { c with node.expected := c.node.expected.map fun e =>
      if e.callid = callid then { e with respondents := rest } else e }

/-- Stop waiting for confirmations from `host`, which left.

upstream: daemons/attrd/attrd_sync.c:attrd_do_not_expect_from_peer @ Pacemaker-2.1.11

Upstream reads each key of `expected_confirmations` as `*(int *) node->data`, but the keys
are integers stored as pointers (`GINT_TO_POINTER`): whenever the table is not empty, this
dereferences a call ID as an address, which is undefined behaviour (finding F-0002). The
model records that (`Out.ub`) and, for completeness of this function, goes on as the code
means to, with the call IDs themselves; but the cluster (`State.run`) discards what the node
did in that step, except for what it logged before, and its daemon fails instead
(`Status.failed`, to exit and start again later), as the crash this most likely is. -/
def doNotExpectFromPeer (host : NodeId) : M Unit := do
  let callids := (← get).node.expected.map (·.callid)
  unless callids.isEmpty do modify fun c => { c with out.ub := true }
  for callid in callids do handleConfirmation callid host

/-- The confirmation timer of the update with `callid` expired: answer its client with a
timeout and stop waiting. The client stays on the waitlist until it closes its connection, which
logs that it left (`gaveUp`); in the model, it does so in the same step.

upstream: daemons/attrd/attrd_sync.c:confirmation_timeout_cb @ Pacemaker-2.1.11 -/
def confirmationTimeout (callid : Nat) : M Unit := do
  let some a := (← get).node.expected.find? (·.callid = callid) | return
  modify fun c => { c with node.expected := c.node.expected.filter (·.callid != callid) }
  note (.timedOut a.request)
  answerClient a.request false
  note (.gaveUp (← get).node.waitlist.length)

/-- The client of `request`, which waits for a sync point, closes its connection without an
answer (`attrd_updater` gives up some 6 seconds after its request).

upstream: daemons/attrd/attrd_ipc.c:attrd_ipc_closed @ Pacemaker-2.1.11 -/
def clientGone (request : Nat) : M Unit := do
  closeClient request
  note (.gaveUp (← get).node.waitlist.length)

/-- The write delay of an attribute, in seconds (0 for none, or for an unknown attribute).

upstream: daemons/attrd/pacemaker-attrd.h:timeout_ms @ Pacemaker-2.1.11 -/
def Node.delayOf (n : Node) (attr : AttrId) : Nat := (n.delays.lookup attr).getD 0

/-- Set the write delay of an attribute, which stops its timer.

upstream: daemons/attrd/pacemaker-attrd.h:timeout_ms @ Pacemaker-2.1.11 -/
def Node.setDelay (n : Node) (attr : AttrId) (delay : Nat) : Node :=
  let before := n.delays.filter (·.1 < attr)
  let after := n.delays.filter (attr < ·.1)
  { n with delays := before ++ (if delay = 0 then [] else [(attr, delay)]) ++ after,
           timers := n.timers.erase attr }

/-- Broadcast this node's own value of an attribute, after a peer's sync response had
another one. The value goes into a child element named `attrd_add_value_xml` of an `op`
element, which `attrd_peer_update` on the peers does not apply (finding F-0003).

upstream: daemons/attrd/attrd_corosync.c:attrd_broadcast_value @ Pacemaker-2.1.11 -/
def broadcastValue (attr : AttrId) (host : NodeId) (current : Option Val) : M Unit := do
  let delay := (← get).node.delayOf attr
  send none (.update (.children [("attrd_add_value_xml", { attr, host, value := current, delay })])
    none none false (← electionWon))

/-- Apply a value for one attribute and node from `peer`. With `filter` (a sync response),
a different value for this node itself is not taken: the node broadcasts its own instead. A
change is written at once (`writeOrElectAttribute`), or, if the attribute has a write delay,
when its timer, which each change starts anew, expires (`dampenExpired`).

upstream: daemons/attrd/attrd_corosync.c:update_attr_on_host @ Pacemaker-2.1.11 -/
def updateAttrOnHost (peer : NodeId) (attr : AttrId) (value : Option Val) (host : NodeId)
    (filter : Bool) : M Unit := do
  let c ← get
  let v := (findEntry c.node.values attr host).getD { current := none, fromPeer := false }
  modifyValues (setEntry attr host v)
  let changed := v.current != value
  if changed && filter && host = c.self then
    note (.kept attr host v.current value peer)
    broadcastValue attr host v.current
  else if changed then
    note (.set attr host v.current value peer)
    modifyValues (setEntry attr host { v with current := value })
    if (← get).node.delayOf attr = 0 then writeOrElectAttribute
    else modify fun c => { c with node.timers := insertSorted attr c.node.timers }
  else note (.same attr host value peer)
  let v := (findEntry (← get).node.values attr host).getD v
  modifyValues (setEntry attr host { v with fromPeer := true })

/-- Change the write delay of an attribute to `delay`: if it is another, its timer stops,
and the attribute is written at once (or a writer is sought).

upstream: daemons/attrd/attrd_attributes.c:attrd_update_dampening @ Pacemaker-2.1.11 -/
def updateDampening (attr : AttrId) (delay : Nat) : M Unit := do
  if (← get).node.delayOf attr != delay then
    modify fun c => { c with node := c.node.setDelay attr delay }
    note (.delay attr delay)
    writeOrElectAttribute

/-- Make sure the node knows attribute `attr`, as a value from a peer creates it with the
write delay it comes with (`attrd_create_attribute`, which logs this at trace level only).
With `both` (a request of task `update-both`, or a value of a sync response, which has no
task), the attribute also takes the delay if the node knew it already.

upstream: daemons/attrd/attrd_attributes.c:attrd_populate_attribute @ Pacemaker-2.1.11 -/
def populateAttribute (attr : AttrId) (delay : Nat) (both : Bool) : M Unit := do
  unless (← get).node.attrs.contains attr do
    modify fun c => { c with
      node := { c.node.setDelay attr delay with attrs := insertSorted attr c.node.attrs } }
  if both then updateDampening attr delay

/-- Record the sending peer's protocol version when the value is one of `#attrd-protocol`
(`attrd_update_minimum_protocol_ver`, which ignores a missing value).

upstream: daemons/attrd/attrd_corosync.c:attrd_peer_update_one @ Pacemaker-2.1.11 -/
def recordProtocol (peer : NodeId) (attr : AttrId) (value : Option Val) : M Unit :=
  if attr = protocolAttr && value.isSome then
    modify fun c => { c with node.protocolPeers := insertSorted peer c.node.protocolPeers }
  else pure ()

/-- Apply one value from a peer, with its write delay (`both`: see `populateAttribute`); a
value of `#attrd-protocol` also records the sending peer's protocol version.

upstream: daemons/attrd/attrd_corosync.c:attrd_peer_update_one @ Pacemaker-2.1.11 -/
def peerUpdateOne (peer : NodeId) (v : ValueXml) (both filter : Bool) : M Unit := do
  populateAttribute v.attr v.delay both
  updateAttrOnHost peer v.attr v.value v.host filter
  recordProtocol peer v.attr v.value

/-- Apply a value without a node from a peer to every node the node holds a value of the
attribute for (in the order of the model's entries; upstream, of the hash table, which does
not matter: the nodes' values are independent).

upstream: daemons/attrd/attrd_corosync.c:attrd_peer_update_one @ Pacemaker-2.1.11 -/
def peerUpdateAll (peer : NodeId) (attr : AttrId) (value : Option Val) (filter : Bool) :
    M Unit := do
  populateAttribute attr 0 false
  let hosts := ((← get).node.values.filter (·.attr = attr)).map (·.host)
  for h in hosts do updateAttrOnHost peer attr value h filter
  recordProtocol peer attr value

/-- Apply an update from a peer: the request's own value, or the values of its children
named `op`; then, if it has a sync point, answer a local client waiting for the local sync
point under its call ID. (A value of a sync response is applied by `peerSyncResponse`.)

upstream: daemons/attrd/attrd_corosync.c:attrd_peer_update @ Pacemaker-2.1.11 -/
def peerUpdate (peer : NodeId) (body : Body) (callid : Option Nat) (sync : Option SyncPoint)
    (filter : Bool) : M Unit := do
  match body with
  | .single v => peerUpdateOne peer v false filter
  | .both v => peerUpdateOne peer v true filter
  | .children cs => for (name, v) in cs do if name = "op" then peerUpdateOne peer v false filter
  | .allHosts attr value => peerUpdateAll peer attr value filter
  | .delay attr _ delay =>
    -- attrd_populate_attribute: only the write delay changes, if the node knows the attribute
    if (← get).node.attrs.contains attr then updateDampening attr delay
  if sync.isSome then ackWaitlistClients .local callid

/-- An entry of this node as it is sent to peers, with its attribute's write delay.

upstream: daemons/attrd/attrd_attributes.c:attrd_add_value_xml @ Pacemaker-2.1.11 -/
def Node.valueXml (n : Node) (e : Entry) : ValueXml :=
  { attr := e.attr, host := e.host, value := e.value.current, delay := n.delayOf e.attr }

/-- Send every value this node holds to `peer`, or to every node.

upstream: daemons/attrd/attrd_corosync.c:attrd_peer_sync @ Pacemaker-2.1.11 -/
def peerSync (peer : Option NodeId) : M Unit := do
  let node := (← get).node
  let values := node.values.map node.valueXml
  note (.syncTo peer)
  send peer (.syncResponse values (← electionWon))

/-- Announce this node's protocol version, by an update of `#attrd-protocol` for itself.

upstream: daemons/attrd/attrd_messages.c:attrd_send_protocol @ Pacemaker-2.1.11 -/
def sendProtocol (peer : Option NodeId) : M Unit := do
  let self := (← get).self
  let v : ValueXml := { attr := protocolAttr, host := self, value := some protocolVersion }
  note (.protocolTo peer)
  send peer (.update (.single v) none none false (← electionWon))

/-- A message from `peer` says whether its sender is the writer: record it, or start an
election when both this node and the sender won one.

upstream: daemons/attrd/attrd_elections.c:attrd_check_for_new_writer @ Pacemaker-2.1.11 -/
def checkForNewWriter (peer : NodeId) (writer : Bool) : M Bool := do
  if writer then
    let c ← get
    if c.node.election = .won && peer != c.self then
      note (.otherWriter peer)
      electionVote
    else if c.node.writer != some peer then
      set { c with node.writer := some peer }
      note (.newWriter peer)
  return writer

/-- Broadcast the values for this node that the writer's sync response did not have.

upstream: daemons/attrd/attrd_corosync.c:broadcast_unseen_local_values @ Pacemaker-2.1.11 -/
def broadcastUnseenLocalValues : M Unit := do
  let c ← get
  let unseen := c.node.values.filter fun e => !e.value.fromPeer && e.host = c.self
  unless unseen.isEmpty do
    send none (.syncResponse (unseen.map c.node.valueXml) (← electionWon))

/-- Apply a sync response from `peer`; when it is the writer's, first forget which values
came from peers, and afterwards broadcast this node's values that it did not have.

upstream: daemons/attrd/attrd_corosync.c:attrd_peer_sync_response @ Pacemaker-2.1.11 -/
def peerSyncResponse (peer : NodeId) (peerWon : Bool) (values : List ValueXml) : M Unit := do
  if peerWon then
    modifyValues (·.map fun e => { e with value.fromPeer := false })
  for v in values do peerUpdateOne peer v true true
  if peerWon then broadcastUnseenLocalValues

/-- Remove every value for `host`.

upstream: daemons/attrd/attrd_corosync.c:attrd_peer_remove @ Pacemaker-2.1.11 -/
def peerRemove (host : NodeId) : M Unit :=
  modifyValues (·.filter (·.host != host))

/-- This node won the election: it is the writer, and it sends every value to every node
(writing them to the CIB is not modelled); then it forgets the votes.

upstream: daemons/attrd/attrd_elections.c:attrd_election_cb @ Pacemaker-2.1.11 (called by
`election_complete` of lib/cluster/election.c) -/
def electionCb : M Unit := do
  modify fun c => { c with node.election := .won }
  note .won
  modify fun c => { c with node.writer := some c.self }
  peerSync none
  modify fun c => { c with node.voted := none }

/-- Win the election if as many nodes voted for this node as are active.

upstream: lib/cluster/election.c:election_check @ Pacemaker-2.1.11 -/
def electionCheck : M Unit := do
  let c ← get
  let some voted := c.node.voted | return
  if voted.length ≥ c.node.peers.length then electionCb
  else note (.waiting (c.node.peers.length - voted.length) c.node.peers.length)

/-- The election's timer expired: the node declares itself the winner.

upstream: lib/cluster/election.c:election_timer_cb @ Pacemaker-2.1.11 -/
def electionTimeout : M Unit := do
  note .electionTimedOut
  electionCb

/-- Count a vote (or, with `noVote`, the answer to one of this node's votes) from `peer`,
for round `round` of the candidate (`peer`, or this node for a no-vote); returns the state of
the election, for which a node that beat the vote has `none` (`election_start`).

upstream: lib/cluster/election.c:election_count_vote @ Pacemaker-2.1.11 -/
def countVote (peer : NodeId) (round : Nat) (noVote : Bool) : M Election := do
  let c ← get
  let own := noVote || peer = c.self
  if own && round != c.node.round then return c.node.election -- superseded
  if !c.node.peers.contains peer then
    note (.counted peer round noVote .foreign)
    return c.node.election
  if own then
    if c.node.election != .inProgress then
      note (.counted peer round noVote .ignored)
      return c.node.election
    modify fun c => { c with node.voted := some (insertSorted peer (c.node.voted.getD [])) }
    note (.counted peer round noVote .recorded)
    return .inProgress
  if c.choice then
    note (.counted peer round noVote .lost)
    modify fun c => { c with node.voted := none, node.election := .lost }
    send (some peer) (.noVote round)
    return .lost
  note (.counted peer round noVote .pass)
  modify fun c => { c with node.election := .none }
  return .none

/-- Handle a vote or a no-vote: start a new round after beating a vote (or while the node
has never taken part in an election); presume that the peer it lost to is the writer; or
check whether it has won.

upstream: daemons/attrd/attrd_elections.c:attrd_handle_election_op @ Pacemaker-2.1.11 -/
def handleElectionOp (peer : NodeId) (round : Nat) (noVote : Bool) : M Unit := do
  let previous := (← get).node.election
  match ← countVote peer round noVote with
  | .none =>
    modify fun c => { c with node.writer := none }
    electionVote
  | .lost =>
    if (← get).node.writer.isNone || previous != .lost then
      modify fun c => { c with node.writer := some peer }
      note (.presumed peer)
  | .inProgress => electionCheck
  | .won => pure ()

/-- `peer` is no longer a voter: if it was the writer, forget it and start an election
unless one is in progress; else, in an election, check whether only its vote was missing.

upstream: daemons/attrd/attrd_elections.c:attrd_remove_voter @ Pacemaker-2.1.11 -/
def removeVoter (peer : NodeId) : M Unit := do
  modify fun c => { c with node.voted := c.node.voted.map (·.erase peer) }
  if (← get).node.writer = some peer then
    modify fun c => { c with node.writer := none }
    note (.lostWriter peer)
    startElectionIfNeeded
  else if (← get).node.election = .inProgress then
    note (.lostVoter peer)
    electionCheck

/-- What happens when a peer's attribute manager is gone: it is no longer a voter, its
protocol version is forgotten, and no confirmation is awaited from it.

upstream: daemons/attrd/attrd_corosync.c:attrd_peer_change_cb @ Pacemaker-2.1.11 (`gone`) -/
def peerGone (peer : NodeId) : M Unit := do
  removeVoter peer
  modify fun c => { c with node.protocolPeers := c.node.protocolPeers.erase peer }
  doNotExpectFromPeer peer

/-- A change of membership: a peer that becomes a member gets every value from the writer
or else this node's protocol version; a lost peer is gone as its process leaves, and, as it
is lost, its values are removed and it is gone once more. So a node whose election waited
only for the lost peer wins, and sends its values, before it removes the peer's. Changes
about the node itself are ignored, but for the one at the start, which `connect` stands for.

upstream: daemons/attrd/attrd_corosync.c:attrd_peer_change_cb @ Pacemaker-2.1.11 -/
def peerChange (d : Delivery) : M Unit := do
  let self := (← get).self
  match d with
  | .joined p => if p != self then
      modify fun c => { c with node.peers := insertSorted p c.node.peers }
      if ← electionWon then peerSync (some p) else sendProtocol (some p)
  | .lost p => if p != self then
      modify fun c => { c with node.peers := c.node.peers.erase p }
      peerGone p
      peerRemove p
      peerGone p
  | .msg .. => pure ()

/-- Handle a message from `peer` (`attrd_handle_request` with the handlers of updates, sync
responses and confirmations), then confirm it to the sender if it asked; or a message of the
election.

upstream: daemons/attrd/attrd_corosync.c:attrd_peer_message @ Pacemaker-2.1.11 -/
def peerMessage (peer : NodeId) (m : Msg) : M Unit := do
  match m with
  | .update body callid sync confirm _ =>
    peerUpdate peer body callid sync false
    if confirm then send (some peer) (.confirm (callid.getD 0) (← electionWon))
  | .syncResponse values writer =>
    let peerWon ← checkForNewWriter peer writer
    if peer != (← get).self then peerSyncResponse peer peerWon values
  | .confirm callid _ => handleConfirmation callid peer
  | .vote round => handleElectionOp peer round false
  | .noVote round => handleElectionOp peer round true

/-- Process the next delivery.

upstream: daemons/attrd/attrd_corosync.c:attrd_cpg_dispatch @ Pacemaker-2.1.11 (messages)
and `attrd_peer_change_cb` (membership) -/
def deliver (d : Delivery) : M Unit :=
  match d with
  | .msg src m _ => peerMessage src m
  | d => peerChange d

/-- Broadcast a client's update, asking for confirmations when it waits for the cluster.

upstream: daemons/attrd/attrd_ipc.c:send_update_msg_to_cluster @ Pacemaker-2.1.11 -/
def sendUpdate (request : Nat) (body : Body) (callid : Option Nat) (wait : Option SyncPoint) :
    M Unit := do
  if wait = some .cluster then
    expectConfirmations (callid.getD 0) request
    send none (.update body callid wait true (← electionWon))
  else
    send none (.update body callid wait false (← electionWon))

/-- A client's update of `attr` for `host` to `value` (`none` deletes), and of its write delay
to that of `both` if given (`attrd_updater -B`), waiting for `wait`: put it on the waitlist or
answer it at once, then broadcast it, asking for confirmations when it waits for the cluster.

upstream: daemons/attrd/attrd_messages.c:handle_update_request @ Pacemaker-2.1.11 (with
`attrd_client_update` and `send_update_msg_to_cluster` of attrd_ipc.c) -/
def clientUpdate (request : Nat) (attr : AttrId) (host : NodeId) (value : Option Val)
    (wait : Option SyncPoint) (both : Option Nat := none) : M Unit := do
  let callid ← match wait with
    | some sp => some <$> addClientToWaitlist sp request
    | none => do answerClient request true; pure none
  note (.broadcast (← electionWon))
  sendUpdate request (match both with
    | none => .single { attr, host, value }
    | some delay => .both { attr, host, value, delay }) callid wait

/-- A client's request to change the write delay of `attr` to `delay` (`attrd_updater -Y`), waiting
for `wait`: like an update, but when the node does not know the attribute, it broadcasts
nothing (and the client, already answered or put on the waitlist, gets no other answer).

upstream: daemons/attrd/attrd_messages.c:handle_update_request @ Pacemaker-2.1.11 (with
`handle_value_expansion` of attrd_ipc.c, which refuses a delay for an unknown attribute) -/
def clientUpdateDelay (request : Nat) (attr : AttrId) (host : NodeId) (delay : Nat)
    (wait : Option SyncPoint) : M Unit := do
  let callid ← match wait with
    | some sp => some <$> addClientToWaitlist sp request
    | none => do answerClient request true; pure none
  if (← get).node.attrs.contains attr then
    note (.broadcast (← electionWon))
    sendUpdate request (.delay attr host delay) callid wait

/-- The attributes whose timer, expiring now, would start an election: those whose write
delay is running, on a node that knows no writer and has no election in progress. (On any
other node the expiry only writes the attribute, if the node is the writer: nothing that the
model has. The timer then stays in `timers`, which starts no false election later: a node that
has known a writer, or taken part in an election, starts an election as soon as it loses the
writer, so it does not come into this situation again.)

upstream: daemons/attrd/attrd_cib.c:attribute_timer_cb @ Pacemaker-2.1.11 -/
def Node.electingTimers (n : Node) : List AttrId :=
  if n.writer.isNone && n.election != .inProgress && n.election != .won then n.timers else []

/-- The write delay of `attr` is over: write it, or make sure that there will be a writer.

upstream: daemons/attrd/attrd_cib.c:attribute_timer_cb @ Pacemaker-2.1.11 -/
def dampenExpired (attr : AttrId) : M Unit := do
  modify fun c => { c with node.timers := c.node.timers.erase attr }
  writeOrElectAttribute

/-- A starting attribute manager connects to the cluster: its own node becomes a member,
and it sends its protocol version to itself. It does not know its own name yet, so the
message has no node (`for node unknown`), and it will apply it to every node it then holds
a value of `#attrd-protocol` for.

upstream: lib/cluster/cpg.c:pcmk__cpg_connect @ Pacemaker-2.1.11 (with
`attrd_peer_change_cb` on its own node and `attrd_send_protocol`) -/
def connect : M Unit := do
  let self := (← get).self
  modify fun c => { c with node.peers := [self] }
  note (.protocolTo (some self))
  send (some self) (.update (.allHosts protocolAttr (some protocolVersion)) none none false
    (← electionWon))

/-- A starting attribute manager, connected, broadcasts its protocol version and starts its
main loop.

upstream: daemons/attrd/pacemaker-attrd.c:main @ Pacemaker-2.1.11 -/
def start : M Unit := sendProtocol none

/-- Run a handler on node `self`.

upstream: none (the model's way of threading state through the handlers) -/
def runOn (self : NodeId) (node : Node) (h : M Unit) (choice := false) : Node × Out :=
  let c := (h.run { self, node, choice }).2
  (c.node, c.out)

end PcmkVerif.Model.Attrd
