-- SPDX-License-Identifier: GPL-2.0-or-later
import PcmkVerif.Model.Cib.Node
import PcmkVerif.Model.Controld.Graph
import PcmkVerif.Model.Election

/-!
# The controller: data

The data of the model of one controller (`pacemaker-controld`) as it takes part in the election of
the DC and in the join: `PcmkVerif.Model.Controld.Node` says what it does.

**Shared with the design properties.** The states, the inputs, the actions, the phases of a join and
the table of the states are those of `PcmkVerif.Model.Controld.Design`. A test compares that table
with upstream's directly (`tests/scripts/test_design_controld.py`), so a second copy here would add
no evidence. What it costs: no theorem about the model can find an error of the table.

**Feature sets** are numbers: `3.19.6` is 3019006, so that their order is that of `compare_version`.
-/

namespace PcmkVerif.Model.Controld

open Design (State Input Action Phase Graph)
open Election (NodeId)

deriving instance Hashable for State
deriving instance Hashable for Input
deriving instance Hashable for Action
deriving instance Hashable for Phase
deriving instance Hashable for Graph

/-- The major version of a feature set.

upstream: daemons/controld/controld_utils.c:feature_set_compatible @ Pacemaker-2.1.11 -/
def featureMajor (v : Nat) : Nat := v / 1000000

/-- The minor version of a feature set.

upstream: daemons/controld/controld_utils.c:feature_set_compatible @ Pacemaker-2.1.11 -/
def featureMinor (v : Nat) : Nat := v / 1000 % 1000

/-- Whether a node with the feature set `join` may join a DC with `dc`.

upstream: daemons/controld/controld_utils.c:feature_set_compatible @ Pacemaker-2.1.11 -/
def featureCompatible (dc join : Nat) : Bool :=
  featureMajor dc == featureMajor join && featureMinor dc ≤ featureMinor join

/-- The feature set of Pacemaker 2.1.11, 3.19.6.

upstream: include/crm/crm.h:CRM_FEATURE_SET @ Pacemaker-2.1.11 -/
def featureSet : Nat := 3019006

/-- The first feature set, 3.17.0, whose controllers are sent a rejection.

upstream: daemons/controld/controld_join_dc.c:do_dc_join_filter_offer @ Pacemaker-2.1.11 -/
def featureNacked : Nat := 3017000

/-- A message between controllers.

* `election`: a vote or a no-vote;
* `announce`: a node asks for an offer (`join_announce`);
* `offer`, `ack`: a DC's offer, and its verdict on a request, with the number of the round
  (`join_offer`, `join_ack_nack`);
* `request`: a request to join, with the round of the offer, the version of the node's CIB, the
  feature set, and whether the DC knows the schema that the CIB names (`join_request`);
* `confirm`: a confirmation of a verdict, with its round, and what the node knows of the resource, if
  that is modelled (`join_confirm`);
* `noop`: what every controller sends after a change of the membership, `dc` when it is the DC;
* `order`: an operation that a DC orders; `result`: how one ended, where the node does not write that into
  the CIB, as when it refuses it (both `lrm_invoke`);
* `forget`: a client removes that node, and every controller is to forget it (`rm_node_cache`).

upstream: include/crm/crm.h:CRM_OP_JOIN_OFFER @ Pacemaker-2.1.11 (and the other `CRM_OP_*`) -/
inductive Msg where
  | election (m : Election.Msg)
  | announce
  | offer (round : Nat)
  | request (round : Nat) (version : Cib.Version) (feature : Nat) (schemaKnown : Bool)
  | ack (round : Nat) (accepts : Bool)
  | confirm (round : Nat) (held : Option Done)
  | noop (dc : Bool)
  | order (o : Order)
  | result (d : Done)
  | forget (p : NodeId)
  deriving BEq, Hashable, Repr, DecidableEq

/-- Whether the sender sends the message in the role of the DC (`PCMK__XA_CRM_SYS_FROM`).

upstream: daemons/controld/controld_callbacks.c:crmd_ha_msg_filter @ Pacemaker-2.1.11 -/
def Msg.fromDc : Msg → Bool
  | .offer .. | .ack .. => true
  | .noop dc => dc
  | _ => false

/-- Whether the message is for the DC only (`PCMK__XA_CRM_SYS_TO`; a result is for its transition engine).

upstream: daemons/controld/controld_callbacks.c:crmd_ha_msg_filter @ Pacemaker-2.1.11 -/
def Msg.toDc : Msg → Bool
  | .announce | .request .. | .confirm .. | .result _ => true
  | _ => false

/-- The orders that a message names.

upstream: none (the names of the model's states) -/
def Msg.orders : Msg → List Order
  | .confirm _ (some d) | .result d => [d.order]
  | .order o => [o]
  | _ => []

/-- The rounds of the join that a message names.

upstream: none (the names of the model's states) -/
def Msg.rounds : Msg → List Nat
  | .offer round | .request round .. | .ack round _ | .confirm round _ => [round]
  | _ => []

/-- The votes that a message of `src` names, by node.

upstream: none (the names of the model's states) -/
def Msg.votes (src : NodeId) : Msg → List (NodeId × Nat)
  | .election m => [m.about src]
  | _ => []

/-- Rename in a message of `src`.

upstream: none (the names of the model's states) -/
def Msg.rename (r : Renaming) (src : NodeId) : Msg → Msg
  | .election (.vote count version cpu) => .election (.vote (r.vote src count) version cpu)
  | .election (.noVote owner count) => .election (.noVote owner (r.vote owner count))
  | .offer round => .offer (r.round round)
  | .request round version feature known => .request (r.round round) version feature known
  | .ack round accepts => .ack (r.round round) accepts
  | .confirm round held => .confirm (r.round round) (held.map (·.rename r))
  | .order o => .order (o.rename r)
  | .result d => .result (d.rename r)
  | m => m

/-- An action of the state machine: one of those in the table of the design properties, which leaves
the others out; a timer of the join; the count of a vote and the check of the election after it; or
to have a transition stop, because of a join (`halt`) or at its end (`cancel`); or to start, for which
something is missing still (`start`) or not (`started`); or to connect to the executor anew (`reconnect`).

upstream: daemons/controld/controld_fsa.h:A_ELECTION_COUNT @ Pacemaker-2.1.11 (and the other
`A_*`) -/
inductive Act where
  | table (a : Action)
  | integrationStop | integrationStart | finalizationStop | finalizationStart
  | count | check
  | halt | cancel
  | start | started
  | reconnect
  deriving BEq, Hashable, Repr, DecidableEq

/-- The place of an action in the order in which the state machine does them.

upstream: daemons/controld/controld_fsa.c:s_crmd_fsa_actions @ Pacemaker-2.1.11 -/
def Act.priority : Act → Nat
  | .reconnect => 0
  | .table .dcTimerStop => 1
  | .integrationStop => 2
  | .integrationStart => 3
  | .finalizationStop => 4
  | .finalizationStart => 5
  | .table .recover => 6
  | .table .answerVerdict => 7
  | .table .answerOffer => 8
  | .table .vote => 9
  | .count => 10
  | .start | .started => 11
  | .table .query => 12
  | .table .dcTimerStart => 13
  | .table .takeOver => 14
  | .table .release => 15
  | .table .recordDc => 16
  | .check => 17
  | .table .voteLate => 18
  | .table .offerAll => 19
  | .table .offerOne => 20
  | .table .takeRequest => 21
  | .table .takeConfirmation => 22
  | .table .finalize => 23
  | .table .announce => 24
  | .halt => 25
  | .cancel => 26
  | .table .released => 27

/-- Add an action to a set of actions, kept as a list in the order in which they are done.

upstream: daemons/controld/controld_fsa.h:controld_set_fsa_action_flags @ Pacemaker-2.1.11 -/
def addAct (a : Act) : List Act → List Act
  | [] => [a]
  | b :: bs =>
    if a.priority < b.priority then a :: b :: bs
    else if a.priority = b.priority then b :: bs
    else b :: addAct a bs

/-- An input in the queue of the state machine: none (`I_NULL`, `I_WAIT_FOR_EVENT`: only its
actions), one of the table, that the scheduler is to run again (`I_PE_CALC`), or the end of a
controller that gives up (`I_TERMINATE`). The last two, that the scheduler answered (`I_PE_SUCCESS`)
and that the transition ended (`I_TE_SUCCESS`), are queued only where the state machine runs in a
step of its own (`Node.deferred`).

upstream: daemons/controld/controld_fsa.h:crmd_fsa_input @ Pacemaker-2.1.11 -/
inductive Queued where
  | none | input (i : Input) | calculate | terminate | scheduled | complete
  deriving BEq, Hashable, Repr, DecidableEq

/-- An entry of the queue: the input, the message with its sender, and actions that are to be done
with it.

upstream: daemons/controld/controld_fsa.h:fsa_data_s @ Pacemaker-2.1.11 -/
structure Entry where
  input : Queued
  data : Option (NodeId × Msg) := none
  acts : List Act := []
  deriving BEq, Hashable, Repr, DecidableEq

/-- What a line of the log tells: a number (a node by its index), a word, or a list of nodes.

upstream: none (the log messages as the model keeps them) -/
inductive Arg where
  | num (n : Nat) | word (w : String) | nodes (l : List NodeId)
  deriving BEq, Hashable, Repr, DecidableEq

/-- A line of the log that a step leaves: its kind, by the name that `testbed/logcat.py` has for it,
and what it tells. Only the validation of traces reads them. They are some of the lines that a
controller logs, not all: no input that the scheduler or a transition raises (`I_PE_CALC`,
`I_PE_SUCCESS`, `I_TE_SUCCESS`), for example, and not that the DC still waits for answers.

upstream: none (the log messages as the model keeps them) -/
structure Note where
  kind : String
  args : List Arg := []
  deriving BEq, Hashable, Repr, DecidableEq

/-- What a controller knows of a node: whether it has met it at all, so that it is in the cache,
whether corosync's membership has it (`state`), whether its controller is in the process group
(`processes`), and how far it is in the join. A node that was seen only in the process group
counts as met, though upstream its state in the membership is unknown until the membership has it.

upstream: include/crm/cluster.h:crm_node_t @ Pacemaker-2.1.11 -/
structure Peer where
  known : Bool := false
  member : Bool := false
  online : Bool := false
  join : Phase := .none
  deriving BEq, Hashable, Repr, DecidableEq

/-- Whether a node is an active member.

upstream: lib/cluster/membership.c:pcmk__cluster_is_node_active @ Pacemaker-2.1.11 -/
def Peer.active (p : Peer) : Bool := p.member && p.online

/-- A controller.

* `self`, `feature`: its node and its feature set;
* `state`, `queue`, `acts`: `fsa_state`, `fsa_message_queue` and `fsa_actions`, the actions left;
* `woken`: the trigger of the state machine is set; only within a step, unless `deferred`;
* `deferred`: the state machine runs in a step of its own (`resume`), not in the step that asks for
  it, so that several events may come before it runs, as upstream. The explorations leave that out;
  the validation of traces needs it;
* `table`: the order in which it goes through the nodes, which is that of a hash table upstream, as
  far as it is given: the nodes that are not in it come after, by index;
* `notes`: what it logged in this step, only within a step;
* `exited`: it gave up and is gone; `staysDown`: `R_STAYDOWN`, it is not started again;
* `starting`: `R_STARTING`; `dc`: `R_THE_DC`; `haveCib`: `R_HAVE_CIB`;
* `dcName`: the node that it takes for the DC;
* `election`: its election object;
* `dcTimer`, `integrationTimer`, `finalizationTimer`: whether the timers run;
* `primary`: whether it last told its CIB manager to be the primary;
* `quorum`: whether the part has quorum, as it last heard;
* `peers`: the nodes, by index;
* `joinId`: `current_join_id`; `membershipId`: the membership that the last offers rest on;
  `peerSeq`: the number of the present one; `highestSeq`: of the last that `check_join_state`
  reacted to;
* `best`: whose CIB is the best offer, and its version; `failedSyncs`: `failed_sync_nodes`;
* `graph`: `transition_graph`;
* `expectedDown`: the nodes that the DC's transition is having fenced, also if it is over, where fencing is
  modelled; in a trace, as that tells (a node that it shuts down counts here too, though upstream resets its phase
  at once: no trace has one so far);
* `query`: the round of the offer for which it waits for the version of its CIB;
* `syncs`: the synchronizations it asked for that have not ended, by the node asked;
* `records`: how many of its updates of the record of a node that joined have not ended;
* `te`: its transition and what it knows of the resource, if that is modelled (`Engine`);
* `writes`: the nodes that it wrote into the CIB in this step, if it did, only within a step.

upstream: daemons/controld/controld_globals.h:controld_globals_t @ Pacemaker-2.1.11 (and the static
variables of controld_join_dc.c, controld_join_client.c and controld_timers.c) -/
structure Node where
  self : NodeId
  feature : Nat := featureSet
  state : State := .starting
  queue : List Entry := []
  acts : List Act := []
  woken : Bool := false
  deferred : Bool := false
  table : List NodeId := []
  expectedDown : List NodeId := []
  notes : List Note := []
  exited : Bool := false
  staysDown : Bool := false
  starting : Bool := true
  dc : Bool := false
  haveCib : Bool := false
  dcName : Option NodeId := none
  election : Election.State := {}
  dcTimer : Bool := false
  integrationTimer : Bool := false
  finalizationTimer : Bool := false
  primary : Bool := false
  quorum : Bool := false
  peers : List Peer := []
  joinId : Nat := 0
  membershipId : Nat := 0
  peerSeq : Nat := 0
  highestSeq : Nat := 0
  best : Option (NodeId × Cib.Version) := none
  failedSyncs : List NodeId := []
  graph : Graph := .gone
  query : Option Nat := none
  syncs : List NodeId := []
  records : Nat := 0
  te : Option Engine := none
  writes : Option (List NodeId) := none
  deriving BEq, Hashable, Repr, DecidableEq

/-- What a controller does to others in a step.

* `send`: it sends a message to one node, or to all;
* `queryCib`: it asks its CIB manager for the version of its CIB;
* `syncFrom`: it asks for the CIB of that node to be copied to all;
* `record`: it replaces the record that the CIB has of the resources of that node;
* `writeDc`: it writes itself into the CIB as the DC;
* `ordered`: as the DC, it orders an operation; `begin`: it has its executor carry one out, and records
  that it began; `wrote`: it records that one ended;
* `counted`: as the DC, it takes a result for that of an operation that it ordered;
* `gaveUp`: as the DC, it records that the result of an operation did not come;
* `replaced`: as the DC, it replaces the record of a node that joined by what that knew;
* `registers`, `unregisters`: it has its executor register the resource, if it is not, or drop it;
* `notBegun`: it records that an operation began which the executor then refuses;
* `erased`: it deletes the record of its node in the CIB, and, if `told`, tells clients that it did, and marks
  that in the configuration;
* `direct`: as the message `result`, where the DC takes that before it sees the deletion that follows;
* `fences`: as the DC, it asks for the fencing of the node of that action;
* `fenced`: it deletes what the CIB has of the operations on that node, which was fenced;
* `undefined`: it reads the transition graph through a null pointer, and is taken to be gone then;
* `outOfFuel`: the model did not finish the step (`run`), which must not happen.

upstream: none (the effects of a step of the model) -/
inductive Effect where
  | send (to : Option NodeId) (m : Msg)
  | queryCib
  | syncFrom (node : NodeId)
  | record (node : NodeId)
  | writeDc
  | ordered (o : Order)
  | begin (o : Order)
  | wrote (d : Done)
  | counted (d : Done) (own : Order)
  | gaveUp (o : Order)
  | replaced (node : NodeId) (held : Option Done)
  | registers
  | unregisters
  | notBegun (o : Order)
  | erased (told : Bool)
  | direct (d : Done)
  | fences (o : Order)
  | fenced (p : NodeId)
  | undefined
  | outOfFuel
  deriving BEq, Hashable, Repr, DecidableEq

/-- A step under way: the controller, and what it did to others so far, in order, with how many
notes it had made before each (`marks`), so that the order of the two is known.

upstream: none (one step of one node) -/
structure Step where
  n : Node
  out : List Effect := []
  marks : List Nat := []
  deriving BEq, Repr, DecidableEq

/-- Whether the node `p` is an active member, as far as `n` knows.

upstream: lib/cluster/membership.c:pcmk__cluster_is_node_active @ Pacemaker-2.1.11 -/
def Node.active (n : Node) (p : NodeId) : Bool := (n.peers[p]?.map Peer.active).getD false

/-- How many nodes are active members.

upstream: lib/cluster/membership.c:pcmk__cluster_num_active_nodes @ Pacemaker-2.1.11 -/
def Node.activeCount (n : Node) : Nat := n.peers.countP Peer.active

/-- How far a node is in the join.

upstream: daemons/controld/controld_join_dc.c:crm_update_peer_join @ Pacemaker-2.1.11 (`join`) -/
def Node.phase (n : Node) (p : NodeId) : Phase := (n.peers[p]?.map Peer.join).getD .none

/-- How many nodes are in a phase of the join.

upstream: daemons/controld/controld_join_dc.c:crmd_join_phase_count @ Pacemaker-2.1.11 -/
def Node.phaseCount (n : Node) (ph : Phase) : Nat := n.peers.countP (·.join = ph)

end PcmkVerif.Model.Controld
