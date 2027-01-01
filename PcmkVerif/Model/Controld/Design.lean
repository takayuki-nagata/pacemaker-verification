-- SPDX-License-Identifier: GPL-2.0-or-later
/-!
# The controllers: design properties

Statements of what the C code of the controller (`pacemaker-controld`) and of the elections
(`lib/cluster/election.c`) does when the nodes elect the DC, when the DC takes nodes into the cluster, when
it has them carry out a transition, of what they do on the requests of clients, and of what they make of the
fencing of a node, read from the code and written without a procedure: each says what holds of one step, or
what a step can lead to. They are our reading of the implementation, **not** what Pacemaker should do, and a
disagreement with the documentation is no error here.

Those of the election and the join were written before a model of the controllers, as `AGENTS.md`
("Order of writing") asks. The model of one controller (`PcmkVerif.Model.Controld`) was compared with
them afterwards (`PcmkVerif.Proofs.Election` and `PcmkVerif.Proofs.ControldDesign`), the table of the
states with upstream's (`tests/scripts/test_design_controld.py`), and all but one of them with the logs
of runs of the test bed (`testbed/design_controld.py`). Those of the transitions were written before the
model of these too, and compared with both (`PcmkVerif.Proofs.ControldTransition`). Those of what clients
ask for are compared with the model (`PcmkVerif.Proofs.ControldClients`), and most of them with the logs.
Those of fencing (the last part) were written before the model had nodes fenced, and are compared with both
(`PcmkVerif.Proofs.ControldFencing`).
`coverage/design/controld.json` lists them all, and what is missing for each. The properties are the
definitions with the prefix `design`.

Two properties of the join are with those of the CIB and not repeated here: which offer is the best
(`PcmkVerif.Model.Cib.Design.designBestOffer`), and whose CIB the DC asks for
(`designFinalized` there).

Scope: cluster nodes on Corosync that run the same version of Pacemaker, but for the feature set in a vote
and in a request to join; messages that are well formed. Left out: how the controller starts, shuts down and
gives up, beyond the table; the exit for good of one that gets an offer from a DC with a feature set
incompatible with its own; that a takeover makes the CIB manager the primary and writes options into the
CIB; the order of the queue of inputs, into which some are put at the front; Pacemaker Remote nodes; the
state in the CIB of nodes that fail, until they are fenced; the scheduler's `I_ELECTION` when it is asked
without a synchronized CIB. Of the transitions: what the scheduler decides, and so which nodes are to be
fenced; how many actions the DC allows at once (`batch-limit`, the load of the nodes) and the time between
them; how repeated checks are cancelled and their later results taken; live migration. Of what clients ask
for: all but the erasure of the history of one resource on a cluster node that is up, and what the
controllers do as a node is removed. So the erasure of all that a node has (`crm_resource --refresh` for a
node and no resource), that for a node that is down (`shutdown-lock`), a failure that a client reports
(`crm_resource --fail`), and what the attribute manager, the fencer and `crm_node` itself do are left out.
Of fencing: the fencer, which is taken as one that tells of a success or a failure at any time, to each
controller at another, and how the controllers have it synchronize its history; that a node is let in again
by its device (unfencing); fencing by a watchdog; the delay by the priority of resources; that a DC without
a connection to the fencer waits for one before it asks, up to about a minute; and that a node may be had to
fence itself when no other has joined.
-/

namespace PcmkVerif.Model.Controld.Design

/-! ## The states -/

/-- The states of the controller.

upstream: daemons/controld/controld_fsa.h:crmd_fsa_state @ Pacemaker-2.1.11 (without `S_ILLEGAL`) -/
inductive State where
  | idle | election | integration | finalizeJoin | notDc | policyEngine | recovery | releaseDc
  | starting | pending | stopping | terminate | transitionEngine | halt
  deriving DecidableEq, Repr

/-- The inputs of the controller that the election and the join raise or react to, and the two for
errors. Left out are those of its start and its stop, of the transitions and of the executor, and
five that the table has for the states of the election or the join but that nothing raises:
`I_RESTART`, `I_RECOVERED`, `I_RELEASE_FAIL`, `I_CIB_UPDATE` and `I_HALT` (so `State.halt` is never
entered).

upstream: daemons/controld/controld_fsa.h:crmd_fsa_input @ Pacemaker-2.1.11 -/
inductive Input where
  | nodeJoin | joinOffer | joinRequest | joinResult | election | electionDc | dcTimeout | notDc
  | pending | releaseDc | releaseSuccess | integrated | finalized | error | fail
  deriving DecidableEq, Repr

/-- What the controller does for the election and the join on an input, in the order in which it
does them (by priority, whatever the order in the table):

* `dcTimerStop`, `dcTimerStart`: the timer of a node without a DC (`dc-deadtime`);
* `recover`: give up, which ends in the exit of the controller (see also `designEntered`);
* `answerVerdict`, `answerOffer`: as a member, answer the DC's verdict on the request (`Verdict`)
  and its offer (`OfferAnswered`);
* `vote`, `voteLate`: vote for itself, the same at two priorities (`A_ELECTION_VOTE`,
  `A_ELECTION_START`);
* `query`, `announce`: ask a DC for an offer;
* `takeOver`, `release`, `released`: become the DC, stop being it, and end that;
* `recordDc`: write into the CIB who the DC is;
* `offerAll`, `offerOne`, `takeRequest`, `finalize`, `takeConfirmation`: the DC's steps of a join.

upstream: daemons/controld/controld_fsa.c:s_crmd_fsa_actions @ Pacemaker-2.1.11 (and
daemons/controld/controld_fsa.h, the actions) -/
inductive Action where
  | dcTimerStop | recover | answerVerdict | answerOffer | vote | query | dcTimerStart | takeOver
  | release | recordDc | voteLate | offerAll | offerOne | takeRequest | takeConfirmation | finalize
  | announce | released
  deriving DecidableEq, Repr

/-- **The table of the states**: the state that an input leads to, and what the controller does
then. The actions of `designEntered` come on top when the state changes.

A won election makes a node the DC only in `election`. A DC that calls for an election goes there
without giving up its role: it does that when it loses.

upstream: daemons/controld/controld_matrix.c:fsa_next_states @ Pacemaker-2.1.11 (and `fsa_actions`;
tests/scripts/test_design_controld.py compares every entry) -/
def designTable (s : State) (i : Input) : State × List Action :=
  match i with
  | .nodeJoin => match s with
    | .idle | .integration | .finalizeJoin | .policyEngine | .transitionEngine =>
      (.integration, [.offerOne])
    | .recovery | .starting => (.recovery, [])
    | _ => (s, [])
  | .joinOffer => match s with
    | .starting | .stopping | .terminate | .halt => (s, [])
    | .notDc | .pending => (.pending, [.dcTimerStop, .answerOffer])
    | .recovery | .releaseDc => (s, [.dcTimerStop, .answerOffer])
    | .election => (.election, [.vote])
    | _ => (s, [.answerOffer])
  | .joinRequest => match s with
    | .idle | .finalizeJoin | .policyEngine | .transitionEngine => (.integration, [.offerOne])
    | .integration => (.integration, [.takeRequest])
    | _ => (s, [])
  | .joinResult => match s with
    | .idle | .policyEngine | .transitionEngine => (.integration, [.offerAll])
    | .recovery | .starting => (.recovery, [])
    | .integration | .finalizeJoin => (s, [.answerVerdict, .takeConfirmation])
    | .notDc => (.pending, [.announce])
    | .pending => (.pending, [.answerVerdict])
    | _ => (s, [])
  | .election => match s with
    | .idle | .election | .integration | .finalizeJoin | .notDc | .policyEngine | .pending
      | .transitionEngine =>
      (.election, [.vote])
    | .halt => (.halt, [.vote])
    | _ => (s, [])
  | .electionDc => match s with
    | .idle | .notDc | .policyEngine | .transitionEngine => (.integration, [.vote])
    | .integration | .finalizeJoin => (.integration, [.vote, .offerAll])
    | .recovery | .starting => (.recovery, [])
    | .election => (.integration, [.dcTimerStop, .takeOver, .offerAll])
    | .releaseDc => (.releaseDc, [.vote])
    | _ => (s, [])
  | .dcTimeout => match s with
    | .idle | .integration | .finalizeJoin | .policyEngine | .recovery | .releaseDc
      | .transitionEngine =>
      (.recovery, [])
    | .election | .notDc | .pending => (.election, [.vote])
    | .halt => (.election, [])
    | _ => (s, [])
  | .notDc => match s with
    | .idle | .integration | .finalizeJoin | .policyEngine | .recovery | .transitionEngine =>
      (.recovery, [.dcTimerStop, .release, .released])
    | .starting => (.recovery, [])
    | .pending => (.notDc, [.dcTimerStop])
    | .election => (.election, [.dcTimerStop, .voteLate])
    | .releaseDc => (.releaseDc, [.dcTimerStop, .release, .released])
    | _ => (s, [])
  | .pending => match s with
    | .idle | .election | .integration | .finalizeJoin | .policyEngine | .transitionEngine =>
      (.pending, [.dcTimerStop, .dcTimerStart, .release, .released])
    | .notDc | .pending => (.pending, [.dcTimerStop, .dcTimerStart])
    | .starting => (.pending, [.query, .dcTimerStart])
    | .releaseDc => (.releaseDc, [.dcTimerStop, .dcTimerStart])
    | _ => (s, [])
  | .releaseDc => match s with
    | .idle | .election | .integration | .finalizeJoin | .policyEngine | .releaseDc
      | .transitionEngine =>
      (.releaseDc, [.dcTimerStop, .release, .released])
    | .starting => (.recovery, [])
    | .recovery => (.recovery, [.dcTimerStop, .release, .released])
    | _ => (s, [])
  | .releaseSuccess => match s with
    | .idle | .integration | .finalizeJoin | .policyEngine | .recovery | .starting
      | .transitionEngine =>
      (.recovery, [])
    | .releaseDc | .pending => (.pending, [])
    | _ => (s, [])
  | .integrated => match s with
    | .recovery | .starting | .pending => (.recovery, [])
    | .integration => (.finalizeJoin, [.finalize])
    | _ => (s, [])
  | .finalized => match s with
    | .recovery | .starting | .pending => (.recovery, [])
    | .finalizeJoin => (.policyEngine, [.recordDc])
    | _ => (s, [])
  | .error => match s with
    | .idle | .integration | .finalizeJoin | .policyEngine | .transitionEngine | .halt =>
      (.recovery, [.dcTimerStop, .recover, .release, .voteLate, .released])
    | .notDc | .releaseDc | .starting | .pending => (.recovery, [.recover])
    | .stopping | .terminate => (.terminate, [])
    | .election => (.recovery, [.dcTimerStop, .recover, .release, .released])
    | _ => (s, [.dcTimerStop, .release, .released])
  | .fail => match s with
    | .election | .releaseDc | .halt => (.releaseDc, [])
    | .integration | .finalizeJoin | .policyEngine => (.integration, [.offerAll])
    | .starting | .pending | .stopping => (.stopping, [])
    | .idle | .notDc => (.recovery, [])
    | .transitionEngine => (.policyEngine, [])
    | .terminate => (.terminate, [])
    | _ => (s, [.dcTimerStop, .release, .released])

/-- A controller around one change of its state.

* `namesDc`: whether it takes some node for the DC afterwards;
* `cibSecondary`: whether it tells its CIB manager to be a secondary;
* `integrationTimer`, `finalizationTimer`: whether these timers (`join-integration-timeout`,
  `join-finalization-timeout`) run afterwards;
* `givesUp`: whether it does `Action.recover`, also where the table does not have it;
* `electionTimerBefore`, `electionTimer`: whether that of its own election ran before, and
  afterwards;
* `dcTimer`: whether that of a node without a DC (`dc-deadtime`) runs afterwards.

Afterwards is before the election and the join do anything else in the new state.

upstream: daemons/controld/controld_fsa.c:do_state_transition @ Pacemaker-2.1.11 -/
structure Entered where
  before : State
  after : State
  namesDc : Bool
  cibSecondary : Bool
  integrationTimer : Bool
  finalizationTimer : Bool
  givesUp : Bool
  electionTimerBefore : Bool
  electionTimer : Bool
  dcTimer : Bool

/-- **What a change of the state does besides the table**: a node that enters `election` or
`pending` forgets who the DC is, and in `pending` its CIB manager becomes a secondary; one that
enters `recovery` gives up, whatever input led there; the timers of the two phases of the join run
exactly in their states, from when these are entered (an input that leaves the state as it is does
not start them again, and one that is set to 0 never runs); the timer of an election stops, unless
the node enters `election` or leaves `releaseDc`; and that of a node without a DC stops in any state
but `pending`, so it does not run during an election.

upstream: daemons/controld/controld_fsa.c:do_state_transition @ Pacemaker-2.1.11
(with daemons/controld/controld_timers.c:do_timer_control) -/
def designEntered (e : Entered) : Prop :=
  e.before ≠ e.after →
    (e.after = .election ∨ e.after = .pending → e.namesDc = false) ∧
    (e.after = .pending → e.cibSecondary = true) ∧
    (e.givesUp = true ↔ e.after = .recovery) ∧
    (e.integrationTimer = true ↔ e.after = .integration) ∧
    (e.finalizationTimer = true ↔ e.after = .finalizeJoin) ∧
    (e.after ≠ .pending → e.dcTimer = false) ∧
    (e.electionTimer = true ↔
      e.electionTimerBefore = true ∧ (e.after = .election ∨ e.before = .releaseDc))

/-- **Who acts as the DC**: a node does from `takeOver` to `release`, whatever its state, and
nothing else changes it: not a lost election by itself, and not a partition. (`takeOver` and
`release` never come together in the table.)

upstream: daemons/controld/controld_election.c:do_dc_takeover @ Pacemaker-2.1.11 (and
`do_dc_release`, the only places that set and clear `R_THE_DC`) -/
def designRole (done : List Action) (before after : Bool) : Prop :=
  (.takeOver ∈ done → after = true) ∧ (.release ∈ done → after = false) ∧
    (.takeOver ∉ done → .release ∉ done → after = before)

/-! ## What raises the inputs -/

/-- Something that happens to a controller.

* `dcLeft`: the node that it takes for the DC left the membership or the controllers' process group;
* `peerAppeared`: another node is now in both;
* `selfLeft`: it is itself no longer in one of them;
* `otherDc electing`: a message came that another node sent in the role of the DC (an offer, a
  verdict, or what it announces after a change of the membership, but not its votes), while this
  node is in the state `election` or not. A DC looks at nothing else of that message;
* `dcTimer`: the timer of a node without a DC ran out;
* `integrationTimer waiting`: that of the first phase of the join ran out, while a node had still
  not answered the offer (`waiting`) or none was left;
* `finalizationTimer finalizing`: that of the second phase ran out, while the DC was in that phase
  or not;
* `cibEdited`: a client that is not trusted to keep the join intact changed the nodes or the status
  section of the CIB;
* `won`: it won an election; `syncFailed`: the synchronization of the CIBs for the join failed;
* `asked`, `requested`, `confirmed`: a node asked for an offer, requested to join, confirmed;
* `offered`, `judged`: a DC sent it an offer, or its verdict on the request;
* `dcTimerStarted`: it started the timer of a node without a DC (`Action.dcTimerStart`, or after a
  message that it dropped, `designFromDc`).

upstream: none (the events; each has its place in `designRaised`) -/
inductive Event where
  | dcLeft | peerAppeared | selfLeft | otherDc (electing : Bool) | dcTimer
  | integrationTimer (waiting : Bool) | finalizationTimer (finalizing : Bool) | cibEdited | won
  | syncFailed | asked | requested | confirmed | offered | judged | dcTimerStarted
  deriving DecidableEq, Repr

/-- **Which input an event raises**, in a controller that acts as the DC (`dc`) or not; `none` where
it raises none. So these start elections: the loss of the DC, a second DC, a node without a DC whose
timer runs out, a join that does not get on, and an edited CIB. The loss of a node that is not the
DC starts none, and the DC answers a node that appears with a join, not with an election. (A
controller that is stopping, or has no connection to the CIB manager, raises nothing as a
controller, itself included, joins or leaves the process group.)

A DC that starts the timer of a node without a DC, as when it drops a message of another DC, calls
for an election too.

The votes are in `designReaction`, the checks of the join in `designJoinCheck` and
`designJoinCount`.

upstream: daemons/controld/controld_callbacks.c:peer_update_callback @ Pacemaker-2.1.11 (and
`crmd_ha_msg_filter` there; controld_membership.c:reap_dead_nodes;
controld_timers.c:crm_timer_popped; controld_cib.c:do_cib_updated;
controld_election.c:election_win_cb; controld_join_dc.c:finalize_sync_callback;
controld_messages.c:handle_request; controld_timers.c:do_timer_control) -/
def designRaised (dc : Bool) : Event → Option Input
  | .dcLeft => if dc then none else some .election
  | .peerAppeared => if dc then some .nodeJoin else none
  | .selfLeft => some .error
  | .otherDc electing => if dc && !electing then some .election else none
  | .dcTimer => some .dcTimeout
  | .integrationTimer waiting => some (if waiting then .integrated else .election)
  | .finalizationTimer finalizing => if finalizing then some .election else none
  | .cibEdited => if dc then some .election else none
  | .won | .syncFailed => some .electionDc
  | .asked => if dc then some .nodeJoin else none
  | .requested => if dc then some .joinRequest else none
  | .confirmed => if dc then some .joinResult else none
  | .offered => some .joinOffer
  | .judged => some .joinResult
  | .dcTimerStarted => if dc then some .election else none

/-! ## The election -/

/-- What a node puts in its vote: the version of its feature set, the processor time that its
controller used (outside the kernel), and its name. Numbers stand for versions and names, in the
order of `compare_version` and `strcasecmp`.

upstream: lib/cluster/election.c:election_vote @ Pacemaker-2.1.11 (and `parse_election_message`) -/
structure Candidate where
  version : Nat
  cpu : Nat
  name : Nat

/-- **Which of two nodes is preferred as the DC**: the one with the lower feature set; if that is
equal, the one whose controller used more processor time; if that is equal too, the one whose name
comes first. It is not when a node was started that counts.

upstream: lib/cluster/election.c:election_count_vote @ Pacemaker-2.1.11 (and `compare_age`) -/
def designPreferred (a b : Candidate) (aPreferred : Prop) : Prop :=
  aPreferred ↔ a.version < b.version ∨ (a.version = b.version ∧ (b.cpu < a.cpu ∨
    (b.cpu = a.cpu ∧ a.name ≤ b.name)))

/-- One use of a controller's own processor time in an election, in its vote or to compare it with
that of a vote: when it was used last (`lastUse`, `now` in whole seconds) and with which value, and
the time it really used by now.

upstream: lib/cluster/election.c:get_uptime @ Pacemaker-2.1.11 -/
structure CpuUse where
  lastUse : Nat
  lastValue : Nat
  now : Nat
  actual : Nat
  value : Nat

/-- **The processor time may be an old one**: a value is kept while it is used at least every two
seconds, however long that goes on, and is read again after a longer pause. So during a long
series of votes nodes compare values that no longer hold, but do not change their order.

upstream: lib/cluster/election.c:get_uptime @ Pacemaker-2.1.11 (`STORM_INTERVAL`) -/
def designCpuKept (u : CpuUse) : Prop :=
  u.value = if u.now ≤ u.lastUse + 2 then u.lastValue else u.actual

/-- Where a node's own part in the last election stands: it is to vote (at first, or as it was
preferred to a node that voted), waits for the answers to its vote, lost, or won.

upstream: lib/cluster/election.c:election_s @ Pacemaker-2.1.11 (`state`, an `election_result`) -/
inductive Standing where
  | toVote | waiting | lost | won
  deriving DecidableEq, Repr

/-- A vote or the answer to one, a no-vote, that a controller processes.

* `canWin`: it is not in the state `starting`; `active`: it is itself an active member;
* `noVote`: the message is a no-vote; `fromSelf`: it is its own vote, which it gets as all do;
* `own`: the vote, or the one that the no-vote answers, is its own; `current`: and its last one;
* `senderActive`: the sender is an active member when the message is processed;
* `preferred`: it is preferred to the sender (`designPreferred`), by its processor time then;
* `lostLately`: it lost at most two seconds ago, and the DC it knew has not left since;
* `before`, `after`: where it stands;
* `recorded`: the message counts as a voice for it; `answered`: it sends the sender a no-vote;
* `keepsCount`: it keeps the answers that it has, and its timer goes on, if it waited for some;
* `lossNow`: the two seconds of `lostLately` start now;
* `result`: what the controller is told, `none` for an error.

upstream: lib/cluster/election.c:election_count_vote @ Pacemaker-2.1.11 -/
structure Counted where
  canWin : Bool
  active : Bool
  noVote : Bool
  fromSelf : Bool
  own : Bool
  current : Bool
  senderActive : Bool
  preferred : Bool
  lostLately : Bool
  before : Standing
  after : Standing
  recorded : Bool
  answered : Bool
  keepsCount : Bool
  lossNow : Bool
  result : Option Standing

/-- The node loses by this message: it cannot take part, or it is the vote of another active node
and that one is preferred, or the node lost lately.

upstream: lib/cluster/election.c:election_count_vote @ Pacemaker-2.1.11 (`we_lose`, `LOSS_DAMPEN`)
-/
def Counted.Loses (c : Counted) : Prop :=
  c.canWin = false ∨ c.active = false ∨
    (c.noVote = false ∧ c.fromSelf = false ∧ c.senderActive = true ∧
      (c.preferred = false ∨ c.lostLately = true))

/-- The node takes up this message: the vote of another active node, to which it is preferred, and
it did not lose lately.

upstream: lib/cluster/election.c:election_count_vote @ Pacemaker-2.1.11 (`election_start`) -/
def Counted.TakesUp (c : Counted) : Prop :=
  c.canWin = true ∧ c.active = true ∧ c.noVote = false ∧ c.fromSelf = false ∧
    c.senderActive = true ∧ c.preferred = true ∧ c.lostLately = false

/-- **What a vote or a no-vote does.** A node answers the vote of a node that is preferred with a
no-vote, and otherwise is to vote itself, without an answer. Either ends its own election: its timer
stops, and it forgets the answers.

What can happen:

* a node loses to one to which it is preferred, when it lost within the last two seconds, and that
  loss starts these anew. So all nodes can lose at the same time;
* a message that does not count, as it comes from a node that left or is not in the membership yet,
  or answers a vote that is not the last or that already lost, still tells the controller where the
  node stood before: `designReaction` says what it does then.

Many votes taken up in a short time (an "election storm") are only logged.

upstream: lib/cluster/election.c:election_count_vote @ Pacemaker-2.1.11 (and `record_vote`,
`send_no_vote`; daemons/controld/controld_election.c:do_election_count_vote, which forgets the
answers when the node is to vote) -/
def designCounted (c : Counted) : Prop :=
  (c.Loses → c.after = .lost ∧ c.result = some .lost) ∧
  (c.TakesUp → c.after = .toVote ∧ c.result = some .toVote) ∧
  (¬ c.Loses → ¬ c.TakesUp → c.after = c.before ∧
    ((c.result = none ∧ c.own = false ∧ c.noVote = true ∧ c.senderActive = true) ∨
      (c.result = some c.before ∧
        (c.own = true ∨ c.senderActive = false)))) ∧
  (c.answered = true ↔ c.Loses) ∧ (c.lossNow = true ↔ c.Loses) ∧
  (c.before = .waiting → (c.keepsCount = true ↔ ¬ c.Loses ∧ ¬ c.TakesUp)) ∧
  (c.recorded = true ↔ ¬ c.Loses ∧ c.own = true ∧ c.current = true ∧ c.senderActive = true ∧
    c.before = .waiting)

/-- What a controller does after a vote or a no-vote.

* `result`: what it was told (`Counted.result`);
* `dc`: it acts as the DC; `starting`: it is in the state `starting`;
* `raised`: the input that this raises;
* `forgetsDc`: it no longer takes any node for the DC;
* `cibSecondary`: it tells its CIB manager to be a secondary.

upstream: daemons/controld/controld_election.c:do_election_count_vote @ Pacemaker-2.1.11 -/
structure Reaction where
  result : Option Standing
  dc : Bool
  starting : Bool
  raised : Option Input
  forgetsDc : Bool
  cibSecondary : Bool

/-- **What a controller does with the result**: one that is to vote raises an election; one that
lost forgets the DC, and gives up its role if it is the DC, or else waits for a new one.

The controller does not know whether the result is new, so a message that did not count
(`designCounted`), such as the late vote of a node that has left, can have an effect all the same: a
member that lost the last election forgets the DC and goes back to `pending`, and one that has taken
part in none since its controller started, so that it is still to vote, calls for one.

upstream: daemons/controld/controld_election.c:do_election_count_vote @ Pacemaker-2.1.11 -/
def designReaction (r : Reaction) : Prop :=
  (r.result = some .toVote → r.raised = some .election) ∧
  (r.result = some .lost → r.raised =
    if r.dc then some .releaseDc else if r.starting then none else some .pending) ∧
  (r.result = some .waiting ∨ r.result = some .won ∨ r.result = none → r.raised = none) ∧
  (r.forgetsDc = true ↔ r.result = some .lost) ∧
  (r.cibSecondary = true ↔ r.result = some .lost ∧ r.dc = true)

/-- A controller that is asked to vote for itself (`Action.vote`, `Action.voteLate`), in the state
it is in after the change of the state.

* `started`: its start is complete; `active`: it is an active member;
* `votes`: it sends a vote to all, and waits for the answers;
* `raised`: the input raised instead.

upstream: daemons/controld/controld_election.c:do_election_vote @ Pacemaker-2.1.11 -/
structure Voting where
  state : State
  started : Bool
  dc : Bool
  active : Bool
  votes : Bool
  raised : Option Input

/-- **Which controllers vote**: active ones that have started and neither give up nor stop. Those
that have not or do give up the role of the DC, or wait for one. One that is no active member does
neither. A new vote forgets the answers to the one before.

upstream: daemons/controld/controld_election.c:do_election_vote @ Pacemaker-2.1.11 (and
lib/cluster/election.c:election_vote) -/
def designVoting (v : Voting) : Prop :=
  let barred := v.started = false ∨ v.state = .starting ∨ v.state = .recovery ∨
    v.state = .stopping ∨ v.state = .terminate
  (v.votes = true ↔ ¬ barred ∧ v.active = true) ∧
  (barred → v.raised = some (if v.dc then .releaseDc else .pending)) ∧
  (¬ barred → v.raised = none)

/-- A node that waits for the answers to its vote, at one of the moments when it can win.

* `timeout`: `election-timeout` ran out since its last vote, or else something had it count the
  answers: a vote or a no-vote, or a change of the membership;
* `electing`: it is in the state `election`;
* `answers`: from how many nodes it has a no-vote or its own vote, without those that left since;
* `active`: how many nodes are active members now, itself included.

upstream: lib/cluster/election.c:election_check @ Pacemaker-2.1.11 (and `election_timer_cb`) -/
structure Count where
  timeout : Bool
  electing : Bool
  answers : Nat
  active : Nat
  wins : Bool

/-- **When a node wins**: when as many nodes answered as are active, or, whatever the answers, when
the time runs out. It is the numbers that are compared, not which nodes they are. So a node that
never answers delays an election and does not stop it, and nodes that cannot hear each other's votes
can all win. (`active` is taken to be one at least: with none, not even itself, a node that had
answers and lost them all as their senders left would win.)

upstream: lib/cluster/election.c:election_check @ Pacemaker-2.1.11 (and `election_timer_cb`;
daemons/controld/controld_election.c:do_election_check) -/
def designWon (c : Count) : Prop :=
  c.wins = true ↔ c.timeout = true ∨ (c.electing = true ∧ 0 < c.answers ∧ c.active ≤ c.answers)

/-! ## The join, on the DC -/

/-- How far the DC has got with a node.

upstream: include/crm/cluster.h:crm_join_phase @ Pacemaker-2.1.11 -/
inductive Phase where
  | nackQuiet | nack | none | welcomed | integrated | finalized | confirmed
  deriving DecidableEq, Repr

/-- What changes the phase of a node: a new round of the join, an offer to it, a request that the DC
accepts or rejects (`sent`: a rejection that the node is to be told), the DC's verdict sent to it,
its confirmation (`sameRound`: of the round that the DC is in), and its leaving. A node that leaves
only the process group of the controllers while the DC is having it fenced is `leave` only later,
when it leaves the membership or the fencing is done; one that asks for an offer and is no active
member is `leave` too.

upstream: daemons/controld/controld_join_dc.c:crm_update_peer_join @ Pacemaker-2.1.11 (its
callers) -/
inductive PhaseCause where
  | round | offer | accept | reject (sent : Bool) | verdict | confirm (sameRound : Bool) | leave
  deriving DecidableEq, Repr

/-- **How the phase of a node goes on**: forward one at a time only, by an offer, an accepted
request, a verdict and a confirmation, in this order. A message that comes at another time leaves
it. A new offer starts over from any phase, and a confirmation of an earlier round is a rejection.

upstream: daemons/controld/controld_join_dc.c:crm_update_peer_join @ Pacemaker-2.1.11 (and
`start_join_round`, `join_make_offer`, `do_dc_join_filter_offer`, `finalize_join_for`,
`do_dc_join_ack`; controld_callbacks.c:peer_update_callback) -/
def designPhase (cause : PhaseCause) (before after : Phase) : Prop :=
  match cause with
  | .round | .leave => after = .none
  | .offer => after = .welcomed
  | .accept => after = if before = .welcomed then .integrated else before
  | .reject sent => after = if sent then .nack else .nackQuiet
  | .verdict => after = if before = .integrated then .finalized else before
  | .confirm sameRound =>
    after = if before = .finalized then (if sameRound then .confirmed else .nack) else before

/-- Why the DC makes offers: a new round for all (`offerAll`), a node that asked for one, or a node
that appeared, which the DC does not say which (both `offerOne`).

upstream: daemons/controld/controld_join_dc.c:do_dc_join_offer_one @ Pacemaker-2.1.11 (and
`do_dc_join_offer_all`) -/
inductive Offering where
  | all | asked | appeared
  deriving DecidableEq, Repr

/-- One node when the DC makes offers: whether it is an active member whose name the DC knows
(`reachable`), whether it is the one that asked or the DC itself, its phase, and whether it gets an
offer; and the number of the round before and after.

upstream: daemons/controld/controld_join_dc.c:join_make_offer @ Pacemaker-2.1.11 -/
structure OfferMade where
  why : Offering
  reachable : Bool
  asker : Bool
  dc : Bool
  phase : Phase
  offered : Bool
  roundBefore : Nat
  roundAfter : Nat

/-- **Who gets an offer**: in a new round all active nodes, the DC too; when a node asked, that node
and the DC; when a node appeared, those that have none yet or were rejected. Only a new round has a
new number: later offers of the same round have its number, and requests that answer earlier ones
still count.

upstream: daemons/controld/controld_join_dc.c:join_make_offer @ Pacemaker-2.1.11 (and
`do_dc_join_offer_all`, `do_dc_join_offer_one`) -/
def designOffered (o : OfferMade) : Prop :=
  (o.offered = true ↔ o.reachable = true ∧ match o.why with
    | .all => True
    | .asked => o.asker = true ∨ o.dc = true
    | .appeared => o.phase = .none ∨ o.phase = .nack ∨ o.phase = .nackQuiet) ∧
  o.roundAfter = if o.why = .all then o.roundBefore + 1 else o.roundBefore

/-- What the DC does with a request to join.

upstream: daemons/controld/controld_join_dc.c:do_dc_join_filter_offer @ Pacemaker-2.1.11 -/
inductive Judgement where
  | ignored | accepted | rejected
  deriving DecidableEq, Repr

/-- A request to join that the DC processes in the state `integration`.

* `sameRound`: it is of the round that the DC is in;
* `syncFailed`: the DC could not get the CIB of that node since the node appeared last;
* `active`: the node is an active member;
* `compatible`: its feature set has the major version of the DC's and no lower minor version;
* `best`: its CIB becomes the best offer (`PcmkVerif.Model.Cib.Design.designBestOffer`);
* `schemaKnown`: the DC knows the schema that its CIB names.

upstream: daemons/controld/controld_join_dc.c:do_dc_join_filter_offer @ Pacemaker-2.1.11 (with
daemons/controld/controld_utils.c:feature_set_compatible) -/
structure Request where
  sameRound : Bool
  syncFailed : Bool
  active : Bool
  compatible : Bool
  best : Bool
  schemaKnown : Bool
  judgement : Judgement

/-- **Which requests are accepted.** One of another round is ignored, without an answer. The schema
only matters for the best offer: a node whose CIB names an unknown schema is accepted when another
CIB will replace it. (A node with an incompatible feature set mostly makes no request, as it gave up
on the offer.)

upstream: daemons/controld/controld_join_dc.c:do_dc_join_filter_offer @ Pacemaker-2.1.11 -/
def designJudged (r : Request) : Prop :=
  (r.judgement = .ignored ↔ r.sameRound = false) ∧
  (r.judgement = .rejected ↔ r.sameRound = true ∧ (r.syncFailed = true ∨ r.active = false ∨
    r.compatible = false ∨ (r.best = true ∧ r.schemaKnown = false)))

/-- A check of how far the join is, which the DC makes after a request to join, after offers because
a node appeared, when it finds nobody to finalize, when a synchronization or its record of a node
that confirmed is done, and when a node leaves.

* `state`: `integration` or `finalizeJoin`;
* `sameMembership`: Corosync reported no new membership since the DC last went through its nodes to
  make offers, whether or not a node got one;
* `reported`: the DC already reacted to that membership;
* `welcomed`, `integrated`, `finalized`: how many nodes are in these phases;
* `haveCib`: in this round a synchronization succeeded and the DC has not begun to finalize again
  since, or it has, and the best CIB is its own (also while that waits for a transition).

upstream: daemons/controld/controld_join_dc.c:check_join_state @ Pacemaker-2.1.11 -/
structure JoinCheck where
  state : State
  sameMembership : Bool
  reported : Bool
  welcomed : Nat
  integrated : Nat
  finalized : Nat
  haveCib : Bool
  raised : Option Input

/-- **When a phase of the join is over**: the first when no offer is unanswered, the second when all
nodes that were accepted have confirmed. Nodes that were rejected do not hold it up. A new
membership has the DC make offers again before anything else.

upstream: daemons/controld/controld_join_dc.c:check_join_state @ Pacemaker-2.1.11 -/
def designJoinCheck (c : JoinCheck) : Prop :=
  (c.sameMembership = false → c.raised = if c.reported then none else some .nodeJoin) ∧
  (c.sameMembership = true → c.state = .integration →
    c.raised = if c.welcomed = 0 then some .integrated else none) ∧
  (c.sameMembership = true → c.state = .finalizeJoin → c.raised =
    if c.haveCib = true ∧ c.welcomed = 0 ∧ c.integrated = 0 ∧ c.finalized = 0 then some .finalized
    else none)

/-- The DC when it enters `policyEngine`, from any other state: how many nodes have a verdict and
have not confirmed, how many have confirmed and how many are active members; `sameMembership` as in
`JoinCheck`; and the input that it raises.

upstream: daemons/controld/controld_fsa.c:check_join_counts @ Pacemaker-2.1.11 -/
structure JoinCount where
  finalized : Nat
  confirmed : Nat
  active : Nat
  sameMembership : Bool
  raised : Option Input

/-- **A last look at the join before the scheduler**: an election when more nodes have joined than
are active, and new offers when fewer have and the membership changed. When fewer have joined and
the membership is the same, or a node has not confirmed, it is only logged and the DC goes on
without them.

upstream: daemons/controld/controld_fsa.c:check_join_counts @ Pacemaker-2.1.11 (called by
`do_state_transition`) -/
def designJoinCount (c : JoinCount) : Prop :=
  c.raised = if 0 < c.finalized then none else if c.active < c.confirmed then some .election
    else if c.confirmed < c.active ∧ c.sameMembership = false then some .nodeJoin else none

/-- The DC when it is to finalize a join (`Action.finalize`): how many nodes have not answered the
offer, and how many were accepted or rejected; whether no transition is running; whether it asks for
the synchronization of the CIBs; and whether it tries again later without a new input.

upstream: daemons/controld/controld_join_dc.c:do_dc_join_finalize @ Pacemaker-2.1.11 -/
structure Finalizing where
  unanswered : Nat
  judged : Nat
  transitionDone : Bool
  syncs : Bool
  waits : Bool

/-- **When a join is finalized**: only when every node with an offer has answered or left, and no
transition is running, for the end of which the DC waits. When there is nobody to accept or reject,
as all have joined already, the DC makes its check of the join (`designJoinCheck`) instead.

So the timeout of the first phase does not leave a silent node behind: the DC goes to the second
phase and waits there, until the node answers, which starts the first phase again, or the timeout of
the second phase starts an election. So a controller that is in the process group and never answers
keeps the others from joining. When it only leaves the process group while accepted nodes wait for
their verdict, they go on waiting for that timeout, unless a controller appears or the membership
changes: the DC checks how far the join is, and does not finalize it again. When nobody waits for a
verdict and the CIBs were synchronized in this round, that check ends the join.

A finalization that waits for the transition is tried again when the controller next has something
to do, whatever its state is then (`designWaiting`, `designStopped`).

upstream: daemons/controld/controld_join_dc.c:do_dc_join_finalize @ Pacemaker-2.1.11 -/
def designFinalizing (f : Finalizing) : Prop :=
  (f.syncs = true ↔ f.unanswered = 0 ∧ 0 < f.judged ∧ f.transitionDone = true) ∧
  (f.waits = true ↔ f.unanswered = 0 ∧ 0 < f.judged ∧ f.transitionDone = false)

/-- The transition graph of a controller: `gone` in one that never was the DC, and from the end of
its role until it becomes the DC again; `done` when no transition runs; or `running`.

upstream: daemons/controld/controld_transition.c:do_te_control @ Pacemaker-2.1.11 -/
inductive Graph where
  | gone | done | running
  deriving DecidableEq, Repr

/-- A controller that does an action that wants no transition to run.

* `finalizes`: the action is `Action.finalize`, when every offer was answered and a node waits for
  its verdict; else the one that has a transition stop. That comes with `nodeJoin` in `idle` and
  `transitionEngine`, with `joinResult` in these and `policyEngine`, and with `finalized` in
  `finalizeJoin` (and with inputs that nothing raises in such a state, or that are not modelled);
* `stops`: the state machine stops there (`Stopped`);
* `undefined`: it reads the graph through a null pointer.

upstream: daemons/controld/controld_transition.c:do_te_invoke @ Pacemaker-2.1.11 (`A_TE_HALT`,
`A_TE_CANCEL`; and daemons/controld/controld_join_dc.c:do_dc_join_finalize) -/
structure Waiting where
  finalizes : Bool
  dc : Bool
  graph : Graph
  stops : Bool
  undefined : Bool

/-- **What waits for the end of a transition**: the DC stops at both actions while one runs, so not
only when it finalizes, but mostly from the first offer of a join on. Having a transition stop does
nothing in a controller that is not the DC. Finalizing does not look at the role: when the DC loses
it while a finalization waits, that is tried again without a graph. (A DC always has one, so the
property does not say what the other action does without.)

upstream: daemons/controld/controld_transition.c:do_te_invoke @ Pacemaker-2.1.11 (and
daemons/controld/controld_join_dc.c:do_dc_join_finalize) -/
def designWaiting (w : Waiting) : Prop :=
  (w.finalizes = false → (w.dc = true → w.graph ≠ .gone) →
    (w.stops = true ↔ w.dc = true ∧ w.graph = .running) ∧ w.undefined = false) ∧
  (w.finalizes = true → (w.stops = true ↔ w.graph = .running) ∧
    (w.undefined = true ↔ w.graph = .gone))

/-- The state machine as it stops at an action.

* `asked`: since it last began it was asked to run: by an input that was raised, or as an offer was
  answered or refused;
* `starts`: the action is the end of the start, which waits for the membership, among others;
* `message`: the actions came with a message;
* `kept`: the action is still to be done, with the others that were left;
* `waits`: they wait with the message, behind what is in the queue; else they join the next entry
  taken, without it;
* `goesOn`: it begins anew at once, with the first entry of the queue.

upstream: daemons/controld/controld_messages.c:register_fsa_input_adv @ Pacemaker-2.1.11
(`I_WAIT_FOR_EVENT`; and daemons/controld/controld_control.c:do_started) -/
structure Stopped where
  asked : Bool
  starts : Bool
  message : Bool
  kept : Bool
  waits : Bool
  goesOn : Bool

/-- **What a stop does to other inputs**: they are not lost, but wait. The state machine begins anew
only if it was asked to since it began. Otherwise what is in the queue, such as a vote or a request
to join, waits for the next event that asks for it: a message, a change of the membership, a timer
or the end of the transition, but not an answer of the CIB manager that raises nothing. That goes on
for each: while a transition runs, a DC that wants it to stop is mostly one message behind. The
message with which the actions came waits with them, but not at the start (`crmd_fsa_stall(TRUE)`): a
controller that still starts has done with a message, such as an offer, once it was processed.

upstream: daemons/controld/controld_fsa.c:s_crmd_fsa @ Pacemaker-2.1.11 (its loop; and
lib/common/mainloop.c:crm_trigger_dispatch) -/
def designStopped (s : Stopped) : Prop :=
  s.kept = true ∧ (s.goesOn = true ↔ s.asked = true) ∧
  (s.waits = true ↔ s.message = true ∧ s.starts = false)

/-- The end of the synchronization of the CIBs for a join.

* `ok`: it succeeded; `oldData`: it failed as the CIB sent was older than the one it met;
* `dc`, `finalizing`: the node is still the DC, and in the state `finalizeJoin`;
* `unanswered`: how many nodes have not answered their offer;
* `accepted`: how many nodes are accepted and have no verdict yet; `pendingConfirm`: how many have
  one and have not confirmed; `sameMembership` as in `JoinCheck`;
* `raised`: the input that a failure raises; after a success, `designJoinCheck` says what is raised;
* `barred`: requests of the node whose CIB was asked for are rejected from now on, until it leaves;
* `verdicts`: the DC sends its verdicts to the nodes that it accepted or rejected.

upstream: daemons/controld/controld_join_dc.c:finalize_sync_callback @ Pacemaker-2.1.11 -/
structure Synced where
  ok : Bool
  oldData : Bool
  dc : Bool
  finalizing : Bool
  unanswered : Nat
  accepted : Nat
  pendingConfirm : Nat
  sameMembership : Bool
  raised : Option Input
  barred : Bool
  verdicts : Bool

/-- **What follows the synchronization**: verdicts when it succeeded, and, where the table has it
for `electionDc`, a new round of the join when it failed, without the node whose CIB was asked for
unless that CIB was just too old. The input for that is the one of a won election, whatever the node
is by then: in the state `election` it makes the node the DC without having won.

Nothing compares the round: the end of a synchronization that an earlier round asked for is taken
for that of the present one. So the verdicts of this round can be sent while its own
synchronization, perhaps from another node, still runs, and a late failure starts another round.

The verdicts are not sent when only rejected nodes are left and no offer is unanswered: the join is
over then, and those nodes are not told.

upstream: daemons/controld/controld_join_dc.c:finalize_sync_callback @ Pacemaker-2.1.11 (and
`record_failed_sync_node`, `finalize_join_for`) -/
def designSynced (s : Synced) : Prop :=
  (s.ok = false → s.raised = some .electionDc) ∧
  (s.barred = true ↔ s.ok = false ∧ s.oldData = false) ∧
  (s.verdicts = true ↔ s.ok = true ∧ s.dc = true ∧ s.finalizing = true ∧
    (s.sameMembership = false ∨ 0 < s.unanswered ∨ 0 < s.accepted ∨ 0 < s.pendingConfirm))

/-- The record that the CIB has of the resources of one node, around the DC's processing of the
confirmation of that node in its phase `finalized` and in the same round.

* `held r`: what the node's controller knew of resource `r` when it confirmed: the results of the
  operations that it saw end since it last connected to the executor, so at most since it was started;
* `reported r`: what the confirmation says; `now r`: what the DC's own controller knows as the DC
  processes the confirmation;
* `own`: the confirmation is the DC's own;
* `after r`: the record afterwards, if the CIB manager applies it (else the DC gives up);
* `lockBefore r`, `lockAfter r`: whether the record keeps `r` for the node while it is shut down
  (`shutdown-lock`);
* `pendingAfter r`: whether the record says afterwards that an operation on `r` is under way.

upstream: daemons/controld/controld_join_dc.c:do_dc_join_ack @ Pacemaker-2.1.11 (and
daemons/controld/controld_execd.c:controld_query_executor_state) -/
structure HistoryTaken (Resource Result : Type) where
  held : Resource → Option Result
  reported : Resource → Option Result
  now : Resource → Option Result
  own : Bool
  after : Resource → Option Result
  lockBefore : Resource → Bool
  lockAfter : Resource → Bool
  pendingAfter : Resource → Bool

/-- **What the DC records of a node that joined**: exactly what the node's controller knew, in place
of all that the CIB had, at once. The DC takes its own knowledge as it is when it processes its
confirmation (or what the confirmation says, if it cannot tell then: outside this statement).

It is the knowledge of the controller, not of the executor, and it begins with the connection to the
executor. So a controller that was restarted while resources ran reports none of them, but those of which an
operation has ended since (`designEndTold`), and the record of the others is gone, until they are probed.

An operation that is under way on the node is not in what the controller knows (`designReported`), and
that it had begun is no longer in the record afterwards, but for a resource that is locked to the node.
So a resource whose first start is under way as its node joins is in the record as it was before the
start, usually as found not running by its probe, until the start ends.

upstream: daemons/controld/controld_join_dc.c:do_dc_join_ack @ Pacemaker-2.1.11 (and
daemons/controld/controld_execd.c:build_active_RAs, which reads `resource_history`;
daemons/controld/controld_cib.c:controld_node_state_deletion_strings) -/
def designHistory {Resource Result : Type} (h : HistoryTaken Resource Result) : Prop :=
  h.reported = h.held ∧ h.after = (if h.own then h.now else h.reported) ∧
    (∀ r, h.lockAfter r = true → h.lockBefore r = true) ∧
    ∀ r, h.lockBefore r = false → h.pendingAfter r = false

/-- One moment when a controller may write who the DC is (`dc-uuid`) into the CIB.

* `joined`: the join just ended (`Action.recordDc`);
* `quorumChanged`: the cluster gained or lost quorum;
* `writes`: it writes its own identity.

upstream: daemons/controld/controld_membership.c:crm_update_quorum @ Pacemaker-2.1.11 -/
structure DcWrite where
  dc : Bool
  joined : Bool
  quorumChanged : Bool
  writes : Bool

/-- **When the CIB learns who the DC is**: at the end of a join, or when the quorum changes. So from
the takeover to the end of the first join it names the DC before, or none, unless the quorum
changes. No node writes that there is no DC.

upstream: daemons/controld/controld_membership.c:crm_update_quorum @ Pacemaker-2.1.11 (and
daemons/controld/controld_join_dc.c:do_dc_join_final) -/
def designDcWritten (w : DcWrite) : Prop :=
  w.writes = true ↔ w.dc = true ∧ (w.joined = true ∨ w.quorumChanged = true)

/-! ## The join, on the node that joins -/

/-- A message of a DC that a controller processes, an offer or a verdict that accepts it, and the
sender's place in what it knows.

* `dc`: it acts as the DC itself; `fromSelf`: it sent the message;
* `known`: it takes some node for the DC; `fromKnown`: that node sent the message;
* `taken`: it takes the sender for the DC and goes on;
* `asksAgain`: it forgets the DC, asks all nodes for a DC and waits for an offer again.

upstream: daemons/controld/controld_utils.c:update_dc @ Pacemaker-2.1.11 -/
structure FromDc where
  dc : Bool
  fromSelf : Bool
  known : Bool
  fromKnown : Bool
  taken : Bool
  asksAgain : Bool

/-- **Whom a node believes to be the DC**: the first that sends it an offer or accepts it, as long
as it knows none. A message of another one is dropped, and has the node ask again. A DC believes
only itself, and that it starts to wait for an offer raises an election (`Event.dcTimerStarted`).

A member that gets an offer goes back to `pending` first and forgets its DC as it does
(`designEntered`), so it takes the offer of any DC. Only a node that is waiting already drops that
of a second one.

upstream: daemons/controld/controld_utils.c:update_dc @ Pacemaker-2.1.11 (and
daemons/controld/controld_join_client.c:do_cl_join_query) -/
def designFromDc (m : FromDc) : Prop :=
  (m.taken = true ↔ (m.dc = true → m.fromSelf = true) ∧ (m.known = true → m.fromKnown = true)) ∧
  (m.asksAgain = true ↔ m.taken = false)

/-- The answer to an offer that a node took, once its CIB manager told it the version of its CIB.

* `newer`: it processed another offer meanwhile; `known`: it still takes some node for the DC;
* `requests`: it sends a request to join, with the version and the round of the offer, to the
  node that it takes for the DC now.

upstream: daemons/controld/controld_join_client.c:join_query_callback @ Pacemaker-2.1.11 -/
structure OfferAnswered where
  newer : Bool
  known : Bool
  requests : Bool

/-- **When an offer is answered**: only the last one, and only if the node did not forget the DC
meanwhile, as it does when an election reaches it. Otherwise it answers nothing, and the DC goes on
waiting.

upstream: daemons/controld/controld_join_client.c:join_query_callback @ Pacemaker-2.1.11 (and
`do_cl_join_offer_respond`) -/
def designOfferAnswered (a : OfferAnswered) : Prop :=
  a.requests = true ↔ a.newer = false ∧ a.known = true

/-- The verdict of a DC on a node's request, which the node processes.

* `accepts`: the node may join;
* `dc`, `fromSelf` as in `FromDc`; `taken`: `designFromDc` lets it take the message;
* `confirms`: it confirms to the DC, with what it knows of its resources and the round of the
  verdict;
* `raised`: the input that this raises;
* `staysDown`: its controller is not started again after it exits.

upstream: daemons/controld/controld_join_client.c:do_cl_join_finalize_respond @ Pacemaker-2.1.11 -/
structure Verdict where
  accepts : Bool
  dc : Bool
  fromSelf : Bool
  taken : Bool
  confirms : Bool
  raised : Option Input
  staysDown : Bool

/-- **What a node does with the verdict**, in a state in which the table has it answer one: a
rejection ends its controller for good, whichever node sent it and for whichever round. One that is
accepted confirms, and is a member from then on, before the DC has its confirmation. It does not
compare the round: that is left to the DC. (Its controller fails when it cannot tell what it knows
of its resources: outside this statement.)

upstream: daemons/controld/controld_join_client.c:do_cl_join_finalize_respond @ Pacemaker-2.1.11 -/
def designVerdict (v : Verdict) : Prop :=
  (v.accepts = false → v.raised = some .error ∧ v.staysDown = true ∧ v.confirms = false) ∧
  (v.accepts = true → v.staysDown = false ∧
    (v.confirms = true ↔ v.taken = true ∧ ¬ (v.dc = false ∧ v.fromSelf = true)) ∧
    v.raised = if v.confirms = true ∧ v.dc = false then some .notDc else none)

/-! ## The transitions

A transition is a graph of actions that the scheduler gives the DC: each waits for others (its inputs).
What is said of an action here is said upstream of a *synapse*, which has one action in the graphs that
the scheduler makes. An *order* is the message by which the DC has a node carry out an action on a
resource; the DC gives itself orders without a message. -/

/-- The states in which a controller neither goes on with a transition nor aborts one.

upstream: daemons/controld/controld_te_utils.c:te_graph_trigger @ Pacemaker-2.1.11 (and
`abort_transition_graph`; without `S_ILLEGAL`) -/
def State.leavesGraph : State → Bool
  | .starting | .pending | .notDc | .halt | .stopping | .terminate => true
  | _ => false

/-- An action of a transition that was not begun and whose node was not lost, as the DC goes through
the graph.

* `running`: the transition is not over; `state`: that of the DC;
* `waiting`: how many of its inputs have not ended; `failed`: how many ended in a failure that is
  not to be ignored (`on-fail`), or were given up;
* `foremost`: its priority is infinite; `outranked`: it is lower than that of an abort;
* `pseudo`: there is nothing to carry out;
* `full`: as many actions as the graph may have at once are under way (`batch-limit`);
* `busy`: its node has as many as it may have;
* `begun`: the DC orders it now.

upstream: lib/pacemaker/pcmk_graph_consumer.c:should_fire_synapse @ Pacemaker-2.1.11 (and
`pcmk__execute_graph`) -/
structure Firing where
  running : Bool
  state : State
  waiting : Nat
  failed : Nat
  foremost : Bool
  outranked : Bool
  pseudo : Bool
  full : Bool
  busy : Bool
  begun : Bool

/-- **When the DC orders an action**: once its inputs have ended, and well, unless its own priority is
infinite; not once an abort outranks it, but for one that is nothing to carry out.

The state does not matter as long as the DC keeps its role: also a DC that has called for an election,
or has nodes join, goes on with its transition, where nothing aborts that.

Left out: an input whose order could not be sent, which counts as neither.

upstream: lib/pacemaker/pcmk_graph_consumer.c:should_fire_synapse @ Pacemaker-2.1.11 (and
`update_synapse_ready`, `pcmk__update_graph`;
daemons/controld/controld_te_utils.c:te_graph_trigger) -/
def designOrdered (f : Firing) : Prop :=
  f.begun = true ↔ f.running = true ∧ f.state.leavesGraph = false ∧ f.full = false ∧
    f.waiting = 0 ∧ (f.failed = 0 ∨ f.foremost = true) ∧
    (f.pseudo = true ∨ (f.outranked = false ∧ f.busy = false))

/-- The DC as it has gone through the graph of a transition that ran.

* `underway`: how many actions were ordered, have not ended and were not given up;
* `begun`: how many it ordered now; `left`: how many it did not order;
* `over`: the transition is over.

upstream: lib/pacemaker/pcmk_graph_consumer.c:pcmk__execute_graph @ Pacemaker-2.1.11 -/
structure Pass where
  underway : Nat
  begun : Nat
  left : Nat
  over : Bool

/-- **When a transition is over**: when nothing is under way and nothing can be begun, whatever is
left. So one that was aborted ends only with the last action that was ordered, by its result or as the
DC gives it up. A DC may look at a transition that is over again, and finds the same.

upstream: lib/pacemaker/pcmk_graph_consumer.c:pcmk__execute_graph @ Pacemaker-2.1.11 -/
def designOver (p : Pass) : Prop :=
  p.over = true ↔ p.underway = 0 ∧ p.begun = 0

/-- A controller with a graph that aborts its transition.

* `running`: the transition is not over;
* `priority`: that of this abort; `before`, `after`: the highest of those of this transition;
* `awaitsAnswer`: whether it would still take an answer of the scheduler to an earlier question that
  has not reached it yet;
* `raises`: it raises the input for asking the scheduler anew, at once or after `transition-delay`;
* `asks`: it asks the scheduler for that input, if that comes in the same state;
* `stillRuns`: the transition is not over afterwards.

upstream: daemons/controld/controld_te_utils.c:abort_transition_graph @ Pacemaker-2.1.11 -/
structure Aborted where
  state : State
  running : Bool
  priority : Nat
  before : Nat
  after : Nat
  awaitsAnswer : Bool
  raises : Bool
  asks : Bool
  stillRuns : Bool

/-- **What an abort does**: it calls back nothing that was ordered. A transition that runs goes on with
what outranks the abort; where none runs, the scheduler is to be asked now. An answer that has not
reached the DC yet no longer counts; for one that has, see `designAnswerTaken`. In the states of
`State.leavesGraph` an abort does nothing.

While the DC elects or has nodes join, the input for asking the scheduler is dropped, as it is asked
after the join anyway. Not said here: when a transition that was aborted is over, the scheduler is
asked in the states `policyEngine` and `transitionEngine`, unless all its aborts were ones to wait
(`A_TE_HALT`).

upstream: daemons/controld/controld_te_utils.c:abort_transition_graph @ Pacemaker-2.1.11 (and
`update_abort_priority`; daemons/controld/controld_matrix.c:controld_fsa_get_action, for
`I_PE_CALC`) -/
def designAborted (a : Aborted) : Prop :=
  a.stillRuns = a.running ∧
  (a.state.leavesGraph = true → a.raises = false ∧ a.after = a.before) ∧
  (a.state.leavesGraph = false → a.awaitsAnswer = false ∧ (a.raises = true ↔ a.running = false) ∧
    (a.running = true → a.after = max a.before a.priority)) ∧
  (a.asks = true ↔ a.raises = true ∧ a.state ∈ [.idle, .policyEngine, .transitionEngine])

/-- A DC that takes an answer of the scheduler, a new transition, from its queue.

* `state`: its state then; `running`: it has a transition that is not over;
* `current`: the answer is still the one that it waits for; not so if an abort came after the answer
  had reached it, or it has asked again since;
* `delayed`: the timer of `transition-delay` runs, also if it was started for this very answer;
* `begins`: it begins the transition of the answer, in place of the one before; `aborts`: it aborts
  the transition that it has.

upstream: daemons/controld/controld_transition.c:do_te_invoke @ Pacemaker-2.1.11 (and
daemons/controld/controld_schedulerd.c:handle_reply) -/
structure AnswerTaken where
  state : State
  running : Bool
  current : Bool
  delayed : Bool
  begins : Bool
  aborts : Bool

/-- **Which answer of the scheduler the DC carries out**: any that reached it in time, if it comes to
it in the state `policyEngine` and nothing runs. That the answer is outdated by then has the DC abort,
so that the scheduler is asked again, but the DC begins the outdated transition all the same, unless
`transition-delay` is set (`current` is not in the condition of `begins`).

upstream: daemons/controld/controld_transition.c:do_te_invoke @ Pacemaker-2.1.11 (and
daemons/controld/controld_matrix.c:controld_fsa_get_action, for `I_PE_SUCCESS`) -/
def designAnswerTaken (a : AnswerTaken) : Prop :=
  (a.begins = true ↔ a.state = .policyEngine ∧ a.running = false ∧ a.delayed = false) ∧
  (a.aborts = true ↔ a.state = .policyEngine ∧ (a.running = true ∨ a.current = false))

/-- What an order is for, as far as the node that gets it distinguishes. Not meant are the orders to
cancel a repeated check and to delete what is known of a resource, which are carried out in any state.

upstream: daemons/controld/controld_execd.c:should_nack_action @ Pacemaker-2.1.11 -/
inductive Task where
  | start | stop | other
  deriving DecidableEq, Repr

/-- An order that reaches the controller of a node which knows the resource or can register it.

* `fromItsDc`: the sender is the node that it takes for the DC as the order comes; `sameDc`: it takes
  the same node for the DC when it is about to begin;
* `atOrder`, `atBegin`: its state as the order comes, and when it is about to begin;
* `asksAgent`: it first asks the resource agent what it can do (its metadata), and goes on with other
  things until the answer comes; `cached`: it has an answer from before; `usesParameters`: the agent is
  of a kind that has metadata, and that matters for the action;
* `shutdown`: it is shutting down when it is about to begin; `disconnected`: it has left the cluster
  then;
* `begins`, `refuses`: it gives the action to the executor, or answers that it does not.

upstream: daemons/controld/controld_execd.c:do_lrm_invoke @ Pacemaker-2.1.11 (and `do_lrm_rsc_op`,
`metadata_complete`) -/
structure OrderTaken where
  task : Task
  fromItsDc : Bool
  sameDc : Bool
  atOrder : State
  atBegin : State
  asksAgent : Bool
  cached : Bool
  usesParameters : Bool
  shutdown : Bool
  disconnected : Bool
  begins : Bool
  refuses : Bool

/-- **Which orders a node carries out**: all but those that its own state forbids when it is about to
begin. It carries out a stop in any state, and anything else only in `notDc`, `policyEngine` and
`transitionEngine`, and no start while it shuts down.

It compares the sender with the node that it takes for the DC neither as the order comes nor later
(`fromItsDc` and `sameDc` are not in the statement). A start always asks the agent first, however long
that takes, and a stop never does. So a start that one DC ordered can begin when the node has joined
another meanwhile, and a stop can overtake a start that was ordered before it. An action whose agent
answers when the controller has left the cluster is neither begun nor refused.

upstream: daemons/controld/controld_execd.c:should_nack_action @ Pacemaker-2.1.11 (and `do_lrm_invoke`,
`metadata_complete`; lib/common/actions.c:crm_op_needs_metadata) -/
def designOrderTaken (o : OrderTaken) : Prop :=
  (o.asksAgent = false → o.atBegin = o.atOrder ∧ o.sameDc = true) ∧
  (o.asksAgent = true ↔ o.task ≠ .stop ∧ o.usesParameters = true ∧
    (o.task = .start ∨ o.cached = false)) ∧
  (o.asksAgent = true ∧ o.disconnected = true → o.begins = false ∧ o.refuses = false) ∧
  (¬ (o.asksAgent = true ∧ o.disconnected = true) →
    (o.refuses = true ↔ (o.task = .start ∧ o.shutdown = true) ∨
      (o.task ≠ .stop ∧ o.atBegin ∉ [.notDc, .policyEngine, .transitionEngine])) ∧
    o.begins = !o.refuses)

/-- An action that a node's controller has just begun, ended or refused.

* `begun`: it has just begun; `refused`: it is refused; neither: it has ended, and was not cancelled;
* `recorded`: it is of a kind that the record of a resource keeps (no notification, for instance);
  `known`: the controller still knows the resource; `pendingToo`: the action is to be recorded as it
  begins (`record-pending`, the default);
* `postponed`: it is a repeated check whose first run is put off for more than five minutes;
* `state`: that of the controller;
* `writes`: it writes to the record in the CIB, as pending where it has just begun;
* `tellsDc`: it sends the result to whoever acts as the DC;
* `keeps`: it is from now on in what the controller knows of the resource (`HistoryTaken.held`).

upstream: daemons/controld/controld_execd.c:process_lrm_event @ Pacemaker-2.1.11 (and `do_lrm_rsc_op`;
daemons/controld/controld_cib.c:controld_record_pending_op) -/
structure Reported where
  begun : Bool
  refused : Bool
  recorded : Bool
  known : Bool
  pendingToo : Bool
  postponed : Bool
  state : State
  writes : Bool
  tellsDc : Bool
  keeps : Bool

/-- **How the DC learns of a result**: the node itself writes it into the CIB, whose change the DC
sees; only what is not written is sent to the DC, a refusal for instance, and that a check which is put
off for long has succeeded, as it begins. (A node that sends it does not name the DC that ordered the
action.) Whose CIB gets what is written says `designRecordSpread`.

What has begun is written as pending, but the controller does not count it among what it knows of the
resource until it has ended.

upstream: daemons/controld/controld_execd.c:process_lrm_event @ Pacemaker-2.1.11 (and
`update_history_cache`, `controld_ack_event_directly`;
daemons/controld/controld_cib.c:controld_record_pending_op) -/
def designReported (r : Reported) : Prop :=
  (r.begun = true → r.refused = false →
    (r.writes = true ↔ r.recorded = true ∧ r.pendingToo = true) ∧ r.tellsDc = r.postponed ∧
      r.keeps = false) ∧
  (r.refused = true → r.writes = false ∧ r.tellsDc = true ∧ r.keeps = false) ∧
  (r.begun = false → r.refused = false →
    (r.writes = true ↔ r.recorded = true ∧ r.known = true) ∧ r.tellsDc = !r.writes ∧
      (r.recorded = true → (r.keeps = true ↔ r.known = true)))

/-- An operation, not a repeated check, that ends on a node, and a controller of that node.

* `gaveIt`: this controller, not one that ran there before, gave the operation to the executor;
* `connected`: it has registered with the executor as a client as the operation ends. It does so as it starts,
  after it has joined the process group and before it takes part in a join, and it stays so until it
  disconnects as it shuts down, or its process ends;
* `told`: the executor tells it how the operation ended.

upstream: daemons/execd/execd_commands.c:send_cmd_complete_notify @ Pacemaker-2.1.11 -/
structure EndTold where
  gaveIt : Bool
  connected : Bool
  told : Bool

/-- **Which controller learns how an operation ended**: the one that is connected as it ends, whoever gave the
operation to the executor. The controller gives it without `lrmd_opt_notify_orig_only`, so the executor tells
all its clients. The executor and the operation outlive a controller that dies. So one that was started again
takes the result of an operation that its predecessor began for its own, and reports it (`designReported`);
only what ends while no controller is connected is lost.

Repeated checks are not meant: the executor cancels those of a client whose connection ends
(`lrmd_opt_drop_recurring`, with which the controller registers a resource).

upstream: daemons/controld/controld_execd_state.c:controld_execute_resource_agent @ Pacemaker-2.1.11 (and
daemons/controld/controld_execd.c:lrm_op_callback, `do_lrm_control`;
daemons/execd/execd_commands.c:send_cmd_complete_notify, `client_disconnect_cleanup`) -/
def designEndTold (t : EndTold) : Prop := t.told = t.connected

/-- A change that a controller makes to the record of a node's operations in the CIB: what began or ended
on its own node, or, as the DC, the history of a node that joined, or that a result did not come.

* `part`: the nodes whose CIB managers get what its own one sends, itself among them;
* `has p`: the CIB of `p` has the change, once its CIB manager has applied the request.

upstream: none (what the properties of the design are about) -/
structure RecordSpread (Node : Type) where
  part : List Node
  has : Node → Prop

/-- **Whose CIB gets a change of the record**: that of every node of the part, whatever the state of the
controller. In the states `election` and `pending`, and for the history of a node that joined and a result
that did not come, the controller asks for the change to stay in its own CIB (`cib_scope_local`). But its CIB
manager looks at that only in legacy mode, which it enters only when a peer sends it an update in the old
form (`PCMK__XA_CIB_UPDATE`). Otherwise it sends every change to all. A CIB manager may still refuse one.

upstream: daemons/based/based_callbacks.c:parse_local_options_v2 @ Pacemaker-2.1.11 (and
`forward_request`, `cib_legacy_mode`, `parse_peer_options_v2`; include/crm/cib/cib_types.h, on
`cib_scope_local`;
daemons/controld/controld_cib.c:crmd_cib_smart_opt) -/
def designRecordSpread {Node : Type} (r : RecordSpread Node) : Prop :=
  ∀ p ∈ r.part, r.has p

/-- The name of an action of a transition, which the DC gives with the order and the result brings back
(`transition-key`, but for the result that it expects).

* `controller`: a random name of the controller process that ordered it (`te_uuid`);
* `graph`: the number of the transition, which the scheduler gave; `action`: that of the action in it.

upstream: lib/common/actions.c:pcmk__transition_key @ Pacemaker-2.1.11 -/
structure ActionName where
  controller : Nat
  graph : Nat
  action : Nat
  deriving DecidableEq, Repr

/-- A result, not of a repeated check, that a DC which looks at it finds for an action that the cluster
ordered.

* `name`: the name of the action that the result brings; `pending`: it says only that the action has
  begun;
* `own`: the DC's own name as a controller; `graph`, `running`: the number of its transition, and
  whether that is not over;
* `there`: that transition has an action with the number of the name; `confirmed`: that has
  ended already, by a result, at the end of its time, or at once as the DC waits for no result;
  `givenUp`: the DC gave it up as its node was lost, which does not make it `confirmed`;
* `sameOperation`: that action is the one whose result this is: the same operation on the same resource
  and node;
* `bad`: the result is not the one expected, and a failure is not to be ignored;
* `confirms`: the DC takes the action for ended now; `aborts`: it aborts the transition.

upstream: daemons/controld/controld_te_events.c:process_graph_event @ Pacemaker-2.1.11 -/
structure ResultMatched where
  name : ActionName
  pending : Bool
  own : Nat
  graph : Nat
  running : Bool
  there : Bool
  confirmed : Bool
  givenUp : Bool
  sameOperation : Bool
  bad : Bool
  confirms : Bool
  aborts : Bool

/-- The result is named like an action of the transition that runs.

upstream: daemons/controld/controld_te_events.c:process_graph_event @ Pacemaker-2.1.11 -/
def ResultMatched.Named (r : ResultMatched) : Prop :=
  r.name.controller = r.own ∧ r.name.graph = r.graph ∧ r.running = true ∧ r.there = true

/-- **Which result ends an action**: the first that has its name. What the operation was, on which
resource and on which node, is not compared (`sameOperation` is not in the statement), so all rests on
the names being different (`designNumbered`).

So a result can still come for an action that the DC gave up as the node was lost. It counts as a
failure then, whatever it is.

A result with any other name, of an earlier transition or of another DC, aborts the transition; so the
DC decides anew after it, and it is not lost.

upstream: daemons/controld/controld_te_events.c:process_graph_event @ Pacemaker-2.1.11 -/
def designResultMatched (r : ResultMatched) : Prop :=
  (r.confirms = true ↔ r.pending = false ∧ r.Named ∧ r.confirmed = false) ∧
  (r.aborts = true ↔ r.pending = false ∧ (¬ r.Named ∨
    (r.confirmed = false ∧ (r.bad = true ∨ r.givenUp = true))))

/-- Two transitions that controllers got from their schedulers, one after the other on the same node.

* `first`, `second`: the names of the controller, and the numbers that the scheduler gave;
* `sameController`, `sameScheduler`: the process is the same;
* `connected`: the controller was connected to the scheduler, as a DC is, when the scheduler ended.

upstream: daemons/controld/controld_transition.c:do_te_control @ Pacemaker-2.1.11 (and
lib/pacemaker/pcmk_graph_producer.c:pcmk__create_graph) -/
structure Numbered where
  first : Nat × Nat
  second : Nat × Nat
  sameController : Bool
  sameScheduler : Bool
  connected : Bool

/-- **How the names are kept apart**: a controller keeps its name for as long as it runs, also when it
loses the role of the DC and becomes the DC again; the scheduler counts its transitions up, and begins
again at 1 when it is started again.

A controller whose scheduler ends while it is connected gives up soon after, so that its name ends too.
One that gave up the role of the DC has disconnected before, and does not notice. If it becomes the DC
again, its transitions can have the names of its earlier ones: the numbers are then not in order (the
last part excludes nothing there).

upstream: daemons/controld/controld_transition.c:do_te_control @ Pacemaker-2.1.11 (and
daemons/controld/controld_control.c, which forgets `te_uuid`;
daemons/controld/controld_schedulerd.c:handle_disconnect, `do_pe_control`;
lib/pacemaker/pcmk_graph_producer.c:pcmk__create_graph) -/
def designNumbered (n : Numbered) : Prop :=
  (n.first.1 = n.second.1 ↔ n.sameController = true) ∧
  (n.sameScheduler = true → n.first.2 < n.second.2) ∧
  (n.sameScheduler = false → n.connected = true → n.sameController = false)

/-- An action that was ordered and has not ended for the DC, when its time is up: its own timeout and
`cluster-delay`, since it was ordered.

* `running`: the transition is not over; `recorded`: as in `Reported`;
* `confirms`, `fails`: the DC takes it for ended, and for failed; `aborts`: it aborts the transition;
* `writes`: the DC writes the failure into the record of the node, in place of the node.

upstream: daemons/controld/controld_te_callbacks.c:action_timer_callback @ Pacemaker-2.1.11 -/
structure TimeUp where
  running : Bool
  recorded : Bool
  confirms : Bool
  fails : Bool
  aborts : Bool
  writes : Bool

/-- **What the DC does with an action whose result does not come**: it takes it for failed, aborts the
transition and records a timeout for the node. The action may still go on there, and nothing tells the
node.

upstream: daemons/controld/controld_te_callbacks.c:action_timer_callback @ Pacemaker-2.1.11 (and
daemons/controld/controld_te_actions.c:controld_record_action_timeout, `te_start_action_timer`) -/
def designTimeUp (t : TimeUp) : Prop :=
  t.confirms = t.running ∧ t.fails = t.running ∧ t.aborts = t.running ∧
  (t.writes = true ↔ t.running = true ∧ t.recorded = true)

/-- An action of a transition that runs, for a node that left the membership, or that left the process
group without being expected to.

* `onNode`: it is to be carried out there; `pseudo`, `fencing`: it is nothing to carry out, or the
  fencing of a node; `ended`: it has ended for the DC;
* `fails`: the DC gives it up, whether it was ordered or not.

upstream: daemons/controld/controld_te_events.c:fail_incompletable_actions @ Pacemaker-2.1.11 -/
structure NodeLost where
  onNode : Bool
  pseudo : Bool
  fencing : Bool
  ended : Bool
  fails : Bool

/-- **What becomes of the actions on a node that is lost**: the DC gives them up at once, and does not
wait for the time to be up.

upstream: daemons/controld/controld_te_events.c:fail_incompletable_actions @ Pacemaker-2.1.11 (and
daemons/controld/controld_callbacks.c:peer_update_callback,
daemons/controld/controld_membership.c:reap_dead_nodes) -/
def designNodeLost (l : NodeLost) : Prop :=
  l.fails = true ↔ l.onNode = true ∧ l.pseudo = false ∧ l.fencing = false ∧ l.ended = false

/-- A controller that stops being the DC, or becomes it.

* `after`: its transition graph afterwards;
* `underway`: how many of its orders have not ended; `calledBack`: how many of them it calls back.

upstream: daemons/controld/controld_transition.c:do_te_control @ Pacemaker-2.1.11 -/
structure RoleChange where
  becomes : Bool
  after : Graph
  underway : Nat
  calledBack : Nat

/-- **What a DC leaves behind**: its transition is gone at once, and the nodes to which it gave orders
are not told, so they carry them out. A new DC begins without a transition, and learns nothing of the
orders of the one before but by what the nodes report and write.

upstream: daemons/controld/controld_transition.c:do_te_control @ Pacemaker-2.1.11 (and
`create_blank_graph`) -/
def designRoleChange (c : RoleChange) : Prop :=
  c.calledBack = 0 ∧ c.after = (if c.becomes then .done else .gone)

/-! ## What clients ask for

A client that has the history of a resource erased (`crm_resource`, `--refresh`, and `--cleanup` where there
is a failure) sends a request for each resource and node, which gets to the controller of that node. One that
has a node removed (`crm_node`, `--remove`) sends one to the controller that it is connected to, and changes
the CIB itself afterwards. Putting a node in standby is a change of the configuration, for which the DC
aborts its transition (`designAborted`); that nothing runs there then is up to the scheduler. -/

/-- A request to erase what is known of a resource, as the controller of the node takes it, in whatever state
that is.

* `known`: the executor has the resource registered;
* `erasable`: the CIB manager says that the entry of the resource could be deleted, which it is asked first;
* `busy`: the executor counts an operation on the resource as active: one that it is carrying out, or that it
  has passed on and that waits for an earlier one (`designInTurn`), but of a
  repeated one only the first run (for a fence device, every run). That is cancelled too, but waited for;
* `unregisters`: the executor drops the resource, with the operations on it that it has not passed on, which end
  as cancelled;
* `forgets`: the controller drops at once what it knew of the resource, and asks for its entry in the CIB to
  be deleted;
* `told`: what it tells the client at once, whether the history was deleted;
* `earlier`: it tells the same to the clients whose earlier requests to erase the resource still wait.

upstream: daemons/controld/controld_execd.c:do_lrm_delete @ Pacemaker-2.1.11 (and `delete_resource`) -/
structure EraseTaken where
  known : Bool
  erasable : Bool
  busy : Bool
  unregisters : Bool
  forgets : Bool
  told : Option Bool
  earlier : Bool

/-- **What a node does with a request to erase the history of a resource**: the resource is dropped from the
executor, also while an operation on it is under way. What the controller and the CIB know then waits, and so
does the answer, until an operation on the dropped resource ends (`designErasedResult`). A resource that the
executor does not have is erased at once, without asking whether that is possible.

So a client may be told that the history was deleted while the operation is still under way: if it asks
again, as the executor does not have the resource any more. That ends the wait of the first request too.

The client is told before the CIB manager has answered the request to delete the entry; if that fails after
all, nobody is told.

Not said here: a start that waits for the metadata of the agent is not dropped (`designUnregistered`).

upstream: daemons/controld/controld_execd.c:do_lrm_delete @ Pacemaker-2.1.11 (and `do_lrm_invoke`,
`delete_resource`, `delete_rsc_entry`;
daemons/execd/execd_commands.c:process_lrmd_rsc_unregister, `free_rsc`) -/
def designEraseTaken (e : EraseTaken) : Prop :=
  (e.known = false → e.unregisters = false ∧ e.forgets = true ∧ e.told = some true) ∧
  (e.known = true → e.erasable = false →
    e.unregisters = false ∧ e.forgets = false ∧ e.told = some false) ∧
  (e.known = true → e.erasable = true → e.unregisters = true ∧ e.forgets = !e.busy ∧
    e.told = if e.busy then none else some true) ∧
  e.earlier = e.forgets

/-- The executor gets an operation on a resource, or one on it ends.

* `held`: the operations on the resource that the executor had before, and that have neither ended nor been
  dropped, in the order in which they were given: also those that were given before the resource was dropped and
  registered anew;
* `given`: the operation that it gets, or `none` as one ends;
* `mayEnd`: those of `held` that may end;
* `begins`: those that it begins to carry out;
* `left`: those that it has afterwards, as `held`.

upstream: daemons/execd/execd_commands.c:execute_resource_action @ Pacemaker-2.1.11 (and
lib/services/services.c:services_action_async_fork_notify) -/
structure InTurn (Op : Type) where
  held : List Op
  given : Option Op
  mayEnd : List Op
  begins : List Op
  left : List Op

/-- **The operations on a resource are carried out one after another, also across an erasure.** While the
resource is registered, the executor sees to that. If the resource was dropped and registered anew, the executor
does not know any more that an operation is still under way, and passes the next one on; but the library that
runs the agents has it wait until no other of the same resource is under way. An operation that waits there is
no longer dropped with the resource, unlike one that the executor has not passed on (`designEraseTaken`).

So a stop that is ordered after an erasure does not overtake the start that was under way. Its time runs from
when it begins, but the DC's timer from when it is ordered.

Not meant are the operations on fence devices, for which the library is not used, repeated checks, and
operations with a delay (`start-delay`).

upstream: lib/services/services.c:services_action_async_fork_notify @ Pacemaker-2.1.11 (and `is_op_blocked`,
`handle_blocked_ops`; daemons/execd/execd_commands.c:execute_resource_action, `free_rsc`) -/
def designInTurn {Op : Type} (t : InTurn Op) : Prop :=
  t.mayEnd = t.held.take 1 ∧
  t.begins = (match t.given with
    | some o => if t.held.isEmpty then [o] else []
    | none => (t.held.drop 1).take 1) ∧
  t.left = match t.given with
    | some o => t.held ++ [o]
    | none => t.held.drop 1

/-- An operation that the executor had, as the controller takes its end.

* `recorded`: it is of a kind that is recorded (not a notification, for one);
* `cancelled`: it ended as cancelled, as those do that the executor drops with the resource: the ones that it
  had not begun, and all repeated ones;
* `gone`: the executor did not have the resource as the operation ended; `registered`: it has it as the
  controller takes the end;
* `writes`: the controller writes the result to the CIB; `tellsDc`: it sends it to whoever acts as the DC;
* `erases`: it asks for the entry of the resource in the CIB to be deleted;
* `answers`: it tells the clients whose requests wait that the history was deleted.

upstream: daemons/controld/controld_execd.c:process_lrm_event @ Pacemaker-2.1.11 (`rsc_deleted`) -/
structure ErasedResult where
  recorded : Bool
  cancelled : Bool
  gone : Bool
  registered : Bool
  writes : Bool
  tellsDc : Bool
  erases : Bool
  answers : Bool

/-- **What becomes of an operation whose resource was erased meanwhile**: its result is recorded nowhere, but
sent to whoever acts as the DC then, and the history is erased now.

The first end of an operation on the resource does that, also of one that is dropped. So the history may be
erased, and the clients told, while another operation is still under way, as when a repeated check is dropped
during a notification.

If the resource was registered anew before the end, as an order to do something with it does, nothing tells
the erased one from it: the result is recorded, the history stays, and the requests go on waiting, until the
resource is erased again (`designEraseTaken`) or for good. If it was registered anew between the end and the
moment when the controller takes that, the result is written and then the entry deleted.

If the resource was erased only between the end and that moment, the history is erased already and the clients
are told. The result is then not recorded either, but sent to the DC.

upstream: daemons/controld/controld_execd.c:process_lrm_event @ Pacemaker-2.1.11 (and `delete_rsc_entry`;
daemons/execd/execd_commands.c:cmd_finalize, `free_rsc`) -/
def designErasedResult (r : ErasedResult) : Prop :=
  r.writes = (r.recorded && r.registered && !r.cancelled) ∧ (r.cancelled = false → r.tellsDc = !r.writes) ∧
    r.erases = r.gone ∧ r.answers = r.gone

/-- An operation that the executor drops with the resource before it has begun it, and that is no repeated
check, as the DC takes its end.

* `expectsZero`: the DC expects the exit status 0 of the operation: of a start or a stop, and of a check of
  a resource that it takes for running, but not of a probe where it takes the resource for stopped;
* `current`: it is an action of the transition that runs, and has not ended for the DC;
* `ends`: the DC takes the action for ended; `fails`: it takes it for failed.

upstream: daemons/execd/execd_commands.c:free_rsc @ Pacemaker-2.1.11 (and `create_lrmd_cmd`) -/
structure DroppedTaken where
  expectsZero : Bool
  current : Bool
  ends : Bool
  fails : Bool

/-- **An operation that was dropped before it began looks like one that succeeded**: the executor marks it as
cancelled, but leaves its exit status at 0, with which it was created. The DC compares only the exit status
with the one that it expects. So it takes a start or a stop that was never carried out for done, and goes on
with what was to come after it.

The erasure of the history has it abort its transition too (`designEraseSeen`), but the node sends the result
first and asks for the deletion after that.

upstream: daemons/controld/controld_te_events.c:process_graph_event @ Pacemaker-2.1.11 (and
daemons/controld/controld_execd.c:process_lrm_event;
daemons/execd/execd_commands.c:free_rsc, `create_lrmd_cmd`) -/
def designDroppedTaken (d : DroppedTaken) : Prop :=
  d.ends = d.current ∧ d.fails = (d.current && !d.expectsZero)

/-- An operation that a controller has its own executor begin, as the metadata that it waited for is there.

* `recorded`: it is of a kind that is recorded; `registered`: the executor still has the resource;
* `pending`: the CIB gets the operation as pending (`record-pending`, the default); `begins`: the executor
  takes it;
* `tellsDc`: the controller sends whoever acts as the DC that it failed; `fails`: it raises `I_FAIL`.

upstream: daemons/controld/controld_execd.c:metadata_complete @ Pacemaker-2.1.11 (and `do_lrm_rsc_op`) -/
structure BegunLate where
  recorded : Bool
  registered : Bool
  pending : Bool
  begins : Bool
  tellsDc : Bool
  fails : Bool

/-- **A resource may be gone as an operation on it begins**: that it is registered was looked at as the order
came, before the metadata was asked for. The operation is written to the CIB as pending all the same, the
executor refuses it, the DC is told that it failed, and the controller raises `I_FAIL`, which has it
recover, that is exit, in the states `idle` and `notDc`, but not in a DC with a transition under way
(`designTable`, `designEntered`; see `designReconnect`). Nothing takes the pending entry back at that moment.

Meant is an operation that the node does not refuse for its state (`designOrderTaken`).

upstream: daemons/controld/controld_execd.c:do_lrm_rsc_op @ Pacemaker-2.1.11 (and `metadata_complete`;
daemons/execd/execd_commands.c:process_lrmd_rsc_exec) -/
def designUnregistered (b : BegunLate) : Prop :=
  b.pending = b.recorded ∧ b.begins = b.registered ∧ (b.registered = false → b.tellsDc = true) ∧
    b.fails = !b.registered

/-- A controller that takes the input `I_FAIL`, as after an operation that the executor refused
(`designUnregistered`).

* `state`: that in which it takes it;
* `stopsGraph`: it has its transition stop (`A_TE_CANCEL`);
* `reconnects`: it closes its connection to the executor and opens another (`O_LRM_RECONNECT`);
* `forgets`: it has lost what it knew of the resources on its node, and the requests to erase that waited.

upstream: daemons/controld/controld_matrix.c:fsa_actions @ Pacemaker-2.1.11 (`I_FAIL`) -/
structure Failed where
  state : State
  stopsGraph : Bool
  reconnects : Bool
  forgets : Bool

/-- **A DC with a transition under way starts over with its executor after a failure**: it does not exit, but
has the transition stop and connects anew. With that it drops the history of its node, so that what it reports
in the next join lacks what ended before, and it never answers the clients that wait. The executor keeps the
resources, and tells the new connection how the operations end that are under way (`designEndTold`), though the
controller has already reported those as failed that it still counted. As it waits for the scheduler, a DC only
has the transition stop, and begins another join.

upstream: daemons/controld/controld_execd.c:do_lrm_control @ Pacemaker-2.1.11 (and
daemons/controld/controld_matrix.c:fsa_actions;
daemons/controld/controld_execd_state.c:lrm_state_disconnect, `lrm_state_reset_tables`) -/
def designReconnect (f : Failed) : Prop :=
  (f.stopsGraph = true ↔ f.state = .transitionEngine ∨ f.state = .policyEngine) ∧
  (f.reconnects = true ↔ f.state = .transitionEngine) ∧ f.forgets = f.reconnects

/-- The end of an erasure, as the DC sees it.

* `fromDc`: the DC's transition had asked for it, and no client;
* `entry`: the CIB had an entry of the resource on the node, which is deleted;
* `down`: the DC's transition has ordered an action that takes that node down;
* `refresh`: the node's controller sets `last-lrm-refresh` in the configuration to the time, in seconds;
  `newer`: it had another value;
* `aborts`: the DC, if it looks at the change of the CIB, aborts its transition (`designAborted`).

upstream: daemons/controld/controld_te_callbacks.c:process_delete_diff @ Pacemaker-2.1.11 -/
structure EraseSeen where
  fromDc : Bool
  entry : Bool
  down : Bool
  refresh : Bool
  newer : Bool
  aborts : Bool

/-- **The DC decides anew after an erasure**: for the deleted entry, unless it is having the node taken down
anyway, and for a mark that the node's controller sets in the configuration on the request of a client. The
mark is set also if there was no entry, and also if the executor could not drop the resource, but not if the
CIB manager said that the entry cannot be deleted. The second of two erasures in the same second changes
nothing of it.

upstream: daemons/controld/controld_te_callbacks.c:process_delete_diff @ Pacemaker-2.1.11 (and
`abort_unless_down`; daemons/controld/controld_execd.c:notify_deleted, `controld_trigger_delete_refresh`) -/
def designEraseSeen (e : EraseSeen) : Prop :=
  e.refresh = !e.fromDc ∧
  (e.aborts = true ↔ (e.entry = true ∧ e.down = false) ∨ (e.refresh = true ∧ e.newer = true))

/-- What a controller knows of a node `p`, as a client has a node removed (`crm_node`, `--remove`).

* `reached`: the controller got the request: it is in the part, and in the process group, of the one that
  the client asked, or is that one;
* `named`: the request names `p`: by its id if it has one, whatever name it has, and otherwise by its name;
* `active`: `p` is an active member, as far as this controller knows;
* `before`, `after`: it knows `p`, before and after the request.

upstream: lib/cluster/membership.c:pcmk__cluster_forget_cluster_node @ Pacemaker-2.1.11 (and
`should_forget_cluster_node`) -/
structure Forgotten where
  reached : Bool
  named : Bool
  active : Bool
  before : Bool
  after : Bool

/-- **Which controllers forget a node that is removed**: those that the request reaches, unless they take the
node for active. Each decides by what it knows itself, and none answers. So one that was parted, or did not
run, does not take part: if it ran, it goes on knowing the node. Nothing keeps one that has forgotten the node
from learning of it again.

upstream: daemons/controld/controld_messages.c:relay_message @ Pacemaker-2.1.11 (and `handle_request`, for
`CRM_OP_RM_NODE_CACHE`; lib/cluster/membership.c:should_forget_cluster_node) -/
def designForget (f : Forgotten) : Prop :=
  f.after = (f.before && !(f.reached && f.named && !f.active))

/-- When a controller writes the nodes of the cluster into the CIB.

* `started`: it has connected to the cluster as it starts;
* `joined`: a join is over, and the scheduler is to run;
* `membership`: the membership changed;
* `edited`: a client changed the nodes or the status in the CIB, other than Pacemaker's daemons and
  `attrd_updater`, `crm_attribute`, `crm_node`, `crm_resource` and `crm_ticket`: `cibadmin`, for one. So that
  `crm_node` deletes a node is no occasion.

upstream: daemons/controld/controld_membership.c:populate_cib_nodes @ Pacemaker-2.1.11 (its callers) -/
inductive NodesOccasion where
  | started | joined | membership | edited
  deriving DecidableEq, Repr

/-- What a controller writes into the CIB of the nodes of the cluster.

* `isDc`: it is the DC;
* `configured p`: Corosync's list of nodes has `p` with an id and a name; `usable`: that list could be read,
  and has such a node;
* `known p`: the controller knows `p` with its id and its name; `seen p`: it knows `p` with its id and a state,
  that it is a member or was lost;
* `writes`: it writes; `node p`: an entry of `p` among the nodes; `state p`: one in the status, which does not
  touch the history of operations there.

upstream: daemons/controld/controld_membership.c:populate_cib_nodes @ Pacemaker-2.1.11 -/
structure NodesWritten (Node : Type) where
  occasion : NodesOccasion
  isDc : Bool
  usable : Bool
  configured : Node → Prop
  known : Node → Prop
  seen : Node → Prop
  writes : Bool
  node : Node → Prop
  state : Node → Prop

/-- **Which nodes a controller writes into the CIB**: as it starts, those of Corosync's list, and as the DC,
on each of the other occasions, all that it knows. So a node that was removed from the CIB comes back into it
if a DC still knows it, or if Corosync's list still has it as a controller starts.

An entry is added or changed; none is deleted, but for one that has the name of a node that is known and
another id, and that is not known itself.

Meant is what is written of all nodes at once. The state of a single node is written on other occasions too:
as the DC sees its controller come or go, as it was fenced, which also makes the controller know it again, as
it joins, and as a DC that shuts down gives up its role.

upstream: daemons/controld/controld_membership.c:populate_cib_nodes @ Pacemaker-2.1.11 (and
`create_node_state_update`, `post_cache_update`; daemons/controld/controld_control.c:do_ha_control,
daemons/controld/controld_fsa.c:do_state_transition, daemons/controld/controld_cib.c:do_cib_updated) -/
def designNodesWritten {Node : Type} (w : NodesWritten Node) : Prop :=
  (w.writes = true ↔ w.occasion = .started ∨ w.isDc = true) ∧
  (w.writes = true → ∀ p,
    (w.node p ↔ if w.occasion = .started ∧ w.usable = true then w.configured p else w.known p) ∧
    (w.state p ↔ w.isDc = true ∧ w.seen p))

/-! ## Fencing -/

/-- The fencer's answer to a request for a fencing, as the controller that made it takes it. An answer that
does not come in time counts as a failure.

* `isDc`: the controller acts as the DC now;
* `running`: its transition has not ended; `named`: the request was made for that transition, by its number
  and the name of the controller (`designNumbered`);
* `succeeded`: the answer says so; `done`: the DC has taken the action for done before;
* `confirms`, `fails`: the DC takes the action of its transition for done, or for failed;
* `writes`: it records that the node is down (`designFencedWritten`).

upstream: daemons/controld/controld_fencing.c:tengine_stonith_callback @ Pacemaker-2.1.11 -/
structure FenceAnswered where
  isDc : Bool
  running : Bool
  named : Bool
  succeeded : Bool
  done : Bool
  confirms : Bool
  fails : Bool
  writes : Bool

/-- **Which answer counts**: only one to a request of the transition that runs, to a controller that is still
the DC. Any other answer is dropped, whether the node was fenced or not. What a success changes then comes
only from the news that every controller gets (`designFenceNews`).

upstream: daemons/controld/controld_fencing.c:tengine_stonith_callback @ Pacemaker-2.1.11 (and
`controld_execute_fence_action`; lib/fencing/st_client.c:stonith_async_timeout_handler) -/
def designFenceAnswered (a : FenceAnswered) : Prop :=
  let counts := a.isDc && a.running && a.named
  a.confirms = (counts && a.succeeded && !a.done) ∧ a.writes = a.confirms ∧
    a.fails = (counts && !a.succeeded)

/-- The news that a node was fenced, or could not be, as they come to one controller. Its fencer sends them to
every controller that is connected to one, whoever asked for the fencing.

* `succeeded`: the fencing did; `self`: the target is the node of this controller; `known`: the controller
  knows the target;
* `isDc`: it acts as the DC; `own`: the request was its own, by its name and the number of its process;
* `dcTarget`: it takes the target for the DC; `noDc`: it takes no node for the DC;
* `executed`: the fencer of this node had the device do it;
* `exits`: the controller exits, or has its node boot (`fence-reaction`);
* `forgets`: it takes the target for a node that has not joined and is meant to be down;
* `writes`: it records that the node is down (`designFencedWritten`);
* `remembers`: it puts the target on the list of those to record if it becomes the DC (`designCleanup`);
* `aborts`: it aborts its transition.

upstream: daemons/controld/controld_fencing.c:handle_fence_notification @ Pacemaker-2.1.11 -/
structure FenceNews where
  succeeded : Bool
  self : Bool
  known : Bool
  isDc : Bool
  own : Bool
  dcTarget : Bool
  noDc : Bool
  executed : Bool
  exits : Bool
  forgets : Bool
  writes : Bool
  remembers : Bool
  aborts : Bool

/-- **What a controller makes of the news of a fencing**: the DC records it, also if it has already taken the
answer to its own request. Of the others, only those do something for the cluster that had taken the target for
the DC, or that have no DC: each remembers it, and the one whose fencer carried it out records it at once.

So if the news come while the other controllers still take one for the DC that has just died, and the target is
a third node, **nobody has its history and its attributes deleted** for this fencing. Each of them still takes the
target for down (`forgets`), and the next DC writes that into the CIB as its first join ends
(`designNodesWritten`). But with the history of a resource that was active there, the scheduler has the node
fenced once more. And none looks at whether the target is back by then. A controller that hears that its own
node was fenced exits in every case, also if the node has booted since.

That the request was the DC's own is told by a name that is the same for two controllers on different nodes
whose processes have the same number. The transition of the DC is then aborted only by the change of the CIB,
if at all (`designDownExpected`).

upstream: daemons/controld/controld_fencing.c:handle_fence_notification @ Pacemaker-2.1.11 -/
def designFenceNews (w : FenceNews) : Prop :=
  let taken := w.succeeded && !w.self && w.known
  let late := taken && !w.isDc && (w.dcTarget || w.noDc)
  w.exits = (w.succeeded && w.self) ∧ w.forgets = taken ∧ w.remembers = late ∧
    w.writes = ((taken && w.isDc) || (late && w.executed)) ∧ w.aborts = (taken && w.isDc && !w.own)

/-- What a controller does as it records that a node was fenced.

* `back`: the node has booted since and is a member, or has joined, as this controller sees it;
* `seen`: the controller knows a state of the node, that it is a member or was lost;
* `phaseNone`: the controller takes the node for one that has not joined, and so does the CIB (`join`);
* `expectedDown`: the same of its being meant to be down (`expected`);
* `membership`: it writes into the CIB too whether the node is a member;
* `history`, `attributes`: it has what the CIB has of the node's operations and of its transient attributes
  deleted;
* `offers`: it offers the node to join, or has another join begin.

upstream: daemons/controld/controld_fencing.c:update_node_state_after_fencing @ Pacemaker-2.1.11 -/
structure FencedWritten where
  back : Bool
  seen : Bool
  phaseNone : Bool
  expectedDown : Bool
  membership : Bool
  history : Bool
  attributes : Bool
  offers : Bool

/-- **What is recorded of a node that was fenced**: that it has not joined and is meant to be down, and nothing
of its operations and its transient attributes.

That holds whatever `back` is. So if the node has already joined again, its new history goes too, the DC no
longer counts it, and nothing here has it join once more. Only whether it is a member is left to the
membership, as the C code says "because the node might have already rejoined before we get the stonith
result here".

The scheduler takes a node of which the CIB says that it is a member and meant to be down for one that is not
ready to run resources, and by default does not have it fenced (lib/pengine/unpack.c,
`determine_online_status_fencing`; with `node-pending-timeout` it does after that time).

These are two changes of the CIB. If it refuses the first, of the join and of what is expected, while a
transition of the DC runs, that transition ends with the DC's own stop, for which nobody had asked
(`cib_fencing_updated`); if none runs, the scheduler is only asked again.

upstream: daemons/controld/controld_fencing.c:update_node_state_after_fencing @ Pacemaker-2.1.11 (and
daemons/controld/controld_utils.c:crmd_peer_down; daemons/controld/controld_cib.c:controld_delete_node_state) -/
def designFencedWritten (w : FencedWritten) : Prop :=
  w.phaseNone = true ∧ w.expectedDown = true ∧ w.membership = !w.seen ∧ w.history = true ∧
    w.attributes = true ∧ w.offers = false

/-- What changes the list of the nodes that a controller remembers as fenced.

* `news p`: news of a fencing of `p`, which it remembers (`designFenceNews`);
* `member p`: `p` becomes a member, which it was not, as far as the controller knows;
* `follows`: the controller enters the state `notDc`, having joined a DC;
* `takesOver`: it becomes the DC.

upstream: daemons/controld/controld_fencing.c:add_stonith_cleanup @ Pacemaker-2.1.11 (and the other functions of
the "stonith cleanup list") -/
inductive CleanupEvent (Node : Type) where
  | news (p : Node) | member (p : Node) | follows | takesOver

/-- The list of the nodes that a controller remembers as fenced, at one such event.

* `before p`, `after p`: `p` is on it, before and after;
* `written p`: the controller records that `p` was fenced (`designFencedWritten`), for being on the list.

upstream: daemons/controld/controld_fencing.c:execute_stonith_cleanup @ Pacemaker-2.1.11 -/
structure Cleanup (Node : Type) where
  event : CleanupEvent Node
  before : Node → Prop
  after : Node → Prop
  written : Node → Prop

/-- **What a new DC makes good**: as it takes over, it records the fencing of every node that it remembers,
before any join. A node that becomes a member is taken off the list, so that its new state is not deleted. But
if the news come only after that, it is put on the list and stays there until the controller has a DC or is it.

upstream: daemons/controld/controld_fencing.c:execute_stonith_cleanup @ Pacemaker-2.1.11 (and
`remove_stonith_cleanup`, `purge_stonith_cleanup`; daemons/controld/controld_callbacks.c:peer_update_callback,
daemons/controld/controld_fsa.c:do_state_transition, daemons/controld/controld_election.c:do_dc_takeover) -/
def designCleanup {Node : Type} (c : Cleanup Node) : Prop :=
  ∀ q, match c.event with
    | .news p => (c.after q ↔ c.before q ∨ q = p) ∧ ¬ c.written q
    | .member p => (c.after q ↔ c.before q ∧ q ≠ p) ∧ ¬ c.written q
    | .follows => ¬ c.after q ∧ ¬ c.written q
    | .takesOver => ¬ c.after q ∧ (c.written q ↔ c.before q)

/-- How often one node could not be fenced, as one controller counts it.

* `isDc`: the controller acts as the DC;
* `answer`: it takes an answer that counts (`designFenceAnswered`), and otherwise news (`designFenceNews`);
  `succeeded`: these say that the node was fenced;
* `before`, `after`: the number, before and after.

upstream: daemons/controld/controld_fencing.c:st_fail_count_increment @ Pacemaker-2.1.11 (and
`st_fail_count_reset`) -/
structure FenceCounted where
  isDc : Bool
  answer : Bool
  succeeded : Bool
  before : Nat
  after : Nat

/-- **Every controller counts the failures, the DC only those of its own requests**: the DC by the answers, the
others by the news, so that a new DC goes on with the number. A success sets it to 0, and so does the request
to forget the node (`designForget`). A DC does not count a fencing that somebody else asked for, whether
it failed or not.

upstream: daemons/controld/controld_fencing.c:handle_fence_notification @ Pacemaker-2.1.11 (and
`tengine_stonith_callback`, `st_fail_count_increment`, `st_fail_count_reset`) -/
def designFenceCounted (c : FenceCounted) : Prop :=
  c.after = if c.answer != c.isDc then c.before else if c.succeeded then 0 else c.before + 1

/-- A fencing of the DC's transition, which runs, that failed: by an answer that counts, or as the DC lost its
connection to the fencer, by which those fail too that it has not asked for yet.

* `lost`: the connection was lost; `noDevice`: the answer is that there is no device for the node;
* `failures`: how often the node could not be fenced, this time included; where the connection was lost, which
  is not counted, the largest such number of any node;
* `max`: `stonith-max-attempts`;
* `again`: the DC has the transition end with a new one; otherwise with nothing (`designAborted`).

upstream: daemons/controld/controld_fencing.c:abort_for_stonith_failure @ Pacemaker-2.1.11 -/
structure FenceFailed where
  lost : Bool
  noDevice : Bool
  failures : Nat
  max : Nat
  again : Bool

/-- **When a DC tries again after a fencing failed**: at once, unless there is no device or it failed too often.
Then the transition ends and nothing follows it, until something else has the scheduler run, such as
`cluster-recheck-interval`. If something else aborts the same transition meanwhile so that a new one is to
follow, that one follows.

If the connection is lost after the transition is over, with a fencing that it never came to, the scheduler is
asked whatever the numbers are.

The number is not set back by waiting. So after `max` failures each further attempt needs such an occasion,
until one succeeds.

upstream: daemons/controld/controld_fencing.c:abort_for_stonith_failure @ Pacemaker-2.1.11 (and
`too_many_st_failures`, `tengine_stonith_callback`, `fail_incompletable_stonith`;
daemons/controld/controld_te_utils.c:update_abort_priority) -/
def designFenceFailed (f : FenceFailed) : Prop :=
  f.again = true ↔ (f.lost = true ∨ f.noDevice = false) ∧ f.failures < f.max

/-- A change by which a DC sees that a cluster node goes down, where the node is not shutting down.

* `left`: its controller left the process group, or the node the membership; otherwise its history or its
  transient attributes were deleted from the CIB;
* `fencing`: the DC's present transition, be it over or not, has asked for the fencing of the node;
* `aborts`: the DC aborts its transition for this;
* `forgets`: it takes the node for one that has not joined, for this.

upstream: daemons/controld/controld_te_events.c:match_down_event @ Pacemaker-2.1.11 -/
structure DownSeen where
  left : Bool
  fencing : Bool
  aborts : Bool
  forgets : Bool

/-- **A DC that is having a node fenced does not decide anew as the node goes down**, and leaves the node's
phase of the join as it is until the fencing is done. If the node is lost to the membership, that ends its
phase too, and the transition is aborted if it has another action on that node that has not ended
(`reap_dead_nodes`, `designNodeLost`); neither is meant here.

That the node comes up again is not held back: the DC has it join also while the fencing has not ended.

upstream: daemons/controld/controld_callbacks.c:peer_update_callback @ Pacemaker-2.1.11 (and
daemons/controld/controld_te_callbacks.c:abort_unless_down;
daemons/controld/controld_te_events.c:match_down_event) -/
def designDownExpected (d : DownSeen) : Prop :=
  d.aborts = !d.fencing ∧ d.forgets = (d.left && !d.fencing)

end PcmkVerif.Model.Controld.Design
