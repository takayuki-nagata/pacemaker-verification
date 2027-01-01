-- SPDX-License-Identifier: GPL-2.0-or-later
import PcmkVerif.Model.Controld.Types

/-!
# The controller: one node

What one controller does with a message, a change of the membership, a timer that runs out and an
answer of its CIB manager, as far as the election of the DC and the join go.

**One step** is one such event and all that follows from it in the state machine, until its queue is
empty or it stops. Upstream the corosync process group is read one message at a time
(`pcmk_cpg_dispatch`), and the state machine runs at a higher priority of the main loop, so before
the next message. The changes of the membership and the answers of the CIB manager come at the same
priority as the state machine, and several can come before it runs. The explorations leave that out;
in loose runs the state machine has a step of its own (`resume`, `Node.deferred`).

**Time.** What the elections read of the time is an argument (`Election.Reading`); timers only are
set or not, and may run out whenever a cluster lets them (`timer`). A timer with a period of zero,
which upstream never starts, is taken to run.

**Left out**, besides what `PcmkVerif.Model.Controld.Design` leaves out: the exit of a node that gets an offer from a
DC with an incompatible feature set (`verify_feature_set`), which here goes on; the shutdown; Pacemaker Remote nodes;
failures of the CIB manager other than of a synchronization and of the update of such a record, and of the executor;
the messages that only teach a node the name of another; and that a node of the process group that was lost for a
minute counts as a member of the cluster again (`pcmk__cpg_confchg_cb`).

What a transition does, and the records of resources, are in the model only where a controller has an `Engine`
(`PcmkVerif.Model.Controld.Transition`), and the fencing of nodes only where that has a `FenceState`; in a trace,
`Node.expectedDown` tells what the DC is having fenced. Else `graphStarts`, `graphEnds` and `recalculate` only say
that a transition runs, and that the scheduler is to run again. -/

namespace PcmkVerif.Model.Controld

open Design (State Input Action Phase Graph designTable)
open Election (NodeId Reading)

/-! ## The queue and the actions left -/

/-- Have the state machine run.

upstream: daemons/controld/controld_fsa.c:controld_trigger_fsa_as @ Pacemaker-2.1.11 -/
def Node.wake (n : Node) : Node := { n with woken := true }

/-- Append an entry to the queue, and have the state machine run.

upstream: daemons/controld/controld_messages.c:register_fsa_input_adv @ Pacemaker-2.1.11 -/
def Node.push (n : Node) (e : Entry) : Node := { n with queue := n.queue ++ [e], woken := true }

/-- Append an input to the queue.

upstream: daemons/controld/controld_messages.c:register_fsa_input_adv @ Pacemaker-2.1.11
(`register_fsa_input`, `register_fsa_input_later`) -/
def Node.raise (n : Node) (i : Input) (data : Option (NodeId × Msg) := none) : Node :=
  n.push { input := .input i, data }

/-- Put an input at the front of the queue.

upstream: daemons/controld/controld_messages.c:register_fsa_input_adv @ Pacemaker-2.1.11
(`register_fsa_input_before`) -/
def Node.raiseFirst (n : Node) (i : Input) (data : Option (NodeId × Msg) := none) : Node :=
  { n with queue := { input := .input i, data } :: n.queue, woken := true }

/-- Put an input for an error at the front of the queue, and behind it the actions left, with the
message `current` that the state machine is at.

upstream: daemons/controld/controld_messages.c:register_fsa_error_adv @ Pacemaker-2.1.11 -/
def Node.raiseError (n : Node) (i : Input) (current data : Option (NodeId × Msg) := none) : Node :=
  let saved := if n.acts.isEmpty then [] else [{ input := .none, data := current, acts := n.acts }]
  { n with queue := { input := .input i, data } :: saved ++ n.queue, acts := [], woken := true }

/-- Add an action to those left.

upstream: daemons/controld/controld_fsa.h:controld_set_fsa_action_flags @ Pacemaker-2.1.11 -/
def Node.want (n : Node) (a : Act) : Node := { n with acts := addAct a n.acts }

/-- Remove an action from those left.

upstream: daemons/controld/controld_fsa.h:controld_clear_fsa_action_flags @ Pacemaker-2.1.11 -/
def Node.unwant (n : Node) (a : Act) : Node := { n with acts := n.acts.filter (· ≠ a) }

/-- Change the controller in a step.

upstream: none (one step of one node) -/
def Step.map (s : Step) (f : Node → Node) : Step := { s with n := f s.n }

/-- Do something to others.

upstream: none (one step of one node) -/
def Step.emit (s : Step) (e : Effect) : Step :=
  { s with out := s.out ++ [e], marks := s.marks ++ [s.n.notes.length] }

/-- Log some lines (`Note`), or none.

upstream: none (the log messages as the model keeps them) -/
def Node.log (n : Node) (l : List Note) : Node := { n with notes := n.notes ++ l }

/-- Log a line.

upstream: none (the log messages as the model keeps them) -/
def Node.say (n : Node) (kind : String) (args : List Arg := []) : Node := n.log [{ kind, args }]

/-- Log a line in a step.

upstream: none (the log messages as the model keeps them) -/
def Step.say (s : Step) (kind : String) (args : List Arg := []) : Step := s.map (·.say kind args)

/-- The name of a state in the notes.

upstream: daemons/controld/controld_utils.c:fsa_state2string @ Pacemaker-2.1.11 -/
def stateName : State → String
  | .idle => "idle" | .election => "election" | .integration => "integration"
  | .finalizeJoin => "finalizeJoin" | .notDc => "notDc" | .policyEngine => "policyEngine"
  | .recovery => "recovery" | .releaseDc => "releaseDc" | .starting => "starting"
  | .pending => "pending" | .stopping => "stopping" | .terminate => "terminate"
  | .transitionEngine => "transitionEngine" | .halt => "halt"

/-- The name of an input in the notes.

upstream: daemons/controld/controld_utils.c:fsa_input2string @ Pacemaker-2.1.11 -/
def inputName : Input → String
  | .nodeJoin => "nodeJoin" | .joinOffer => "joinOffer" | .joinRequest => "joinRequest"
  | .joinResult => "joinResult" | .election => "election" | .electionDc => "electionDc"
  | .dcTimeout => "dcTimeout" | .notDc => "notDc" | .pending => "pending"
  | .releaseDc => "releaseDc" | .releaseSuccess => "releaseSuccess"
  | .integrated => "integrated" | .finalized => "finalized" | .error => "error" | .fail => "fail"

/-- The name of a message in the notes, that of its operation.

upstream: include/crm/crm.h:CRM_OP_JOIN_OFFER @ Pacemaker-2.1.11 (and the other `CRM_OP_*`) -/
def Msg.op : Msg → String
  | .election (.vote ..) => "vote" | .election (.noVote ..) => "no-vote"
  | .announce => "join_announce" | .offer _ => "join_offer" | .request .. => "join_request"
  | .ack .. => "join_ack_nack" | .confirm .. => "join_confirm" | .noop _ => "noop"
  | .order _ | .result _ => "lrm_invoke" | .forget _ => "rm_node_cache"

/-! ## Aborting the transition -/

/-- Abort the transition, with a priority: if it runs, that is noted, and also whether the scheduler is to
run again after it (`restart`); if none runs, the scheduler is to run again now. Nothing where the
transitions have no contents.

upstream: daemons/controld/controld_te_utils.c:abort_transition_graph @ Pacemaker-2.1.11 (and
`update_abort_priority`) -/
def Node.abort (n : Node) (priority : Nat := topPriority) (restart : Bool := true) : Node :=
  match n.te with
  | none => n
  | some e =>
    if n.state.leavesGraph then n
    else match n.graph with
      | .gone => n
      | .done => n.push { input := .calculate }
      | .running =>
        { n with te := some { e with aborted := max e.aborted priority, restart := e.restart || restart } }

/-- Give up the actions of the transition on node `p`, which was lost, and abort it if there are any.

upstream: daemons/controld/controld_te_events.c:fail_incompletable_actions @ Pacemaker-2.1.11 -/
def Node.loseActions (n : Node) (p : NodeId) : Node :=
  match n.te with
  | none => n
  | some e =>
    if n.graph = .running && e.actions.any (·.lostWith p) then
      { n with te := some (e.lose p) }.abort
    else n

/-! ## The nodes and the DC -/

/-- Change what the controller knows of a node.

upstream: none (access to the nodes) -/
def Node.setPeer (n : Node) (p : NodeId) (f : Peer → Peer) : Node :=
  { n with peers := n.peers.modify p f }

/-- The number of a phase.

upstream: include/crm/cluster.h:crm_join_phase @ Pacemaker-2.1.11 -/
def phaseNumber : Phase → Int
  | .nackQuiet => -2 | .nack => -1 | .none => 0 | .welcomed => 1 | .integrated => 2
  | .finalized => 3 | .confirmed => 4

/-- The phase after a wish to change it from `last` to `phase`: back to `none` or a rejection from
anywhere, else forward by one only.

upstream: daemons/controld/controld_join_dc.c:crm_update_peer_join @ Pacemaker-2.1.11 -/
def nextPhase (last phase : Phase) : Phase :=
  if phaseNumber phase ≤ 0 || phaseNumber phase == phaseNumber last + 1 then phase else last

/-- Change the phase of a node, where that is allowed.

upstream: daemons/controld/controld_join_dc.c:crm_update_peer_join @ Pacemaker-2.1.11 -/
def Node.setPhase (n : Node) (p : NodeId) (phase : Phase) : Node :=
  n.setPeer p fun q => { q with join := nextPhase q.join phase }

/-! ## What is expected of the nodes, and their states in the CIB -/

/-- Whether the fencing of nodes is modelled for the controller.

upstream: none (access to the fencing) -/
def Node.fences (n : Node) : Bool := n.te.any (·.fencing.isSome)

/-- Change what the controller has for the fencing of nodes, if it has it.

upstream: none (access to the fencing) -/
def Node.onFencing (n : Node) (f : FenceState → FenceState) : Node :=
  { n with te := n.te.map fun e => { e with fencing := e.fencing.map f } }

/-- What the controller expects of the node `p`.

upstream: include/crm/cluster.h:crm_node_t @ Pacemaker-2.1.11 (`expected`) -/
def Node.expected (n : Node) (p : NodeId) : Expected :=
  ((n.te.bind (·.fencing)).bind (·.expected[p]?)).getD .none

/-- Expect something of the node `p`.

upstream: lib/cluster/membership.c:pcmk__update_peer_expected @ Pacemaker-2.1.11 -/
def Node.expect (n : Node) (p : NodeId) (x : Expected) : Node :=
  n.onFencing fun f => { f with expected := f.expected.set p x }

/-- Write something of the states of nodes into the CIB.

upstream: daemons/controld/controld_membership.c:create_node_state_update @ Pacemaker-2.1.11 -/
def Node.writeStates (n : Node) (l : List StateWrite) : Node :=
  n.onFencing fun f => { f with writes := f.writes ++ l }

/-- What a controller writes of all nodes that it knows: whether they are members, whether their controllers are
there, and what it expects of them; with `joins`, also whether they have joined.

upstream: daemons/controld/controld_membership.c:populate_cib_nodes @ Pacemaker-2.1.11 -/
def Node.allStates (n : Node) (joins : Bool) : List StateWrite :=
  n.peers.zipIdx.filterMap fun (q, p) => if !q.known then none else
    some { node := p, member := some q.member, online := some q.online, expected := some (n.expected p),
           joined := if joins then some (phaseNumber q.join > 0) else none }

/-- Take the node `p` for one that is down: it has not joined, and is meant to be down. (That it is not a member,
where the controller did not know it, is so in the model from the start; that the DC sees this as a change, which may
abort its transition, is left out.)

upstream: daemons/controld/controld_utils.c:crmd_peer_down @ Pacemaker-2.1.11 -/
def Node.peerDown (n : Node) (p : NodeId) : Node :=
  ((n.setPeer p ({ · with known := true })).setPhase p .none).expect p .down

/-- Record that the node `p` was fenced: take it for down, write that, and have the operations that the CIB has of it
deleted. Whether it is a member is written only if the controller did not know it.

upstream: daemons/controld/controld_fencing.c:update_node_state_after_fencing @ Pacemaker-2.1.11 -/
def recordFenced (p : NodeId) (s : Step) : Step :=
  let seen := (s.n.peers[p]?.map Peer.known).getD false
  let w : StateWrite := { node := p, joined := some false, expected := some .down }
  (s.map fun n => (n.peerDown p).writeStates
    [if seen then w else { w with member := some false }]).emit (.fenced p)

/-- No transition of this controller is having nodes fenced any more, where that is modelled.

upstream: daemons/controld/controld_te_events.c:match_down_event @ Pacemaker-2.1.11 (the graph that it reads) -/
def Node.noDowns (n : Node) : Node :=
  { n with expectedDown := if n.fences then [] else n.expectedDown }

/-! ## The DC that a controller takes -/

/-- Forget who the DC is.

upstream: daemons/controld/controld_utils.c:update_dc @ Pacemaker-2.1.11 (without a message) -/
def Node.forgetDc (n : Node) : Node :=
  let n := n.log (n.dcName.toList.map fun d => { kind := "dc-unset", args := [.num d] })
  { n with dcName := none }

/-- Take the sender of a message for the DC, if nothing speaks against it; else ask for a DC again.
Returns whether it was taken.

upstream: daemons/controld/controld_utils.c:update_dc @ Pacemaker-2.1.11 (with a message) -/
def Node.updateDc (n : Node) (src : NodeId) : Node × Bool :=
  if (n.dc && src != n.self) || n.dcName.any (· != src) then
    let n := n.say "dc-conflict" [.num src]
    ({ n.want (.table .query) with woken := true }.want (.table .dcTimerStart), false)
  else
    let known := n.dcName = some src
    let n := n.log (if known then [] else [{ kind := "dc-set", args := [.num src] }])
    let n := n.onFencing fun f => if known then f else { f with expected := f.expected.set src .member }
    ({ n with dcName := some src }, true)

/-! ## How far the join is -/

/-- See how far the join is in the state `state`, and raise the input that follows. Returns what
upstream returns.

upstream: daemons/controld/controld_join_dc.c:check_join_state @ Pacemaker-2.1.11 -/
def Node.checkJoin (n : Node) (state : State) : Node × Bool :=
  let join := Arg.num n.joinId
  if n.membershipId ≠ n.peerSeq then
    ((if n.highestSeq < n.peerSeq then { n with highestSeq := n.peerSeq }.raiseFirst .nodeJoin
      else n).say "check-membership" [join],
      false)
  else if state = .integration then
    if n.phaseCount .welcomed = 0 then
      ((n.say "check-over" [join, .num (n.phaseCount .integrated)]).raiseFirst .integrated, true)
    else (n, false)
  else if state = .finalizeJoin then
    if !n.haveCib then (n.say "check-no-cib" [join], true)
    else if n.phaseCount .welcomed ≠ 0 then
      (n.say "check-welcomed" [join, .num (n.phaseCount .welcomed)], false)
    else if n.phaseCount .integrated ≠ 0 then
      (n.say "check-integrated" [join, .num (n.phaseCount .integrated)], false)
    else if n.phaseCount .finalized ≠ 0 then
      (n.say "check-finalized" [join, .num (n.phaseCount .finalized)], false)
    else ((n.say "check-complete" [join]).raise .finalized, true)
  else (n, false)

/-- The last look at the join as the DC enters `policyEngine`.

upstream: daemons/controld/controld_fsa.c:check_join_counts @ Pacemaker-2.1.11 -/
def Node.checkCounts (n : Node) : Node :=
  let counts := [Arg.num (n.phaseCount .confirmed), .num n.activeCount]
  if n.phaseCount .finalized > 0 then
    n.say "count-unconfirmed" [.num (n.phaseCount .finalized)]
  else if n.phaseCount .confirmed = n.activeCount then n.say "count-all"
  else if n.phaseCount .confirmed > n.activeCount then (n.say "count-more" counts).raise .election
  else if n.membershipId ≠ n.peerSeq then (n.say "count-membership").raiseFirst .nodeJoin
  else n.say "count-fewer" counts

/-! ## The actions of the election -/

/-- Vote for itself, or say why not.

upstream: daemons/controld/controld_election.c:do_election_vote @ Pacemaker-2.1.11 -/
def doVote (r : Reading) (s : Step) : Step :=
  let n := s.n
  if n.starting || n.state = .starting || n.state = .recovery || n.state = .stopping ||
      n.state = .terminate then
    let s := s.map (·.log (if n.state = .starting || n.state = .recovery || n.state = .stopping ||
      n.state = .terminate then [{ kind := "not-voting", args := [.word (stateName n.state)] }] else []))
    s.map (·.raise (if n.dc then .releaseDc else .pending))
  else
    let (e, m) := Election.vote n.election n.feature r (n.active n.self)
    let s := s.map ({ · with election := e })
    match m with
    | some m => (s.emit (.send none (.election m))).say "vote-started" [.num e.count]
    | none => s

/-- The lines of a vote or a no-vote that the node counted.

upstream: lib/cluster/election.c:election_count_vote @ Pacemaker-2.1.11 (and `compare_age`; its log
messages) -/
def countNotes (own : Nat) (src : NodeId) (m : Election.Msg) (c : Election.Counted) : List Note :=
  let (owner, round) := m.about src
  let times : List Note := match c.compared, m with
    | true, .vote _ _ cpu =>
      -- In seconds, or in microseconds where these are the same.
      let unit := if own / 1000000 = cpu / 1000000 then 1 else 1000000
      let args := [Arg.num (own / unit), .num (cpu / unit)]
      if cpu < own then [{ kind := "cpu-more", args }]
      else if own < cpu then [{ kind := "cpu-less", args }] else []
    | _, _ => []
  let about := [Arg.num round, .num src, .word (Msg.election m).op]
  let lost : Note := { kind := "vote-lost", args := about ++ [.num owner] }
  times ++ match c.said with
  | .silent => []
  | .ignored => [{ kind := "vote-ignored", args := about }]
  | .counted => [{ kind := "vote-done", args := about ++ [.word "counted"] }]
  | .outside => [{ kind := "vote-done", args := about ++ [.word "outside"] }]
  | .pass => [{ kind := "vote-pass", args := about ++ [.num owner] }]
  | .damped => [{ kind := "vote-damped", args := [.num round, .num src] }, lost]
  | .lost => [lost]

/-- Count a vote or a no-vote, and do what the result asks for.

upstream: daemons/controld/controld_election.c:do_election_count_vote @ Pacemaker-2.1.11 -/
def doCount (r : Reading) (src : NodeId) (m : Election.Msg) (s : Step) : Step :=
  let n := s.n
  let c := Election.countVote n.self n.feature r (n.state ≠ .starting) n.active n.election src m
  let s := s.map fun n => { n.log (countNotes r.cpu src m c) with election := c.election }
  let s := match c.answer with
    | some a => s.emit (.send (some src) (.election a))
    | none => s
  match c.result with
  | some .start => s.map fun n => { n with election := Election.reset n.election }.raise .election
  | some .lost => s.map fun n =>
      let n := n.forgetDc
      if n.dc then { n.raise .releaseDc with primary := false }
      else if n.state ≠ .starting then n.raise .pending
      else n
  | _ => s

/-- Look whether it won the election.

upstream: daemons/controld/controld_election.c:do_election_check @ Pacemaker-2.1.11 (and
`election_win_cb`) -/
def doCheck (s : Step) : Step :=
  if s.n.state = .election then
    let (e, won) := Election.check s.n.election s.n.activeCount
    s.map fun n =>
      let n := n.log (n.election.voted.toList.map fun voted =>
        if won then { kind := "vote-won" }
        else { kind := "votes-missing",
               args := [.num (n.activeCount - voted.length), .num n.activeCount] })
      let n := { n with election := e }
      if won then n.raise .electionDc else n
  else s.say "not-electing"

/-- Record the fencing of each node that the controller remembers as fenced, and forget them.

upstream: daemons/controld/controld_fencing.c:execute_stonith_cleanup @ Pacemaker-2.1.11 -/
def cleanUp (s : Step) : Step :=
  let ps := ((s.n.te.bind (·.fencing)).map (·.cleanup)).getD []
  (ps.foldl (fun s p => recordFenced p s) s).map (·.onFencing ({ · with cleanup := [] }))

/-- Become the DC, with a transition graph in which nothing is left to do, if there is none. Before that the
fencings that the controller remembers are recorded (`cleanUp`).

upstream: daemons/controld/controld_election.c:do_dc_takeover @ Pacemaker-2.1.11 (and
controld_transition.c:do_te_control, `A_TE_START`) -/
def doTakeOver (s : Step) : Step :=
  s.map fun n =>
    let n : Node := { n with expectedDown := if n.graph = .gone then n.noDowns.expectedDown else n.expectedDown }
    let n := (n.log (if n.graph = .gone then [{ kind := "te-active" }] else [])).say "dc-takeover"
    let te := n.te.map fun e =>
      let e := if n.dc then e else { e with takes := e.takes + 1 }
      if n.graph = .gone then e.blank else e
    { n with dc := true, election := Election.reset n.election, primary := true,
             graph := if n.graph = .gone then .done else n.graph, te }

/-- The end of the role of the DC, and of the transition graph.

upstream: daemons/controld/controld_election.c:do_dc_release @ Pacemaker-2.1.11 (`A_DC_RELEASED`;
and controld_transition.c:do_te_control, `A_TE_STOP`, which always comes with it) -/
def doReleased (s : Step) : Step :=
  s.map fun n =>
    { ((n.say "dc-released").say "te-inactive").noDowns with
      graph := .gone, te := n.te.map Engine.blank }.raise .releaseSuccess

/-- Start the timer of a node without a DC; a DC that does calls for an election.

upstream: daemons/controld/controld_timers.c:do_timer_control @ Pacemaker-2.1.11
(`A_DC_TIMER_START`) -/
def doDcTimerStart (s : Step) : Step :=
  s.map fun n =>
    let n := { n with dcTimer := true }
    if n.dc then n.raise .election else n

/-! ## The actions of the join, on the node that joins -/

/-- Ask all nodes for a DC.

upstream: daemons/controld/controld_join_client.c:do_cl_join_query @ Pacemaker-2.1.11 -/
def doQuery (s : Step) : Step :=
  ((s.map Node.forgetDc).say "dc-queried").emit (.send none .announce)

/-- Say that this node is there, if it waits for a DC and has started.

upstream: daemons/controld/controld_join_client.c:do_cl_join_announce @ Pacemaker-2.1.11 -/
def doAnnounce (s : Step) : Step :=
  if s.n.state ≠ .pending || s.n.starting then s
  else ((s.say "announces").map Node.forgetDc).emit (.send none .announce)

/-- Answer the offer of `src` in round `round`: first ask the CIB manager for the version of the
CIB, for this offer only (`queryDone`).

upstream: daemons/controld/controld_join_client.c:do_cl_join_offer_respond @ Pacemaker-2.1.11 -/
def doAnswerOffer (src : NodeId) (round : Nat) (s : Step) : Step :=
  let (n, taken) := { s.n with query := none }.updateDc src
  let s := { s with n }
  if taken then
    (s.map fun n =>
      { n with query := some round, woken := true }.want (.table .dcTimerStop)).emit .queryCib
  else s.say "offer-discarded" [.num src]

/-- The CIB manager told the version of the CIB: request to join, unless the DC was forgotten
meanwhile.

upstream: daemons/controld/controld_join_client.c:join_query_callback @ Pacemaker-2.1.11 -/
def answerQuery (version : Cib.Version) (schemaKnown : Bool) (s : Step) : Step :=
  match s.n.query with
  | none => s
  | some round =>
    let s := s.map ({ · with query := none })
    match s.n.dcName with
    | some dc => (s.say "join-answered" [.num round, .num dc]).emit
        (.send (some dc) (.request round version s.n.feature schemaKnown))
    | none => s.say "offer-forgotten" [.num round]

/-- Do what the verdict of `src` in round `round` asks for.

upstream: daemons/controld/controld_join_client.c:do_cl_join_finalize_respond @ Pacemaker-2.1.11 -/
def doAnswerVerdict (src : NodeId) (round : Nat) (accepts : Bool) (s : Step) : Step :=
  if !accepts then
    (s.say "verdict-rejects" [.num round, .num src]).map fun n =>
      { n.raiseError .error (some (src, .ack round accepts)) with staysDown := true }
  else if !s.n.dc && src == s.n.self then s.say "verdict-own"
  else
    let (n, taken) := s.n.updateDc src
    let s := { s with n }
    if taken then
      let s := (s.say "verdict-confirmed" [.num round, .num src]).emit
        (.send (some src) (.confirm round (s.n.te.bind (·.held))))
      if s.n.dc then s else s.map (·.raiseFirst .notDc)
    else s.say "verdict-discarded" [.num src]

/-! ## The actions of the join, on the DC -/

/-- Offer a join to node `p`; with `unknownOnly`, only if it has no offer yet or was rejected.

upstream: daemons/controld/controld_join_dc.c:join_make_offer @ Pacemaker-2.1.11 -/
def makeOffer (unknownOnly : Bool) (s : Step) (p : NodeId) : Step :=
  let about := [Arg.num s.n.joinId, .num p]
  if !s.n.active p then
    let known := (s.n.peers[p]?.map Peer.known).getD false
    -- "any node that dies at the same time as the old DC and is not running resource (still) won't be fenced"
    let lost := known && !(s.n.peers[p]?.map Peer.member).getD false && s.n.expected p = .none
    (s.map (·.log (if known then [{ kind := "offer-inactive", args := about }] else []))).map
      (·.onFencing fun f => if lost then { f with expected := f.expected.set p .down } else f)
  else
    let s := s.map (·.log (if s.n.membershipId ≠ s.n.peerSeq then
      [{ kind := "offer-membership", args := [.num s.n.joinId] }] else []))
    let s := s.map fun n => { n with membershipId := n.peerSeq }
    if unknownOnly && phaseNumber (s.n.phase p) > 0 then s.say "offer-known" about
    else ((s.say "offer-made" about).map fun n => (n.setPhase p .none).setPhase p .welcomed).emit
      (.send (some p) (.offer s.n.joinId))

/-- The nodes that the controller knows, in the order in which it goes through them (`Node.table`).

upstream: lib/cluster/membership.c:crm_peer_cache @ Pacemaker-2.1.11 -/
def Node.ids (n : Node) : List NodeId :=
  let all := List.range n.peers.length
  if n.table.isEmpty then all
  else n.table.eraseDups.filter (· < n.peers.length) ++ all.filter (!n.table.contains ·)

/-! ## The nodes of the cluster -/

/-- Whether the controller knows the node `p`: it has it in its cache.

upstream: lib/cluster/membership.c:crm_peer_cache @ Pacemaker-2.1.11 -/
def Node.knows (n : Node) (p : NodeId) : Bool := (n.peers[p]?.map Peer.known).getD false

/-- The nodes that a controller writes into the CIB, if it does: those that Corosync's list has
(`configured`) as it starts, and all that it knows as the DC. (Upstream it writes those it knows also as it
starts, if that list cannot be read.) A client that edits the CIB is left out.

upstream: daemons/controld/controld_membership.c:populate_cib_nodes @ Pacemaker-2.1.11 (and its callers) -/
def Node.nodesWritten (n : Node) (occasion : Design.NodesOccasion) (configured : List NodeId) :
    Option (List NodeId) :=
  if occasion = .started then some configured
  else if n.dc then some (n.ids.filter n.knows) else none

/-- The controller writes the nodes that it knows into the CIB, if it is the DC.

upstream: daemons/controld/controld_membership.c:populate_cib_nodes @ Pacemaker-2.1.11 -/
def Node.writeNodes (n : Node) (occasion : Design.NodesOccasion) : Node :=
  { n with writes := (n.nodesWritten occasion []).or n.writes }

/-- Forget the node `p`, unless it is active.

upstream: lib/cluster/membership.c:pcmk__cluster_forget_cluster_node @ Pacemaker-2.1.11 (and
`should_forget_cluster_node`) -/
def Node.forgetNode (n : Node) (p : NodeId) : Node := if n.active p then n else n.setPeer p fun _ => {}

/-- Begin a new round: every node starts over, and there is no best offer.

upstream: daemons/controld/controld_join_dc.c:start_join_round @ Pacemaker-2.1.11 (and the new
number, in `do_dc_join_offer_all`) -/
def Node.newRound (n : Node) : Node :=
  { n with joinId := n.joinId + 1, peers := n.peers.map ({ · with join := .none }), best := none,
           haveCib := false }

/-- Offer a join to all, in a new round.

upstream: daemons/controld/controld_join_dc.c:do_dc_join_offer_all @ Pacemaker-2.1.11 -/
def doOfferAll (s : Step) : Step :=
  let s := s.n.ids.foldl (makeOffer false)
    (s.map fun n => (n.newRound.say "join-round" [.num (n.joinId + 1)]).forgetDc)
  s.say "offers-all" [.num s.n.joinId, .num (s.n.phaseCount .welcomed)]

/-- Offer a join to the node that asked, and to the DC itself, and abort the transition; or, where it is
not known who appeared, offer it to those that have no offer.

upstream: daemons/controld/controld_join_dc.c:do_dc_join_offer_one @ Pacemaker-2.1.11 -/
def doOfferOne (asked : Option NodeId) (s : Step) : Step :=
  match asked with
  | none =>
    let s := s.n.ids.foldl (makeOffer true) (s.say "offers-appeared" [.num s.n.joinId])
    s.map fun n => (n.checkJoin n.state).1
  | some p =>
    let s := makeOffer false (s.map (·.setPhase p .none)) p
    let s := if p ≠ s.n.self then makeOffer false s s.n.self else s
    (s.map (·.abort)).say "offers-one" [.num s.n.joinId, .num (s.n.phaseCount .welcomed)]

/-- Whether the DC accepts a request of the present round, and the best offer then.

upstream: daemons/controld/controld_join_dc.c:do_dc_join_filter_offer @ Pacemaker-2.1.11 -/
def Node.judge (n : Node) (src : NodeId) (version : Cib.Version) (feature : Nat)
    (schemaKnown : Bool) : Bool × Option (NodeId × Cib.Version) :=
  let better := Cib.betterOffer n.self n.best src version
  if n.failedSyncs.contains src || !n.active src || !featureCompatible n.feature feature then
    (false, n.best)
  else if better ≠ n.best && !schemaKnown then (false, n.best)
  else (true, better)

/-- The line of the verdict on a request of the present round: why it is not accepted, or how its CIB
compares with the best offer so far.

upstream: daemons/controld/controld_join_dc.c:do_dc_join_filter_offer @ Pacemaker-2.1.11 (its log
messages) -/
def Node.judgeNote (n : Node) (src : NodeId) (version : Cib.Version) (accepts : Bool) : Note :=
  let about := [Arg.num n.joinId, .num src]
  if accepts then
    { kind := "join-accepted", args := about ++ [.word (match n.best with
      | none => "first"
      | some (_, v) => match Cib.compareVersions v version with
        | .lt => "better"
        | .eq => if src == n.self then "better" else "plain"
        | .gt => "plain")] }
  else if n.failedSyncs.contains src || n.active src then { kind := "request-rejected", args := about }
  else { kind := "request-inactive", args := about }

/-- The line with the version of a CIB that was offered: that of a better offer as it is taken, and that
of the best as the join is finalized.

upstream: daemons/controld/controld_join_dc.c:do_dc_join_filter_offer @ Pacemaker-2.1.11 ("New max
generation"; and `do_dc_join_finalize`, "Requested CIB version") -/
def generationNote (v : Cib.Version) : Note :=
  { kind := "join-generation",
    args := [.num v.adminEpoch.toNat, .num v.epoch.toNat, .num v.numUpdates.toNat] }

/-- Take a request to join.

upstream: daemons/controld/controld_join_dc.c:do_dc_join_filter_offer @ Pacemaker-2.1.11 -/
def doTakeRequest (src : NodeId) (round : Nat) (version : Cib.Version) (feature : Nat)
    (schemaKnown : Bool) (s : Step) : Step :=
  let s := if round ≠ s.n.joinId then s.say "request-ignored" [.num round, .num src] else
    let (accepts, best) := s.n.judge src version feature schemaKnown
    let note := s.n.judgeNote src version accepts
    let better := if note.args.contains (.word "better") then [generationNote version] else []
    let s := (s.map (·.log (note :: better))).map fun n => ({ n with best }.setPhase src
      (if accepts then .integrated else if feature < featureNacked then .nackQuiet else .nack)).expect src
      (if accepts then .member else .nack)
    s.say "accepted-count" [.num s.n.joinId, .num (s.n.phaseCount .integrated)]
  s.map fun n => (n.checkJoin n.state).1

/-- How many nodes wait for a verdict.

upstream: daemons/controld/controld_join_dc.c:do_dc_join_finalize @ Pacemaker-2.1.11
(`count_finalizable`) -/
def Node.finalizable (n : Node) : Nat :=
  n.phaseCount .integrated + n.phaseCount .nack + n.phaseCount .nackQuiet

/-- Have the transition stop. Returns whether the state machine stops, as one runs.

upstream: daemons/controld/controld_transition.c:do_te_invoke @ Pacemaker-2.1.11 (`A_TE_HALT`,
`A_TE_CANCEL`) -/
def doHalt (s : Step) (restart : Bool := false) : Step × Bool :=
  (if s.n.dc then s.map (·.abort topPriority restart) else s, s.n.dc && s.n.graph = .running)

/-- Finalize the join: have the best CIB copied to all. Returns whether the state machine stops, as
a transition runs. Without a graph what upstream does is undefined; the controller is taken to be
gone.

upstream: daemons/controld/controld_join_dc.c:do_dc_join_finalize @ Pacemaker-2.1.11 -/
def doFinalize (s : Step) : Step × Bool :=
  let join := Arg.num s.n.joinId
  if s.n.phaseCount .welcomed ≠ 0 then
    (s.say "finalize-unanswered" [join, .num (s.n.phaseCount .welcomed)], false)
  else if s.n.finalizable = 0 then
    ((s.say "finalize-nobody" [join]).map fun n => (n.checkJoin n.state).1, false)
  else
    let from_ := (s.n.best.map (·.1)).getD s.n.self
    let s := s.map ({ · with haveCib := from_ == s.n.self })
    match s.n.graph with
    | .running => (s.say "finalize-delayed" [join], true)
    | .gone => ((s.map ({ · with exited := true, queue := [], acts := [] })).emit .undefined, false)
    | .done =>
      let requested := s.n.best.toList.map fun (_, v) => generationNote v
      (((s.map (·.log (⟨"join-finalized", [join, .num s.n.finalizable, .num from_]⟩ :: requested))).map fun n =>
        { n with syncs := n.syncs ++ [from_] }).emit (.syncFrom from_), false)

/-- Send node `p` its verdict, if it waits for one.

upstream: daemons/controld/controld_join_dc.c:finalize_join_for @ Pacemaker-2.1.11 -/
def finalizeFor (s : Step) (p : NodeId) : Step :=
  match s.n.phase p with
  | .integrated =>
    if s.n.active p then
      ((s.say "verdict-sent" [.num s.n.joinId, .num p, .word "ack"]).map
        fun n => (n.setPhase p .finalized).expect p .member).emit (.send (some p) (.ack s.n.joinId true))
    else s.map (·.expect p .pending)
  | .nack =>
    if s.n.active p then
      (s.say "verdict-sent" [.num s.n.joinId, .num p, .word "nack"]).emit
        (.send (some p) (.ack s.n.joinId false))
    else s.map (·.expect p .pending)
  | _ => s

/-- How a synchronization ended: well; refused, as the CIB sent was older than one it met; or
otherwise not.

upstream: daemons/controld/controld_join_dc.c:finalize_sync_callback @ Pacemaker-2.1.11 (`rc`) -/
inductive SyncEnd where
  | ok | old | failed
  deriving BEq, Hashable, Repr, DecidableEq

/-- A synchronization from node `from_` ended.

upstream: daemons/controld/controld_join_dc.c:finalize_sync_callback @ Pacemaker-2.1.11 (and
`record_failed_sync_node`) -/
def finishSync (from_ : NodeId) (result : SyncEnd) (s : Step) : Step :=
  if result ≠ .ok then
    (s.say "sync-failed" [.num s.n.joinId, .num from_,
      .word (if result = .old then "old" else "failed")]).map fun n =>
      let n := if result = .failed then
        { n with failedSyncs := Election.insertVoter from_ n.failedSyncs } else n
      n.raiseError .electionDc
  else if !s.n.dc then s.say "sync-no-dc" [.num s.n.joinId]
  else if s.n.state ≠ .finalizeJoin then
    s.say "sync-late" [.num s.n.joinId, .word (stateName s.n.state)]
  else
    let (n, done) := { s.n with haveCib := true }.checkJoin s.n.state
    let s := { s with n }
    if done then s else
      s.n.ids.foldl finalizeFor (s.say "sync-notifies" [.num s.n.joinId, .num s.n.finalizable])

/-- Take a confirmation: the node is a member, and the CIB gets its record of resources: what the node
knew as it confirmed, or, of the DC itself, what it knows now.

upstream: daemons/controld/controld_join_dc.c:do_dc_join_ack @ Pacemaker-2.1.11 -/
def doTakeConfirmation (src : NodeId) (round : Nat) (held : Option Done) (s : Step) : Step :=
  if s.n.phase src ≠ .finalized then s.say "confirm-early" [.num round, .num src]
  else if round ≠ s.n.joinId then
    (s.say "confirm-other-round" [.num round, .num src]).map (·.setPhase src .nack)
  else
    let s := ((s.say "confirm-taken" [.num round, .num src]).map fun n =>
      { n.setPhase src .confirmed with records := n.records + 1 }).emit (.record src)
    match s.n.te with
    | none => s
    | some e => s.emit (.replaced src (if src = s.n.self then e.held else held))

/-- Tell the CIB about the quorum, and who the DC is, if the quorum changed or `force`.

upstream: daemons/controld/controld_membership.c:crm_update_quorum @ Pacemaker-2.1.11 -/
def updateQuorum (quorum force : Bool) (s : Step) : Step :=
  let writes := s.n.dc && (s.n.quorum != quorum || force)
  let s := s.map (·.log (if writes then
    [{ kind := "quorum-written", args := [.word (if quorum then "true" else "false")] }] else []))
  let s := s.map ({ · with quorum })
  if writes then s.emit .writeDc else s

/-- Connect to the executor anew: what the controller knew of the resource on its node is lost, and the
clients that wait are never told. That it reports the operations first that it still counts as under way, as
failed, is left out: the transition is to stop anyway, and their results still come.

upstream: daemons/controld/controld_execd.c:do_lrm_control @ Pacemaker-2.1.11 (and
daemons/controld/controld_execd_state.c:lrm_state_reset_tables) -/
def doReconnect (s : Step) : Step :=
  s.map fun n => { n with te := n.te.map ({ · with held := none, waits := false }) }

/-! ## The state machine -/

/-- Do one action, with the message that came with the input. Returns whether the state machine
stops there.

upstream: daemons/controld/controld_fsa.c:s_crmd_fsa_actions @ Pacemaker-2.1.11 (one turn of its
loop) -/
def act (r : Reading) (data : Option (NodeId × Msg)) (s : Step) : Act → Step × Bool
  | .integrationStop => (s.map ({ · with integrationTimer := false }), false)
  | .integrationStart => (s.map ({ · with integrationTimer := true }), false)
  | .finalizationStop => (s.map ({ · with finalizationTimer := false }), false)
  | .finalizationStart => (s.map ({ · with finalizationTimer := true }), false)
  | .count => match data with
    | some (src, .election m) => (doCount r src m s, false)
    | _ => (s, false)
  | .check => (doCheck s, false)
  | .halt => doHalt s
  | .reconnect => (doReconnect s, false)
  | .start => (s, s.n.state = .starting)
  | .started => (if s.n.state ≠ .starting then s else
      s.map fun n => { n.say "controller-started" with starting := false }.raise .pending, false)
  | .cancel =>
    let args := [Arg.word (if s.n.graph = .running then "active" else "inactive")]
    doHalt (s.map (·.log (if s.n.dc then [{ kind := "te-cancels", args }] else []))) true
  | .table a => match a with
    | .dcTimerStop => (s.map ({ · with dcTimer := false }), false)
    | .recover => ((s.say "recovers").map (·.push { input := .terminate }), false)
    | .answerVerdict => match data with
      | some (src, .ack round accepts) => (doAnswerVerdict src round accepts s, false)
      | _ => (s, false)
    | .answerOffer => match data with
      | some (src, .offer round) => (doAnswerOffer src round s, false)
      | _ => (s, false)
    | .vote | .voteLate => (doVote r s, false)
    | .query => (doQuery s, false)
    | .dcTimerStart => (doDcTimerStart s, false)
    | .takeOver => (doTakeOver (cleanUp s), false)
    | .release => ((s.say "dc-release").map ({ · with dc := false }), false)
    | .released => (doReleased s, false)
    | .recordDc => (updateQuorum s.n.quorum true (s.say "dc-recorded"), false)
    | .offerAll => (doOfferAll s, false)
    | .offerOne => (doOfferOne (data.map (·.1)) s, false)
    | .takeRequest => match data with
      | some (src, .request round version feature schemaKnown) =>
        (doTakeRequest src round version feature schemaKnown s, false)
      | _ => (s, false)
    | .takeConfirmation => match data with
      | some (src, .confirm round held) => (doTakeConfirmation src round held s, false)
      | some (src, .ack ..) => (s.say "confirm-ignored" [.num src], false)
      | _ => (s, false)
    | .finalize => doFinalize s
    | .announce => (doAnnounce s, false)

/-- What a change of the state from `last` does besides the actions of the table.

upstream: daemons/controld/controld_fsa.c:do_state_transition @ Pacemaker-2.1.11 -/
def Node.enter (n : Node) (last : State) : Node :=
  let next := n.state
  let n := n.say "fsa-transition" [.word (stateName last), .word (stateName next)]
  let n := if next ≠ .election && last ≠ .releaseDc then
    { n with election := Election.timeoutStop n.election } else n
  let n := if last = .finalizeJoin && next = .policyEngine then
    (n.writeNodes .joined).writeStates (n.allStates true) else n
  let n := n.want (if next = .integration then .integrationStart else .integrationStop)
  let n := n.want (if next = .finalizeJoin then .finalizationStart else .finalizationStop)
  let n := if next ≠ .pending then n.want (.table .dcTimerStop) else n
  let n := match next with
    | .pending => { n.forgetDc with primary := false }
    | .election => n.forgetDc
    | .policyEngine => n.checkCounts
    | .notDc => n.onFencing ({ · with cleanup := [] })
    | .finalizeJoin =>
      n.log [if n.phaseCount .welcomed > 0
        then { kind := "some-silent", args := [.num (n.phaseCount .welcomed)] }
        else { kind := "all-answered", args := [.num (n.phaseCount .integrated)] }]
    | _ => n
  if next = .recovery then n.want (.table .recover)
  else if next ≠ .pending then n.unwant (.table .recover)
  else n

/-- The actions of an input that have a transition stop, or the controller connect to the executor anew,
which the table of the design properties leaves out. One more row has one: `dcTimeout` in
`transitionEngine`, where that timer does not run.

upstream: daemons/controld/controld_matrix.c:fsa_actions @ Pacemaker-2.1.11 (`A_TE_HALT`,
`A_TE_CANCEL`, `O_LRM_RECONNECT`, for the rows that are modelled) -/
def haltActs (last : State) : Input → List Act
  | .nodeJoin => if last = .idle || last = .transitionEngine then [.halt] else []
  | .joinResult =>
    if last = .idle || last = .policyEngine || last = .transitionEngine then [.halt] else []
  | .finalized => if last = .finalizeJoin then [.cancel] else []
  | .fail => if last = .transitionEngine then [.reconnect, .cancel]
    else if last = .policyEngine then [.cancel] else []
  | _ => []

/-- Take an entry of the queue: its actions, the state that its input leads to, and the actions for
that.

upstream: daemons/controld/controld_fsa.c:s_crmd_fsa @ Pacemaker-2.1.11 (one turn of its loop, up to
the actions) -/
def Node.take (n : Node) (e : Entry) : Node :=
  let n := e.acts.foldl Node.want n
  match e.input with
  | .none => n
  | .terminate =>
    { n.say "fsa-transition" [.word (stateName n.state), .word (stateName .terminate)] with
      state := .terminate, exited := true, queue := [], acts := [] }
  | .calculate =>
    if n.state = .idle || n.state = .transitionEngine then
      { n with state := .policyEngine }.enter n.state
    else n
  | .scheduled =>
    if n.state = .policyEngine && n.dc then
      -- A transition that still runs is aborted instead, and the scheduler asked again later.
      ({ n with state := .transitionEngine, graph := .running }.enter n.state).log
        (if n.graph = Graph.running then [] else [{ kind := "te-runs" }])
    else n
  | .complete => if n.state = .transitionEngine then { n with state := .idle }.enter n.state else n
  | .input i =>
    let last := n.state
    let n := n.say "fsa-input" [.word (inputName i), .word (stateName last)]
    let (next, acts) := designTable last i
    let n := (acts.map Act.table ++ haltActs last i).foldl Node.want { n with state := next }
    if next = last then n else n.enter last

/-- Keep the action `a`, at which the state machine stops, and those left: in an entry with the
message that they came with, or as they are if there was none, or if the action is the end of the
start, which does not keep it (`crmd_fsa_stall(TRUE)` in `do_started`).

upstream: daemons/controld/controld_messages.c:register_fsa_input_adv @ Pacemaker-2.1.11
(`I_WAIT_FOR_EVENT`) -/
def Node.keep (n : Node) (a : Act) (data : Option (NodeId × Msg)) : Node :=
  match if a = .start then none else data with
  | none => n.want a
  | some _ =>
    { n with queue := n.queue ++ [{ input := .none, data, acts := addAct a n.acts }], acts := [] }

/-- The state machine begins: it takes the first entry of the queue, which joins the actions that
were left, if there are any, and whose message is the one that they get. With no entry, it goes on
with those actions.

upstream: daemons/controld/controld_fsa.c:s_crmd_fsa @ Pacemaker-2.1.11 (its beginning) -/
def Node.begin (n : Node) : Option (NodeId × Msg) × Node :=
  let n := { n with woken := false }
  match n.queue with
  | [] => (none, n)
  | e :: queue => (e.data, { n with queue }.take e)

/-- Run the state machine, at most `fuel` turns: do the actions left with the message `data` of the
last entry, and then take the next one, until none is left or it stops. After a stop it begins anew
if it was asked to run since it began (`Node.woken`).

upstream: daemons/controld/controld_fsa.c:s_crmd_fsa @ Pacemaker-2.1.11 (with
`s_crmd_fsa_actions`, and lib/common/mainloop.c:crm_trigger_dispatch) -/
def run (r : Reading) : Nat → Option (NodeId × Msg) → Step → Step
  | 0, _, s => s.emit .outOfFuel
  | fuel + 1, data, s =>
    match s.n.acts with
    | a :: rest =>
      let (s, stops) := act r data (s.map ({ · with acts := rest })) a
      if !stops then run r fuel data s
      else
        let s := s.map (·.keep a data)
        if s.n.woken then run r fuel s.n.begin.1 (s.map fun n => n.begin.2) else s
    | [] => match s.n.queue with
      | [] => s
      | e :: queue => run r fuel e.data (s.map fun n => { n with queue }.take e)

/-- The turns that a step may take. More than any needs, as far as we know: a step that runs out
says so (`Effect.outOfFuel`).

upstream: none (the bound of the model's loop) -/
def fuel : Nat := 1000

/-- Take a node through one event: `f` is what the event itself does, and then the state machine
runs, if that asked for it. One that is gone does nothing.

With `Node.deferred`, only what the event does; the state machine runs in a step of its own
(`resume`).

upstream: daemons/controld/controld_fsa.c:controld_trigger_fsa_as @ Pacemaker-2.1.11 -/
def step (r : Reading) (n : Node) (f : Step → Step) : Step :=
  if n.exited then { n }
  else
    let s := f { n }
    if !s.n.woken || n.deferred then s
    else (run r fuel s.n.begin.1 (s.map fun n => n.begin.2)).map ({ · with woken := false })

/-- The state machine runs after it was asked to, where that is a step of its own
(`Node.deferred`).

upstream: lib/common/mainloop.c:crm_trigger_dispatch @ Pacemaker-2.1.11 -/
def resume (r : Reading) (n : Node) : Step :=
  if n.exited || !n.woken then { n }
  else (run r fuel n.begin.1 { n := n.begin.2 }).map ({ · with woken := false })

/-! ## The events -/

/-- What a message does before the state machine runs: a DC that hears of another DC calls for an
election, and nodes drop what is for the DC only.

upstream: daemons/controld/controld_callbacks.c:crmd_ha_msg_filter @ Pacemaker-2.1.11 (and
controld_messages.c:handle_request) -/
def receive (src : NodeId) (m : Msg) (n : Node) : Node :=
  if n.dc && m.fromDc && src != n.self then
    let n := n.say "other-dc" [.num src, .word m.op]
    if n.state ≠ .election then n.raiseError .election none (some (src, m)) else n.wake
  else if !n.dc && m.toDc then n
  else
    let n := n.wake
    match m with
    | .election _ =>
      let n := n.push { input := .none, data := some (src, m), acts := [.count, .check] }
      if n.state = .halt then n.raise .election (some (src, m)) else n
    | .announce => n.raise .nodeJoin (some (src, m))
    | .offer _ => n.raise .joinOffer (some (src, m))
    | .request .. => n.raise .joinRequest (some (src, m))
    | .ack .. | .confirm .. => n.raise .joinResult (some (src, m))
    | .forget p => n.forgetNode p
    | .noop _ | .order _ | .result _ => n

/-- A node left the membership or the process group: its vote and the failure to get its CIB are
forgotten, and the last loss too if it was the DC.

upstream: daemons/controld/controld_election.c:controld_remove_voter @ Pacemaker-2.1.11 (and
controld_join_dc.c:controld_remove_failed_sync_node) -/
def Node.removeVoter (n : Node) (p : NodeId) : Node :=
  let e := Election.remove n.election p
  { n with failedSyncs := n.failedSyncs.filter (· != p),
           election := if n.dcName = some p then Election.clearDampening e else e }

/-- What the DC does as a node appeared, or left. One that it is having fenced keeps its phase until
the fencing is done, or the node leaves the membership (`Node.reap`).

upstream: daemons/controld/controld_callbacks.c:peer_update_callback @ Pacemaker-2.1.11 (its end,
`if (AM_I_DC)`) -/
def Node.dcSees (n : Node) (p : NodeId) (appeared : Bool) : Node :=
  if !n.dc then n
  else if appeared then (if n.active p then n.raiseFirst .nodeJoin else n)
  else if n.expectedDown.contains p then n
  else
    let n := n.setPhase p .none
    ((n.checkJoin n.state).1.abort).loseActions p

/-- The DC writes whether the controller of node `p` is there, after something of it changed.

upstream: daemons/controld/controld_callbacks.c:peer_update_callback @ Pacemaker-2.1.11 (`node_update_peer`) -/
def Node.stateSeen (n : Node) (p : NodeId) : Node :=
  n.writeStates (if !n.dc then [] else
    [{ node := p, online := some ((n.peers[p]?.map Peer.online).getD false) }])

/-- The controller of node `p` joined the process group or left it.

upstream: daemons/controld/controld_callbacks.c:peer_update_callback @ Pacemaker-2.1.11
(`crm_status_processes`) -/
def Node.processChanged (n : Node) (p : NodeId) (online : Bool) : Node :=
  if (n.peers[p]?.map Peer.online) ∈ [none, some online] then n
  else
    let n := n.say "controller-peer" [.num p, .word (if online then "now" else "no longer")]
    let n := n.setPeer p ({ · with known := true, online })
    let n := if online then n else n.removeVoter p
    if n.state = .stopping then n
    else
      let n := if !online && p == n.self then n.raise .error
        else if n.dcName = some p && !n.active p then
          (n.say "dc-died" [.num p]).raise .election
        else n
      ((n.dcSees p online).stateSeen p).wake

/-- Corosync's membership has node `p` now, or no longer.

upstream: daemons/controld/controld_callbacks.c:peer_update_callback @ Pacemaker-2.1.11
(`crm_status_nstate`) -/
def Node.memberChanged (n : Node) (p : NodeId) (member : Bool) : Node :=
  if (n.peers[p]?.map Peer.member) ∈ [none, some member] then n
  else
    let n := n.say "controller-node" [.num p, .word (if member then "member" else "lost")]
    let n := n.setPeer p ({ · with known := true, member })
    let n := if member then n.onFencing fun f => { f with cleanup := f.cleanup.filter (· ≠ p) } else n.removeVoter p
    ((n.dcSees p member).stateSeen p).wake

/-- Look at node `p` after a change of the membership.

upstream: daemons/controld/controld_membership.c:reap_dead_nodes @ Pacemaker-2.1.11 -/
def Node.reap (n : Node) (p : NodeId) : Node :=
  if n.active p || !(n.peers[p]?.map Peer.known).getD false then n
  else
    let n := n.setPhase p .none
    let n := if p == n.self then n.raise .error
      else if !n.dc && n.dcName = some p then (n.say "dc-left" [.num p]).raise .election
      else n
    (if n.state = .integration || n.state = .finalizeJoin then (n.checkJoin n.state).1 else n).loseActions p

/-- A message of node `src` is delivered. A node that sends is in the process group.

upstream: daemons/controld/controld_corosync.c:crmd_cs_dispatch @ Pacemaker-2.1.11 -/
def deliver (r : Reading) (src : NodeId) (m : Msg) (n : Node) : Step :=
  step r n (·.map fun n => receive src m (n.processChanged src true))

/-- The process group changed: these nodes joined it, and these left.

upstream: daemons/controld/controld_corosync.c:cpg_membership_callback @ Pacemaker-2.1.11 (with
lib/cluster/cpg.c:pcmk__cpg_confchg_cb) -/
def groupChanged (r : Reading) (left joined : List NodeId) (n : Node) : Step :=
  step r n (·.map fun n =>
    joined.foldl (·.processChanged · true) (left.foldl (·.processChanged · false) n))

/-- Corosync's membership changed: it is number `seq` now, with these nodes, and with quorum or not.

upstream: daemons/controld/controld_corosync.c:crmd_quorum_callback @ Pacemaker-2.1.11 (with
lib/cluster/corosync.c:quorum_notification_cb and controld_membership.c:post_cache_update) -/
def membershipChanged (r : Reading) (seq : Nat) (members : List NodeId) (quorum : Bool) (n : Node) :
    Step :=
  step r n fun s =>
    let s := s.map fun n => members.foldl (·.memberChanged · true) n
    let s := s.map fun n =>
      (n.ids.filter (!members.contains ·)).foldl (·.memberChanged · false) n
    let s := updateQuorum quorum false s
    let s := s.map fun n => { n.say "membership-changed" with peerSeq := seq }
    let s := s.map fun n =>
      let n := (n.ids.foldl Node.reap n).writeNodes .membership
      (n.writeStates (if n.dc then n.allStates false else [])).want .check |>.wake
    s.emit (.send none (.noop s.n.dc))

/-- The timers of a controller; `action`: that for the result of an action of the transition.

upstream: daemons/controld/controld_timers.c:controld_init_fsa_timers @ Pacemaker-2.1.11 (and the
timer of the election) -/
inductive Timer where
  | dc | integration | finalization | election
  | action (i : Nat)
  deriving BEq, Hashable, Repr, DecidableEq

/-- Whether a timer runs.

upstream: none (access to the timers) -/
def Node.runs (n : Node) : Timer → Bool
  | .dc => n.dcTimer
  | .integration => n.integrationTimer
  | .finalization => n.finalizationTimer
  | .election => n.election.timer
  | .action i => n.graph = .running &&
    ((n.te.bind (·.actions[i]?)).any fun a => a.ordered && !a.confirmed && !a.givenUp && !a.fence)

/-- What a timer does that runs out, before the state machine runs.

upstream: daemons/controld/controld_timers.c:crm_timer_popped @ Pacemaker-2.1.11 (and
lib/cluster/election.c:election_timer_cb) -/
def Node.popped (n : Node) : Timer → Node
  | .dc => { n.say "timer-popped" [.word "dc"] with dcTimer := false }.raise .dcTimeout
  | .integration =>
    let n := { n.say "timer-popped" [.word "integration"] with integrationTimer := false }
    if n.phaseCount .welcomed = 0 then n.raiseError .election else n.raiseFirst .integrated
  | .finalization =>
    let n := { n.say "timer-popped" [.word "finalization"] with finalizationTimer := false }
    if n.state = .finalizeJoin then n.raise .election else n
  | .election =>
    { n.say "election-timed-out" with election := Election.complete n.election }.raise .electionDc
  | .action _ => n

/-- A timer ran out, if it was running.

upstream: daemons/controld/controld_timers.c:crm_timer_popped @ Pacemaker-2.1.11 (and
lib/cluster/election.c:election_timer_cb) -/
def timer (r : Reading) (t : Timer) (n : Node) : Step :=
  if !n.runs t then { n } else step r n (·.map fun n => (n.popped t).wake)

/-- The CIB manager told the version of the CIB.

upstream: daemons/controld/controld_join_client.c:join_query_callback @ Pacemaker-2.1.11 -/
def queryDone (r : Reading) (version : Cib.Version) (schemaKnown : Bool) (n : Node) : Step :=
  step r n (answerQuery version schemaKnown)

/-- The synchronization number `i` of those that have not ended did.

upstream: daemons/controld/controld_join_dc.c:finalize_sync_callback @ Pacemaker-2.1.11 -/
def syncDone (r : Reading) (i : Nat) (result : SyncEnd) (n : Node) : Step :=
  match n.syncs[i]? with
  | some from_ => step r { n with syncs := n.syncs.eraseIdx i } (finishSync from_ result)
  | none => { n }

/-- An update of the record of a node that joined ended, well (`ok`) or not.

upstream: daemons/controld/controld_join_dc.c:join_node_state_commit_callback @ Pacemaker-2.1.11 -/
def recordDone (r : Reading) (ok : Bool) (n : Node) : Step :=
  if n.records = 0 then { n } else step r { n with records := n.records - 1 } (·.map fun n =>
    let n := (if ok then n else n.raiseError .error).say "confirm-recorded" [.num n.joinId]
    (n.checkJoin n.state).1)

/-- The controller has all that it needs to start: it is connected, and knows the membership. Where
the state machine runs in a step of its own, it tried before, and waits (`Act.start`).

upstream: daemons/controld/controld_control.c:do_started @ Pacemaker-2.1.11 -/
def started (r : Reading) (n : Node) : Step :=
  if n.exited || n.state ≠ .starting then { n } else
    let go (l : List Act) := l.map fun a => if a = .start then .started else a
    let n := { n with acts := go n.acts, queue := n.queue.map fun (e : Entry) => { e with acts := go e.acts } }
    let n := if n.deferred then n else n.want .started
    (run r fuel n.begin.1 { n := n.begin.2 }).map ({ · with woken := false })

/-- The scheduler answered the DC, and a transition runs: a new one, or that which still does,
which is aborted then. (One with nothing to do ends at once.)

upstream: daemons/controld/controld_transition.c:do_te_invoke @ Pacemaker-2.1.11 (`A_TE_INVOKE`, by
`I_PE_SUCCESS`) -/
def graphStarts (n : Node) : Node :=
  if !n.exited && n.dc && n.state = .policyEngine then
    { n with state := .transitionEngine, graph := .running }
  else n

/-- The scheduler answered the DC, where the state machine runs in a step of its own: the input that
starts the transition is queued.

upstream: daemons/controld/controld_schedulerd.c:handle_reply @ Pacemaker-2.1.11 -/
def answered (r : Reading) (n : Node) : Step := step r n (·.map (·.push { input := .scheduled }))

/-- The transition ended, and the scheduler is to run again (`again`), as it was aborted, or not.
The state machine runs in any case, so what waited for this goes on.

upstream: daemons/controld/controld_te_actions.c:notify_crmd @ Pacemaker-2.1.11 -/
def graphEnds (r : Reading) (again : Bool) (n : Node) : Step :=
  if n.graph ≠ .running then { n }
  else step r n (·.map fun n =>
    let n := { n.say "te-complete" with graph := .done }.wake
    if n.deferred then n.push { input := if again then .calculate else .complete }
    else if n.state ≠ .transitionEngine then n
    else if again then n.push { input := .calculate }
    else { n with state := .idle })

/-- Something that is not modelled has the scheduler of a DC run again, while no transition runs.

upstream: daemons/controld/controld_te_utils.c:abort_transition_graph @ Pacemaker-2.1.11
(`I_PE_CALC`; also that of the timers) -/
def recalculate (r : Reading) (n : Node) : Step :=
  if !n.dc || n.graph ≠ .done then { n } else step r n (·.map (·.push { input := .calculate }))

/-- A client that is not trusted to keep the join intact changed the nodes or the status in the CIB:
the DC calls for an election.

upstream: daemons/controld/controld_cib.c:do_cib_updated @ Pacemaker-2.1.11 -/
def edited (r : Reading) (n : Node) : Step :=
  if !n.dc then { n } else step r n (·.map fun n => (n.say "cib-edited").raise .election)

end PcmkVerif.Model.Controld
