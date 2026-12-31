-- SPDX-License-Identifier: GPL-2.0-or-later
-- Tests of the model of one controller (PcmkVerif.Model.Controld): its functions, and runs of one
-- controller replayed event by event (a node that starts alone and becomes the DC, a member that
-- joins another DC, a join that waits for a transition), run by
-- tests/scripts/test_controld_model_lean.py with `lake env lean`: every `#guard` must hold.
import PcmkVerif.Model.Controld

open PcmkVerif.Model
open PcmkVerif.Model.Controld
open PcmkVerif.Model.Controld.Design (State Input Action Phase)

def r0 : Election.Reading := {}
def v (e : Int) : Cib.Version := { adminEpoch := 0, epoch := e, numUpdates := 0 }
def fs : Nat := featureSet

/-- The nodes `ps` of three are active members, in the phases given. -/
def peers (ps : List Phase) : List Peer :=
  ps.map fun j => { known := true, member := true, online := true, join := j }

/-! ## Functions -/

#guard featureCompatible 3019006 3019006
#guard featureCompatible 3018000 3019006
#guard !featureCompatible 3019006 3018000
#guard !featureCompatible 3019006 4019006
-- The patch level does not count.
#guard featureCompatible 3019006 3019000

-- The actions are kept in the order of the state machine, once each.
#guard [Act.table .announce, .check, .table .dcTimerStop, .check, .table .voteLate].foldl
  (fun l a => addAct a l) [] == [.table .dcTimerStop, .check, .table .voteLate, .table .announce]

-- A node goes one phase forward or back to the beginning.
#guard nextPhase .none .welcomed == .welcomed
#guard nextPhase .none .integrated == .none
#guard nextPhase .confirmed .none == .none
#guard nextPhase .integrated .nack == .nack
#guard nextPhase .nack .welcomed == .nack
#guard nextPhase .confirmed .integrated == .confirmed

-- An input may be appended or go first; an error saves the actions left behind it.
#guard (({ self := 0 : Node }.raise .pending).raiseFirst .election).queue.map (·.input) ==
  [.input .election, .input .pending]
#guard ({ self := 0, acts := [.check], queue := [{ input := .input .pending }] : Node }.raiseError
  .error).queue == [{ input := .input .error }, { input := .none, acts := [.check] },
    { input := .input .pending }]

/-! ## The DC and other nodes -/

/-- A member, node 0 of two, whose DC is node 1. -/
def member : Node :=
  { self := 0, state := .notDc, starting := false, dcName := some 1, peerSeq := 1, quorum := true,
    peers := peers [.none, .none] }

/-- The DC, node 0 of two, at rest. -/
def dc : Node :=
  { self := 0, state := .idle, starting := false, dc := true, haveCib := true, dcName := some 0,
    primary := true, quorum := true, graph := .done, peers := peers [.confirmed, .confirmed],
    joinId := 1, membershipId := 1, peerSeq := 1, highestSeq := 1, best := some (0, v 1) }

-- What is for the DC reaches no other node.
#guard deliver r0 1 .announce member == { n := member }
#guard deliver r0 1 (.request 1 (v 1) fs true) member == { n := member }
-- Another DC makes a DC call for an election, and vote; it still is the DC until it wins or loses.
#guard (deliver r0 1 (.noop true) dc).n.state == .election
#guard (deliver r0 1 (.noop true) dc).out == [.send none (.election (.vote 1 fs 0))]
#guard (deliver r0 1 (.noop true) dc).n.dc
#guard deliver r0 1 (.noop false) dc == { n := dc }
-- A verdict that a member did not wait for has it say that it is there, not ask for a DC.
#guard ((deliver r0 1 (.ack 3 true) member).n.notes.map (·.kind)) ==
  ["fsa-input", "fsa-transition", "dc-unset", "announces"]
#guard deliver r0 0 (.noop true) dc == { n := dc }

-- A member that gets an offer first forgets its DC (it is `pending` then), so it takes that of any
-- node; one that is `pending` and took another node for the DC refuses, and asks for a DC again.
#guard (deliver r0 0 (.offer 5) member).n.dcName == some 0
#guard (deliver r0 0 (.offer 5) { member with state := .pending }).out == [.send none .announce]
#guard (deliver r0 0 (.offer 5) { member with state := .pending }).n.dcName == none
#guard (deliver r0 0 (.offer 5) { member with state := .pending }).n.dcTimer
-- An offer of its DC has it ask for the version of its CIB; a newer offer replaces the older.
#guard (deliver r0 1 (.offer 5) member).out == [.queryCib]
#guard (deliver r0 1 (.offer 6) (deliver r0 1 (.offer 5) member).n).n.query == some 6
#guard (queryDone r0 (v 3) true (deliver r0 1 (.offer 6) member).n).out ==
  [.send (some 1) (.request 6 (v 3) fs true)]
-- When the DC was forgotten meanwhile, there is no request.
#guard (queryDone r0 (v 3) true { member with query := some 6, dcName := none }).out == []

-- An acceptance is confirmed, a rejection ends the controller, and it is not started again.
#guard (deliver r0 1 (.ack 5 true) { member with state := .pending }).out ==
  [.send (some 1) (.confirm 5 none)]
#guard (deliver r0 1 (.ack 5 true) { member with state := .pending }).n.state == .notDc
#guard (deliver r0 1 (.ack 5 false) { member with state := .pending }).n.exited
#guard (deliver r0 1 (.ack 5 false) { member with state := .pending }).n.staysDown
-- A member does not look at a verdict: it asks for a DC.
#guard (deliver r0 1 (.ack 5 false) member).out == [.send none .announce]

-- A vote of a node that is preferred: a member forgets the DC and waits, a DC gives up its role.
#guard (deliver r0 1 (.election (.vote 4 fs 9)) member).n.state == .pending
#guard (deliver r0 1 (.election (.vote 4 fs 9)) member).n.dcName == none
#guard (deliver r0 1 (.election (.vote 4 fs 9)) member).out ==
  [.send (some 1) (.election (.noVote 1 4))]
#guard (deliver r0 1 (.election (.vote 4 fs 9)) member).n.dcTimer
#guard (deliver r0 1 (.election (.vote 4 fs 9)) dc).n.state == .pending
#guard !(deliver r0 1 (.election (.vote 4 fs 9)) dc).n.dc
#guard !(deliver r0 1 (.election (.vote 4 fs 9)) dc).n.primary
-- A vote of one that is not: the node votes itself.
#guard (deliver r0 1 (.election (.vote 4 fs 0)) member).n.state == .election
#guard (deliver r0 1 (.election (.vote 4 fs 0)) member).out ==
  [.send none (.election (.vote 1 fs 0))]

-- The DC left: an election, whichever of the two sources tells first; a member that left: none.
#guard (groupChanged r0 [1] [] member).n.state == .election
#guard (membershipChanged r0 2 [0] true member).n.state == .election
#guard (groupChanged r0 [1] [] { member with dcName := some 0 }).n.state == .notDc
-- A node leaves: the DC does not start a new round by the membership alone, whose number it learns
-- after the loss, but it goes through the join again when it hears of the process group after it
-- (without an offer, as the others have joined). Upstream the loss of a member also has the
-- scheduler run again, which the model leaves to `recalculate`.
#guard (membershipChanged r0 2 [0] true dc).n.state == .idle
#guard (membershipChanged r0 2 [0] true dc).out == [.send none (.noop true)]
#guard (membershipChanged r0 2 [0] false dc).out == [.writeDc, .send none (.noop true)]
#guard (groupChanged r0 [1] [] (membershipChanged r0 2 [0] true dc).n).n.state == .policyEngine
#guard (groupChanged r0 [1] [] (membershipChanged r0 2 [0] true dc).n).out == [.writeDc]
#guard (membershipChanged r0 2 [0] true (groupChanged r0 [1] [] dc).n).n.state == .idle
-- A node appears: the DC offers to it, in the round that there is.
#guard (groupChanged r0 [] [1] { dc with peers := peers [.confirmed] ++
  [{ known := true, member := true }] }).out == [.send (some 1) (.offer 1)]
-- A node that the controller never met does not make it look at the join, one that it knows does.
def round : Node := { dc with state := .integration, peerSeq := 2 }
#guard Node.reap { round with peers := peers [.welcomed] ++ [{}] } 1 ==
  { round with peers := peers [.welcomed] ++ [{}] }
#guard (Node.reap { round with peers := peers [.welcomed] ++ [{ known := true }] } 1).queue ==
  [{ input := .input .nodeJoin }]

-- The check of the join reports a new membership once.
def moved : Node := (Node.checkJoin { dc with peerSeq := 2 } .idle).1
#guard moved.queue == [{ input := .input .nodeJoin }]
#guard (moved.checkJoin .idle).1.queue == moved.queue
-- As a vote has a node start an election, the votes of the one before are forgotten.
#guard (doCount r0 1 (.vote 4 fs 0) { n := { member with election :=
  { state := .inProgress, voted := some [1] } } }).n.election.voted == none

-- A node that leaves while it was to vote: the election is won. If it was the DC, the last loss is
-- forgotten, and a failed synchronization in any case.
def voting : Node :=
  { member with state := .election, election := { state := .inProgress, voted := some [0, 1] } }
#guard (membershipChanged r0 2 [0] true { voting with dcName := none }).n.dc
#guard !(membershipChanged r0 2 [0, 1] true
  { voting with dcName := none, election := { state := .inProgress, voted := some [0] } }).n.dc
#guard ({ voting with failedSyncs := [0, 1] }.removeVoter 1).election.voted == some [0]
#guard ({ voting with failedSyncs := [0, 1] }.removeVoter 1).failedSyncs == [0]
#guard !({ member with election := { lossSet := true } }.removeVoter 1).election.lossSet
#guard ({ member with dcName := none, election := { lossSet := true } }.removeVoter 1
  ).election.lossSet
-- A new round forgets the best offer and whether the CIBs were synchronized.
#guard dc.newRound.best == none && !dc.newRound.haveCib
#guard dc.newRound.peers == peers [.none, .none]

/-! ## A node that starts alone -/

/-- The nodes `s` after each event, and what they did. -/
def replay (n : Node) (es : List (Node → Step)) : List Step :=
  es.foldl (fun l e => l ++ [e ((l.getLast?.map (·.n)).getD n)]) []

def alone : List Step :=
  replay { self := 0, peers := [{}, {}] }
    [groupChanged r0 [] [0], membershipChanged r0 1 [0] true, started r0, timer r0 .dc,
      deliver r0 0 (.election (.vote 1 fs 0)), deliver r0 0 (.offer 1), queryDone r0 (v 1) true,
      deliver r0 0 (.request 1 (v 1) fs true), syncDone r0 0 .ok, deliver r0 0 (.ack 1 true),
      deliver r0 0 (.confirm 1 none), recordDone r0 true]

#guard alone.map (·.n.state) == [.starting, .starting, .pending, .election, .integration,
  .integration, .integration, .finalizeJoin, .finalizeJoin, .finalizeJoin, .finalizeJoin,
  .policyEngine]
#guard alone.map (·.out) == [[], [.send none (.noop false)], [.send none .announce],
  [.send none (.election (.vote 1 fs 0))], [.send (some 0) (.offer 1)], [.queryCib],
  [.send (some 0) (.request 1 (v 1) fs true)], [.syncFrom 0], [.send (some 0) (.ack 1 true)],
  [.send (some 0) (.confirm 1 none)], [.record 0], [.writeDc]]
-- At the end it is the DC, with nothing left to do and no timer.
#guard (alone.getLast?.map fun s => (s.n.dc, s.n.primary, s.n.dcName, s.n.queue, s.n.acts,
  s.n.dcTimer || s.n.integrationTimer || s.n.finalizationTimer || s.n.election.timer)) ==
  some (true, true, some 0, [], [], false)

/-! ## A join while a transition runs -/

def busy : Node :=
  { dc with state := .finalizeJoin, graph := .running, joinId := 2, best := some (1, v 2),
            haveCib := false, peers := peers [.integrated, .welcomed] }

-- The last request is in, but the join is finalized only when the transition ends.
def held : Step := deliver r0 1 (.request 2 (v 2) fs true) { busy with state := .integration }
#guard held.n.state == .finalizeJoin
#guard held.out == []
#guard held.n.acts == [.table .finalize]
#guard (graphEnds r0 false held.n).out == [.syncFrom 1]
-- An event in between comes first, and does not lose the finalization.
#guard (graphEnds r0 false (deliver r0 1 (.noop false) held.n).n).out == [.syncFrom 1]

-- A vote that takes the role from the DC meanwhile is dealt with at once. The finalization is then
-- tried without a transition graph.
#guard (deliver r0 1 (.election (.vote 4 fs 9)) held.n).out ==
  [.send (some 1) (.election (.noVote 1 4)), .undefined]
#guard !(deliver r0 1 (.election (.vote 4 fs 9)) held.n).n.dc
#guard (deliver r0 1 (.election (.vote 4 fs 9)) held.n).n.exited
-- One that does not: the finalization is kept, with the vote as its message, and the state is that
-- of the election.
#guard (deliver r0 1 (.election (.vote 4 fs 0)) held.n).n.state == .election
#guard (deliver r0 1 (.election (.vote 4 fs 0)) held.n).n.queue ==
  [{ input := .none, data := some (1, .election (.vote 4 fs 0)), acts := [.table .finalize] }]

/-- A node announced itself to the DC while a transition runs. -/
def joined : Step :=
  deliver r0 1 .announce { dc with state := .transitionEngine, graph := .running,
                                   peers := peers [.confirmed, .none] }

-- The offers go out, but then the DC stops until the transition ends; what comes meanwhile waits
-- for the event after it, a request to join as well as a vote.
#guard joined.n.state == .integration
#guard joined.out == [.send (some 1) (.offer 1), .send (some 0) (.offer 1)]
#guard joined.n.queue == [{ input := .none, data := some (1, .announce), acts := [.halt] }]
def late : Step := deliver r0 1 (.request 1 (v 1) fs true) joined.n
#guard late.n.queue.map (·.input) == [.input .joinRequest, .none]
#guard (late.n.peers[1]?.map (·.join)) == some .welcomed
#guard ((deliver r0 1 (.noop false) late.n).n.peers[1]?.map (·.join)) == some .integrated
#guard ((graphEnds r0 true late.n).n.peers[1]?.map (·.join)) == some .integrated
#guard (graphEnds r0 true late.n).n.queue == []
#guard (deliver r0 1 (.election (.vote 4 fs 9)) joined.n).out == []
#guard (deliver r0 1 (.election (.vote 4 fs 9)) joined.n).n.dc
#guard !(graphEnds r0 false (deliver r0 1 (.election (.vote 4 fs 9)) joined.n).n).n.dc
-- An answer of the CIB manager does not have the state machine run: the request to join goes out,
-- and the vote waits on.
def asking : Step :=
  deliver r0 1 (.election (.vote 4 fs 9))
    (deliver r0 1 (.noop false) (deliver r0 0 (.offer 1) joined.n).n).n
#guard asking.n.query == some 1
#guard asking.n.queue.length == 2
#guard (queryDone r0 (v 1) true asking.n).out == [.send (some 0) (.request 1 (v 1) fs true)]
#guard (queryDone r0 (v 1) true asking.n).n.queue == asking.n.queue
#guard (queryDone r0 (v 1) true asking.n).n.dc
-- What a node that is not the DC drops does not either.
#guard (deliver r0 1 .announce { member with acts := [.table .query] }).out == []
#guard (deliver r0 1 (.noop false) { member with acts := [.table .query] }).out ==
  [.send none .announce]
-- An offer that is answered or refused does, and a timer, whatever it finds.
#guard (doAnswerOffer 1 5 { n := member }).n.woken
#guard (member.updateDc 0).1.woken
#guard !(member.updateDc 1).1.woken
#guard (timer r0 .finalization { member with finalizationTimer := true, acts := [.table .query] }
  ).out == [.send none .announce]
-- The end of a join has a transition stop, too.
#guard (recordDone r0 true { dc with state := .finalizeJoin, graph := .running, records := 1 }
  ).n.acts == [.cancel]
-- The end of the role is the end of the graph; the next DC role begins with one that is done.
#guard (deliver r0 1 (.election (.vote 4 fs 9)) { dc with graph := .running }).n.graph == .gone
#guard (alone.getLast?.map (·.n.graph)) == some .done

-- The end of a transition, and what has the scheduler run again.
#guard (graphEnds r0 false { dc with state := .transitionEngine, graph := .running }).n.state ==
  .idle
#guard (graphEnds r0 true { dc with state := .transitionEngine, graph := .running }).n.state ==
  .policyEngine
#guard (graphStarts { dc with state := .policyEngine }).graph == .running
#guard (recalculate r0 dc).n.state == .policyEngine
#guard recalculate r0 member == { n := member }
-- There the DC looks at who joined: with a new membership it makes offers to those who did not,
-- without one it does not.
#guard (recalculate r0 { dc with peers := peers [.confirmed, .none], peerSeq := 2 }).n.state ==
  .integration
#guard (recalculate r0 { dc with peers := peers [.confirmed, .none], peerSeq := 2 }).out ==
  [.send (some 1) (.offer 1)]
#guard (recalculate r0 { dc with peers := peers [.confirmed, .none] }).out == []
-- More nodes joined than are active: an election.
#guard (recalculate r0 { dc with peers := peers [.confirmed, .confirmed] ++
  [{ known := true, join := .confirmed }] }).n.state == .election

-- The verdicts: a node with a synchronization that failed is rejected, one that is too old for a
-- verdict gets none.
def asked : Node := { busy with state := .integration, graph := .done }
#guard (deliver r0 1 (.request 2 (v 2) fs true) { asked with failedSyncs := [1] }).n.peers[1]?.map
  (·.join) == some .nack
#guard (deliver r0 1 (.request 2 (v 2) 3016000 true) asked).n.peers[1]?.map (·.join) ==
  some .nackQuiet
#guard (syncDone r0 0 .ok { busy with graph := .done, syncs := [0],
                                      peers := peers [.integrated, .nackQuiet] }).out ==
  [.send (some 0) (.ack 2 true)]
#guard (syncDone r0 0 .ok { busy with graph := .done, syncs := [0],
                                      peers := peers [.integrated, .nack] }).out ==
  [.send (some 0) (.ack 2 true), .send (some 1) (.ack 2 false)]
-- The record of a node that joined could not be written.
#guard (recordDone r0 false { busy with graph := .done, records := 1 }).n.exited
#guard !(recordDone r0 true { busy with graph := .done, records := 1 }).n.exited

-- A synchronization that still runs is not forgotten as the next one is asked for.
#guard (doFinalize { n := { busy with graph := .done, syncs := [1], peers := peers [.integrated],
                                      best := none } }).1.n.syncs == [1, 0]

-- A synchronization that failed starts all over, and the node's CIB is not trusted again.
#guard (syncDone r0 0 .failed { busy with graph := .done, syncs := [1] }).n.failedSyncs == [1]
#guard (syncDone r0 0 .old { busy with graph := .done, syncs := [1] }).n.failedSyncs == []
#guard (syncDone r0 0 .old { busy with graph := .done, syncs := [1] }).n.joinId == 3

/-! ## Timers -/

def slow : Node :=
  { busy with state := .integration, graph := .done, integrationTimer := true }
#guard (timer r0 .integration slow).n.state == .finalizeJoin
-- When the time runs out and no offer is open any more, the DC calls for an election.
#guard (timer r0 .integration { slow with peers := peers [.none, .none] }).n.state == .election
#guard (timer r0 .finalization { busy with finalizationTimer := true }).n.state == .election
#guard timer r0 .finalization { dc with finalizationTimer := true } ==
  { n := dc.say "timer-popped" [.word "finalization"] }
#guard timer r0 .dc member == { n := member }

-- No step of these runs ran out of turns.
#guard alone.all fun s => !s.out.contains .outOfFuel

/-! ## Transitions -/

-- An offer to a node that asked for one aborts the transition; one to those that have none does not.
#guard ([some 1, none].map fun asked => (doOfferOne asked { n := { dc with
    state := .integration, graph := .running, te := some { uuid := 1 } } }).n.te.map
      fun e => (e.aborted, e.restart)) == [some (topPriority, true), some (0, false)]

def order_ (task : Design.Task) (graph action : Nat := 0) (node : Nat := 0) : Order :=
  ⟨task, node, ⟨1, graph, action⟩, ⟨1, 1⟩⟩
-- What a record tells: a pending start as being under way, a pending stop or check as nothing.
#guard ([.start, .stop, .other].map fun t => ({ last := some (order_ t, none) } : Record).status) ==
  [.starting, .unknown, .unknown]
#guard ({} : Record).status == .unknown
#guard ({ last := some (order_ .stop, some .stopped) } : Record).status == .stopped
-- A stop that failed is not cleared, by nothing that ends or begins after it.
#guard [some (order_ .stop 3, some .stopped), some (order_ .stop 3, none), some (order_ .stop 4, some .stopped),
    some (order_ .other 4, some .stopped), some (order_ .start 4, some .running)].all fun last =>
  ({ last, gaveUp := some (order_ .stop 3) } : Record).status == .stuck
-- Another failure is cleared by a start or a stop that ends in a later transition, not in its own, nor by one
-- that is under way; and by a check that finds nothing. One that finds the resource running clears that of a check.
#guard ({ last := some (order_ .start 3, some .running), gaveUp := some (order_ .start 3) } : Record).status == .failed
#guard ([(.stop, some .stopped), (.start, some .running), (.other, some .stopped), (.other, some .running),
    (.start, none), (.stop, none), (.other, none)].map fun (t, d) =>
  ({ last := some (order_ t 4, d), gaveUp := some (order_ .start 3) } : Record).status) ==
  [.stopped, .running, .stopped, .failed, .failed, .failed, .failed]
#guard ({ last := some (order_ .other 4, some .running), gaveUp := some (order_ .other 3) } : Record).status == .running
#guard ({ last := some (order_ .stop 4 (action := 0), some .stopped),
          gaveUp := some { order_ .start 3 with name := ⟨2, 3, 0⟩ } } : Record).status == .failed

/-- The transitions that the scheduler may give nodes 0 and 1 for what the record tells of them. -/
def planned (a b : Status) (all quorum moves : Bool) (standby : List Nat := []) : List (List (Design.Task × Nat)) :=
  (plans [0, 1] all quorum (fun p => if p = 0 then a else b) (standby.contains ·) moves).map (·.1.map fun p => (p.task, p.node))
#guard planned .unknown .unknown true true false ==
  [[(.other, 0), (.other, 1), (.start, 0)], [(.other, 0), (.other, 1), (.start, 1)]]
#guard planned .running .stopped true true false == [[]]
#guard planned .running .stopped true true true == [[], [(.stop, 0), (.start, 1)]]
-- A start that is under way is ordered again.
#guard planned .starting .stopped true true true == [[(.start, 0)], [(.stop, 0), (.start, 1)]]
#guard planned .running .running true true false ==
  [[(.stop, 0), (.stop, 1), (.start, 0)], [(.stop, 0), (.stop, 1), (.start, 1)]]
#guard planned .running .failed true true false == planned .running .running true true false
-- Nothing is started without quorum, without all nodes, or after a stop that failed.
#guard planned .stopped .stopped true false false == [[]] && planned .stopped .stopped false true false == [[]]
#guard planned .stopped .stuck true true false == [[]]
#guard planned .running .stopped true false false == [[(.stop, 0)]]
-- On a node in standby nothing runs: it is moved away, or only stopped if there is no other node.
#guard planned .running .stopped true true true [0] == [[(.stop, 0), (.start, 1)]]
#guard planned .running .stopped true true true [0, 1] == [[(.stop, 0)]]
#guard planned .running .stopped true true true [1] == [[]]
-- It is stopped there also while a node is missing or after a failed stop, though it is started nowhere then.
#guard planned .running .stopped false true true [0] == [[(.stop, 0)]]
#guard planned .running .stopped false true true [1] == [[]]
#guard planned .running .stuck true true true [0] == [[(.stop, 0)]]
#guard planned .stopped .stopped true true false [0] == [[(.start, 1)]]
