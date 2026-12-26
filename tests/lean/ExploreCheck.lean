-- SPDX-License-Identifier: GPL-2.0-or-later
-- Tests of PcmkVerif.Model.Explore on small systems whose answers are known by hand, and of
-- the attrd model's steps (delivery at a split, starts, elections, delay-only requests), run by
-- tests/scripts/test_explore_lean.py with `lake env lean`: every `#guard` must hold.
import PcmkVerif.Model.Explore
import PcmkVerif.Model.Attrd

open PcmkVerif.Model.Explore

/-- A counter modulo 5 that can add 1 or 2. -/
def counter : System Nat String where
  init := [0]
  next n := [("+1", (n + 1) % 5), ("+2", (n + 2) % 5)]

-- All 5 states are within 3 steps (2 is 1 step, 4 is 2 steps), and nothing else exists.
#guard (explore counter [] 3 100).states == 5
#guard (explore counter [] 3 100).complete
#guard (explore counter [] 3 100).exhausted
-- Within 1 step only 0, 1 and 2; more is reachable.
#guard (explore counter [] 1 100).states == 3
#guard (explore counter [] 1 100).complete
#guard !(explore counter [] 1 100).exhausted
-- Depth 0: the initial states only.
#guard (explore counter [] 0 100).states == 1
-- The limit on states stops the search as incomplete.
#guard (explore counter [] 3 4).states == 4
#guard !(explore counter [] 3 4).complete
#guard !(explore counter [] 3 4).exhausted

/-- A line 0 → 1 → … → 6 with a shortcut 0 → 3, and two initial states. -/
def line : System Nat String where
  init := [0, 10]
  next n := if n < 6 then [(s!"to{n + 1}", n + 1)] ++ (if n == 0 then [("jump", 3)] else [])
    else []

/-- The first counterexample as (property, start, events, last). -/
def first (r : Result Nat String) : Option (String × Nat × List String × Nat) :=
  r.counterexamples.head?.map fun c => (c.property, c.start, c.events, c.last)

def notFour : Property Nat String := { name := "not4", state := (· != 4) }
def noJump : Property Nat String := { name := "nojump", step := fun _ e _ => e != "jump" }

-- 4 is reached first by 0 -jump-> 3 -> 4, the shortest run.
#guard (explore line [notFour] 10 100).violations == 1
#guard (explore line [notFour] 10 100).counterexamples.length == 1
#guard first (explore line [notFour] 10 100) == some ("not4", 0, ["jump", "to4"], 4)
-- A step property: the jump itself, after which 3 is the last state.
#guard (explore line [noJump] 10 100).violations == 1
#guard first (explore line [noJump] 10 100) == some ("nojump", 0, ["jump"], 3)
-- Not within depth 1: 4 needs 2 steps.
#guard (explore line [notFour] 1 100).violations == 0
-- States: 0..6 and 10.
#guard (explore line [notFour, noJump] 10 100).states == 8
#guard (explore line [notFour, noJump] 10 100).exhausted
-- Both properties keep a counterexample each, in the order found.
#guard (explore line [notFour, noJump] 10 100).counterexamples.map (·.property) ==
  ["nojump", "not4"]

/-- Two paths to 2, every state violating `small`: violations count states once. -/
def diamond : System Nat String where
  init := [0]
  next
    | 0 => [("a", 1), ("b", 11)]
    | 1 => [("c", 2)]
    | 11 => [("d", 2)]
    | _ => []

def small : Property Nat String := { name := "small", state := (· < 1) }

#guard (explore diamond [small] 5 100).violations == 3
#guard (explore diamond [small] 5 100).states == 4
-- The counterexample starts in the initial state and is a shortest run.
#guard first (explore diamond [small] 5 100) == some ("small", 0, ["a"], 1)
-- An initial state that violates is a counterexample without events.
#guard first (explore diamond [{ name := "pos", state := (· > 0) }] 5 100) ==
  some ("pos", 0, [], 0)

-- A step out of the last layer that violates a step property: the search does not check it,
-- so the result is not exhausted, although no new state lies beyond.
def loopBack : System Nat String where
  init := [0]
  next | 0 => [("a", 1)] | _ => [("bad", 0)]

def notBad : Property Nat String := { name := "notbad", step := fun _ e _ => e != "bad" }

#guard (explore loopBack [notBad] 1 100).violations == 0
#guard (explore loopBack [notBad] 1 100).complete
#guard !(explore loopBack [notBad] 1 100).exhausted
#guard (explore loopBack [] 1 100).exhausted
#guard first (explore loopBack [notBad] 2 100) == some ("notbad", 0, ["a", "bad"], 0)

-- A step property on a step into a state already seen (the second way into 2).
#guard first (explore diamond [{ name := "nod", step := fun _ e _ => e != "d" }] 5 100) ==
  some ("nod", 0, ["b", "d"], 2)

-- A limit equal to the number of reachable states is enough: complete and exhausted.
#guard (explore counter [] 3 5).complete
#guard (explore counter [] 3 5).exhausted

-- Duplicate initial states count once, against the limit too.
def twice : System Nat String where
  init := [0, 0]
  next _ := []

#guard (explore twice [] 2 1).states == 1
#guard (explore twice [] 2 1).complete

-- The states and steps to which a property applies are counted: by default every state and
-- no step.
#guard (explore counter [{ name := "all" }] 3 100).applicable == [("all", 5)]
#guard (explore counter [{ name := "even", applies := (· % 2 == 0) }] 3 100).applicable ==
  [("even", 3)]
-- 5 states, each with 2 steps, all expanded within depth 3 (the frontier at depth 3 is empty).
def everyStep : Property Nat String :=
  { name := "steps", applies := fun _ => false, stepApplies := fun _ _ _ => true }

#guard (explore counter [everyStep] 3 100).applicable == [("steps", 10)]

-- The attrd model: at a partition, a node may miss the latest broadcast of the node it parts
-- from, but only one it has not processed.
section Attrd
open PcmkVerif.Model.Attrd

def attrdBounds : Bounds := { nodes := 2, clientOps := 1, partition := 1 }

/-- Let corosync order every message sent (the outbox of the least node first). -/
def flushAll (b : Bounds) : Nat → State → State
  | 0, s => s
  | k + 1, s => match (next b s).find? (fun (e, _) => e.action matches .order _) with
    | some (_, t) => flushAll b k t
    | none => s

/-- The state after node 0 sets attribute 1 for itself, waiting for nothing, before corosync
orders the broadcast. -/
def sent : Option State :=
  ((next attrdBounds (initial attrdBounds)).find? fun (e, _) => match e.action with
    | .update 0 1 0 (some _) none => true | _ => false).map (·.2)

-- The broadcast waits in node 0's outbox; ordering it reaches both nodes.
#guard (sent.map fun s => ((s.node 0).outbox.length, (s.node 0).inbox, (s.node 1).inbox)) ==
  some (1, [], [])
#guard (sent.map fun s => (next attrdBounds s).any fun (e, _) => e.action matches .order 0) ==
  some true
#guard (sent.map fun s => s.settled) == some false

def afterUpdate : Option State := sent.map (flushAll attrdBounds 8)

def partitionDrops (s : State) : List (List (NodeId × Nat) × Nat) :=
  ((next attrdBounds s).filter fun (e, _) => match e.action with
    | .partition .. => true | _ => false).map fun (e, t) => (e.dropped, (t.node 1).inbox.length)

#guard (afterUpdate.map fun s => (s.node 1).inbox.length) == some 1
#guard (afterUpdate.map partitionDrops) == some [([], 2), ([(1, 1)], 1)]
#guard dropLast (· == .lost 1) 2 [.lost 1, .lost 2, .lost 1, .lost 3, .lost 1] ==
  [.lost 1, .lost 2, .lost 3]

-- Only broadcasts after the last pending change of membership and the last pending message
-- sent to this node only may be missed.
def bcast (src : NodeId) : Delivery := .msg src (.confirm src false) false
def direct (src : NodeId) : Delivery := .msg src (.confirm src false) true
#guard droppable [2] [bcast 2, bcast 1, bcast 2] == 2
#guard droppable [2] [bcast 2, .lost 1, bcast 2] == 1
#guard droppable [2] [bcast 2, .joined 2] == 0
#guard droppable [2] [bcast 2, direct 2, bcast 2] == 1
#guard droppable [2] [bcast 2, direct 1, bcast 2] == 2

-- Node 2 has sent node 1 a direct message after its broadcast: no cut separates them.
def pending : State :=
  { nodes := [{ inbox := [bcast 2] }, { inbox := [bcast 2, direct 2] }, {}],
    parts := [[0, 1, 2]], views := [], budget := {} }
#guard (pending.cuts [0, 1] [2]).length == 1
-- A stopped attribute manager joins a part: the member hears that it joined, and it hears of
-- the member, but processes nothing until it starts. It then connects (its protocol message
-- to itself, without a node) and starts (its broadcast); the member may answer the join
-- before either.
def crashBounds : Bounds := { nodes := 2, clientOps := 1, daemonCrash := 1 }

/-- The first step that passes `p`, after which corosync orders what was sent. -/
def stepTo (b : Bounds) (s : State) (p : Action → Bool) : Option State :=
  ((next b s).find? fun (e, _) => p e.action).map fun (_, t) => flushAll b 8 t

-- Messages of two nodes enter the total order in either order, whenever they were sent.
def twoSent : State :=
  { nodes := [{ outbox := [(none, .confirm 1 false)] }, { outbox := [(none, .confirm 2 false)] }],
    parts := [[0, 1]], views := [[0, 1], [0, 1]], budget := {} }
#guard ((next {nodes := 2} twoSent).filter (·.1.action matches .order _)).map
  (fun (_, t) => ((flushAll {nodes := 2} 4 t).node 0).inbox) ==
  [[.msg 0 (.confirm 1 false) false, .msg 1 (.confirm 2 false) false],
   [.msg 1 (.confirm 2 false) false, .msg 0 (.confirm 1 false) false]]
-- A crash loses the outbox.
#guard ((next { nodes := 2, crashReboot := 1 } twoSent).filter (·.1.action matches .crash 0)).all
  (fun (_, t) => (t.node 0).outbox.isEmpty)

def crashed : Option State := stepTo crashBounds (initial crashBounds) (· matches .daemonCrash 1)
def joined : Option State := crashed.bind (stepTo crashBounds · (· matches .boot 1 [0]))
def started : Option State := (joined.bind (stepTo crashBounds · (· matches .connect 1))).bind
  (stepTo crashBounds · (· matches .start 1))

#guard (crashed.map fun s => ((s.node 0).inbox, (s.node 1).status, s.parts)) ==
  some ([.lost 1], .down, [[0]])
-- Booting alone is also possible.
#guard (crashed.map fun s => (next crashBounds s).any fun (e, _) => e.action matches .boot 1 [])
  == some true
#guard (joined.map fun s => ((s.node 0).inbox, (s.node 1).inbox, (s.node 1).status, s.parts,
    s.views)) == some ([.lost 1, .joined 1], [.joined 0], .joining, [[0, 1]], [[0, 1], [0, 1]])
-- While joining, it takes no delivery and cannot start before it connects.
#guard (joined.map fun s => (next crashBounds s).any fun (e, _) => match e.action with
  | .deliver 1 _ | .start 1 => true | _ => false) == some false
-- The member answers the join first: its sync reaches the joiner before the joiner's messages.
def answeredFirst : Option State :=
  ((((joined.bind (stepTo crashBounds · (· matches .deliver 0 _))).bind
    (stepTo crashBounds · (· matches .deliver 0 _))).bind
    (stepTo crashBounds · (· matches .connect 1))).bind (stepTo crashBounds · (· matches .start 1)))
#guard (answeredFirst.map fun s => (s.node 1).inbox.map fun
  | .msg src (.syncResponse ..) _ => s!"sync {src}"
  | .msg src (.update (.allHosts ..) ..) _ => s!"all {src}"
  | .msg src (.update ..) _ => s!"update {src}"
  | .joined p => s!"joined {p}" | _ => "?") == some ["joined 0", "sync 0", "all 1", "update 1"]
#guard (started.map fun s => ((s.node 0).inbox, (s.node 1).status)) ==
  some ([.lost 1, .joined 1, .msg 1 (.update (.single { attr := 0, host := 1, value := some 0 })
    none none false false) false], .running)
#guard (started.map fun s => (s.node 1).inbox) ==
  some [.joined 0, .msg 1 (.update (.allHosts 0 (some 0)) none none false false) true,
    .msg 1 (.update (.single { attr := 0, host := 1, value := some 0 }) none none false false) false]

-- A lost peer's values are removed (here its protocol version).
#guard (crashed.bind (stepTo crashBounds · (· matches .deliver 0 _))).map
  (fun s => (s.node 0).values.map (·.host)) == some [0]

-- A value without a node reaches every node the attribute has a value for, and only those.
def allHostsNode : Node := (runOn 0 { values := [{ attr := 0, host := 0, value :=
  { current := some 0, fromPeer := false } }] } (peerUpdate 1 (.allHosts 0 (some 0)) none none false)).1
#guard allHostsNode.values.map (fun e => (e.host, e.value.fromPeer)) == [(0, true)]
#guard allHostsNode.attrs == [0] && allHostsNode.protocolPeers == [1]

-- A request that changes only the delay: refused without a broadcast when the node does not
-- know the attribute; otherwise broadcast, changing no value on the peer but answering a
-- local waiter whose key matches.
#guard (runOn 0 {} (clientUpdateDelay 1 1 0 2 none)).2.sends.length == 0
#guard (runOn 0 {} (clientUpdateDelay 1 1 0 2 none)).2.acks == [(1, true)]
#guard (runOn 0 { attrs := [1] } (clientUpdateDelay 1 1 0 2 (some .local))).2.sends ==
  [(none, .update (.delay 1 0 2) (some 1) (some .local) false false)]
def delayed : Node × Out := runOn 0 { waitlist := [{ key := 1, syncPoint := .local, request := 7 }] }
  (peerUpdate 0 (.delay 1 0 2) (some 1) (some .local) false)
#guard delayed.1.values.isEmpty && delayed.1.attrs.isEmpty && delayed.2.acks == [(7, true)]

-- Elections (lib/cluster/election.c), one message at a time on node 0 of three nodes.
def member (e : Election) (round : Nat) (voted : Option (List NodeId)) (w : Option NodeId) : Node :=
  { peers := [0, 1, 2], election := e, round, voted, writer := w, values := [], attrs := [] }
/-- Node 0 processes a message: its election, round, votes and writer, and what it sends. -/
def hears (n : Node) (src : NodeId) (m : Msg) (choice := false) :
    (Election × Nat × Option (List NodeId) × Option NodeId) × List (Option NodeId × Msg) :=
  let (n, out) := runOn 0 n (peerMessage src m) choice
  ((n.election, n.round, n.voted, n.writer), out.sends)
def voter : Node := member .inProgress 4 (some [0]) none

-- It counts its own vote and the no-votes for its round; the last missing one makes it win,
-- sync its values and forget the votes.
#guard hears (member .inProgress 4 none none) 0 (.vote 4) == ((.inProgress, 4, some [0], none), [])
#guard hears voter 1 (.noVote 4) == ((.inProgress, 4, some [0, 1], none), [])
#guard hears (member .inProgress 4 (some [0, 1]) none) 2 (.noVote 4) ==
  ((.won, 4, none, some 0), [(none, .syncResponse [] true)])
-- The same node's vote counts once.
#guard hears voter 0 (.vote 4) == ((.inProgress, 4, some [0], none), [])
-- A vote of a former round, one from a node that is no active member, and one that comes
-- when no election is in progress change nothing.
#guard hears voter 1 (.noVote 3) == ((.inProgress, 4, some [0], none), [])
#guard hears { voter with peers := [0, 2] } 1 (.noVote 4) == ((.inProgress, 4, some [0], none), [])
#guard hears { voter with peers := [0, 2] } 1 (.vote 9) true == ((.inProgress, 4, some [0], none), [])
#guard hears (member .won 4 none (some 0)) 1 (.noVote 4) == ((.won, 4, none, some 0), [])
#guard hears (member .lost 4 none (some 2)) 1 (.noVote 4) == ((.lost, 4, none, some 2), [])
-- What it says of each.
def notesOf (n : Node) (src : NodeId) (m : Msg) : List Note := (runOn 0 n (peerMessage src m)).2.notes
#guard notesOf voter 1 (.noVote 3) == [.waiting 2 3]
#guard notesOf (member .lost 4 none (some 2)) 1 (.noVote 3) == []
#guard notesOf { voter with peers := [0, 2] } 1 (.noVote 4) == [.counted 1 4 true .foreign, .waiting 1 2]
#guard notesOf (member .lost 4 none (some 2)) 1 (.noVote 4) == [.counted 1 4 true .ignored]
#guard notesOf voter 1 (.noVote 4) == [.counted 1 4 true .recorded, .waiting 1 3]
-- Beating another's vote, in any state, it forgets the writer and votes again; losing to it,
-- it answers the candidate only, and presumes it the writer, unless it had lost before and
-- knows one.
#guard [Election.none, .inProgress, .lost, .won].all fun e =>
  hears (member e 4 none (some 2)) 1 (.vote 7) == ((.inProgress, 5, none, none), [(none, .vote 5)])
#guard [Election.none, .inProgress, .won].all fun e =>
  hears (member e 4 none (some 2)) 1 (.vote 7) true == ((.lost, 4, none, some 1), [(some 1, .noVote 7)])
#guard hears (member .lost 4 none (some 2)) 1 (.vote 7) true ==
  ((.lost, 4, none, some 2), [(some 1, .noVote 7)])
#guard hears (member .lost 4 none none) 1 (.vote 7) true ==
  ((.lost, 4, none, some 1), [(some 1, .noVote 7)])
-- A node that has not taken part yet votes on any message of an election it makes nothing of.
#guard hears { member .none 0 none none with peers := [0] } 1 (.noVote 3) ==
  ((.inProgress, 1, none, none), [(none, .vote 1)])

/-- Node 0 learns that a peer is lost. -/
def loses (n : Node) (p : NodeId) : Election × Nat × Option (List NodeId) × Option NodeId :=
  let n := (runOn 0 n (peerChange (.lost p))).1
  (n.election, n.round, n.voted, n.writer)
-- The loss of the only voter missing wins the election; of one that had voted, it does not.
#guard loses (member .inProgress 4 (some [0, 1]) none) 2 == (.won, 4, none, some 0)
#guard loses (member .inProgress 4 (some [0, 1]) none) 1 == (.inProgress, 4, some [0], none)
-- The loss of the writer starts an election; of another, outside an election, nothing.
#guard loses (member .lost 4 none (some 1)) 1 == (.inProgress, 5, none, none)
#guard loses (member .lost 4 none (some 1)) 2 == (.lost, 4, none, some 1)

-- Both outcomes of another node's vote are steps of the cluster, and only one of any other
-- message of an election (of its own vote, a no-vote, or the vote of a node that left).
def hearing (src : NodeId) (m : Msg) (peers : List NodeId := [0, 1]) : State :=
  { nodes := [{ peers, election := .inProgress, round := 4, inbox := [.msg src m false] }, {}],
    parts := [[0, 1]], views := [[0, 1], [0, 1]], budget := {} }
def outcomes (s : State) : List (Bool × Election) :=
  (next { nodes := 2 } s).filterMap fun (e, t) =>
    if e.action matches .deliver 0 _ then some (e.choice, (t.node 0).election) else none
#guard outcomes (hearing 1 (.vote 7)) == [(false, .inProgress), (true, .lost)]
#guard outcomes (hearing 1 (.vote 7) [0]) == [(false, .inProgress)]
#guard outcomes (hearing 0 (.vote 4)) == [(false, .inProgress)]
#guard outcomes (hearing 1 (.noVote 4)) == [(false, .inProgress)]

-- The no-vote waits behind what the loser sent before it.
def lostBehind : State :=
  { nodes := [{ peers := [0, 1], election := .inProgress, round := 4, voted := some [0] },
      { outbox := [(none, .confirm 3 false), (some 0, .noVote 4)] }],
    parts := [[0, 1]], views := [[0, 1], [0, 1]], budget := {} }
#guard ((lostBehind.order 1).node 0).inbox == [.msg 1 (.confirm 3 false) false]
#guard (((lostBehind.order 1).order 1).node 0).inbox.getLast? == some (.msg 1 (.noVote 4) true)

-- The election's timeout: only for a node whose election is in progress, and only when no
-- running node has anything left to process or to order; it wins.
def timeouts (s : State) : List (NodeId × Election × Option NodeId) :=
  (next { nodes := 2 } s).filterMap fun (e, t) => match e.action with
    | .electionTimeout n => some (n, (t.node n).election, (t.node n).writer)
    | _ => none
#guard timeouts lostBehind == []
#guard timeouts (hearing 0 (.vote 4)) == []
def stuck : State := lostBehind.setNode 1 { election := .lost }
#guard timeouts stuck == [(0, .won, some 0)]
-- A frozen node's unprocessed messages do not keep the timer from expiring.
#guard timeouts (stuck.setNode 1 { status := .hung, inbox := [.lost 0] }) == [(0, .won, some 0)]
#guard timeouts (initial { nodes := 2 }) == []
-- Nor while a node is starting.
#guard timeouts (stuck.setNode 1 { status := .joining }) == []
#guard timeouts (stuck.setNode 1 { status := .connected }) == []
-- Write delays (attrd_attributes.c): node 0 knows attribute 1 and no writer, and no election
-- is in progress, so whatever writes the attribute starts one.
def knows (delays : List (AttrId × Nat)) (timers : List AttrId := []) : Node :=
  { attrs := [1], delays, timers, peers := [0] }
/-- After an update from node 1: the delays, the timers, whether an election started, and
what was logged but for the election's lines (with the vote's queueing). -/
def updated (n : Node) (m : Msg) : List (AttrId × Nat) × List AttrId × Bool × List Note :=
  let (n, out) := runOn 0 n (peerMessage 1 m)
  (n.delays, n.timers, n.election == .inProgress, out.notes.filter fun
    | .electionStarted | .voteStarted _ | .sent _ .vote _ => false | _ => true)
def upd (b : Body) : Msg := .update b none none false false
def val (v : Option Val) (delay : Nat := 0) : ValueXml :=
  { attr := 1, host := 1, value := v, delay }
-- A changed delay is logged and writes at once; the same one does nothing.
#guard updated (knows [(1, 2)] [1]) (upd (.delay 1 1 3)) == ([(1, 3)], [], true, [.delay 1 3])
#guard updated (knows [(1, 2)] [1]) (upd (.delay 1 1 0)) == ([], [], true, [.delay 1 0])
#guard updated (knows [(1, 2)] [1]) (upd (.delay 1 1 2)) == ([(1, 2)], [1], false, [])
-- Of an attribute the node does not know, nothing.
#guard updated ({ peers := [0] } : Node) (upd (.delay 1 1 3)) == ([], [], false, [])
-- A changed value waits for the delay, if there is one; an unchanged one starts no timer.
#guard updated (knows []) (upd (.single (val (some 7)))) == ([], [], true, [.set 1 1 none (some 7) 1])
#guard updated (knows [(1, 2)]) (upd (.single (val (some 7)))) ==
  ([(1, 2)], [1], false, [.set 1 1 none (some 7) 1])
#guard updated (knows [(1, 2)]) (upd (.single (val none))) == ([(1, 2)], [], false, [.same 1 1 none 1])
-- The delay of a plain update counts only when it creates the attribute, which logs nothing.
#guard updated (knows [(1, 2)]) (upd (.single (val (some 7) 5))) ==
  ([(1, 2)], [1], false, [.set 1 1 none (some 7) 1])
#guard updated ({ peers := [0] } : Node) (upd (.single (val (some 7) 5))) ==
  ([(1, 5)], [1], false, [.set 1 1 none (some 7) 1])
#guard updated ({ peers := [0] } : Node) (upd (.both (val (some 7) 5))) ==
  ([(1, 5)], [1], false, [.set 1 1 none (some 7) 1])
-- With update-both, the delay changes before the value.
#guard updated (knows [(1, 2)]) (upd (.both (val (some 7) 5))) ==
  ([(1, 5)], [1], true, [.delay 1 5, .set 1 1 none (some 7) 1])
-- So it does with each value of a sync response, which carries the sender's delays.
#guard updated (knows [(1, 2)]) (.syncResponse [val (some 7) 5] false) ==
  ([(1, 5)], [1], true, [.delay 1 5, .set 1 1 none (some 7) 1])
def held : Entry := { attr := 1, host := 0, value := { current := some 7, fromPeer := true } }
#guard (runOn 0 { (knows [(1, 2)]) with values := [held] } (peerSync none)).2.sends ==
  [(none, .syncResponse [{ attr := 1, host := 0, value := some 7, delay := 2 }] false)]
-- Delays are kept sorted by attribute.
#guard (({ delays := [(1, 2), (3, 4)] } : Node).setDelay 2 9).delays == [(1, 2), (2, 9), (3, 4)]

-- The end of a delay is a step where it starts an election, and only there.
def waits (n : Node) : List (AttrId × Election) :=
  (next { nodes := 1 } { nodes := [n], parts := [[0]], views := [[0]], budget := {} }).filterMap
    fun (e, t) => match e.action with | .dampen 0 a => some (a, (t.node 0).election) | _ => none
#guard waits (knows [(1, 2)] [1]) == [(1, .inProgress)]
#guard waits (knows [(1, 2)]) == []
#guard waits { (knows [(1, 2)] [1]) with writer := some 0, election := .won } == []
#guard waits { (knows [(1, 2)] [1]) with writer := some 1, election := .lost } == []
#guard waits { (knows [(1, 2)] [1]) with election := .inProgress } == []
#guard (runOn 0 (knows [(1, 2)] [1]) (dampenExpired 1)).1.timers == []
-- A cluster in which it would is not settled.
def oneNode (n : Node) : State := { nodes := [n], parts := [[0]], views := [[0]], budget := {} }
#guard !(oneNode (knows [(1, 2)] [1])).settled && (oneNode (knows [(1, 2)])).settled

-- `enabled` decides membership in `kinds`.
def enabledAgrees (b : Bounds) (s : State) (others : List Kind) : Bool :=
  (kinds b s).all (enabled b s) && others.all fun k => enabled b s k == (kinds b s).contains k
def delayBounds : Bounds :=
  { nodes := 2, clientOps := 1, delayOps := 1, delays := [0, 1], crashReboot := 1 }
def strangers : List Kind := [.update 0 1 0 (some 2) none, .update 2 1 0 none none,
  .update 0 0 0 none none, .update 0 2 0 none none, .update 0 1 2 none none, .updateBoth 0 1 0 none 2 none,
  .updateDelay 0 1 0 2 none, .deliver 0, .crash 0, .hang 0]
#guard (kinds delayBounds (initial delayBounds)).any (· matches .updateDelay ..)
#guard enabledAgrees delayBounds (initial delayBounds) strangers
#guard enabledAgrees delayBounds (initialDown delayBounds) strangers
#guard enabledAgrees delayBounds { (initial delayBounds) with budget := { clientOps := 0 } } strangers
#guard strangers.filter (enabled delayBounds (initial delayBounds)) == [.crash 0]
-- An attribute manager may crash again while it starts.
#guard (joined.map fun s => (next crashBounds { s with budget := { s.budget with daemonCrash := 1 } }).any
  fun (e, _) => e.action matches .daemonCrash 1) == some true
-- From every node down, the first attribute manager starts alone.
#guard ((next { nodes := 2 } (initialDown { nodes := 2 })).map fun (e, t) => match e.action with
  | .boot n p => some (n, p, t.parts) | _ => none) == [some (0, [], [[0]]), some (1, [], [[1]])]
end Attrd
