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
def crashBounds : Bounds := { nodes := 2, clientOps := 1, daemonCrash := 1, delayOps := 1 }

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
#guard (runOn 0 {} (clientUpdateDelay 1 1 0 none)).2.sends.length == 0
#guard (runOn 0 {} (clientUpdateDelay 1 1 0 none)).2.acks == [(1, true)]
#guard (runOn 0 { attrs := [1] } (clientUpdateDelay 1 1 0 (some .local))).2.sends ==
  [(none, .update (.delay 1 0) (some 1) (some .local) false false)]
def delayed : Node × Out := runOn 0 { waitlist := [{ key := 1, syncPoint := .local, request := 7 }] }
  (peerUpdate 0 (.delay 1 0) (some 1) (some .local) false)
#guard delayed.1.values.isEmpty && delayed.1.attrs.isEmpty && delayed.2.acks == [(7, true)]

-- Elections: a node may lose to a node that is still voting, and presumes it the writer; a
-- node that lost may vote again while another votes.
def voting : State :=
  let s := initial { nodes := 2 }
  let s := s.setNode 0 { s.node 0 with election := .inProgress }
  s.setNode 1 { s.node 1 with election := .inProgress, writer := none }
#guard ((next { nodes := 2 } voting).filterMap fun (e, t) => match e.action with
  | .lose 1 w => some (w, (t.node 1).writer, (t.node 1).election, (t.node 0).election,
      (t.node 1).outbox)
  | _ => none) == [(0, some 0, .lost, .inProgress, [(some 0, .noVote)])]
-- The no-vote waits behind what the loser sent before; until it is processed, the other
-- node does not win, and the loser does not lose to it again.
def lostBehind : State :=
  let ob : List (Option NodeId × Msg) := [(none, .confirm 3 false), (some 0, .noVote)]
  voting.setNode 1 { voting.node 1 with election := .lost, writer := some 0, outbox := ob }
#guard (next { nodes := 2 } lostBehind).all fun (e, _) => match e.action with
  | .win 0 | .lose 1 _ => false | _ => true
#guard (((lostBehind.order 1).order 1).node 0).inbox.getLast? == some (.msg 1 .noVote true)
def lostOne : State := voting.setNode 1 { voting.node 1 with election := .lost, writer := some 0 }
#guard ((next { nodes := 2 } lostOne).filterMap fun (e, t) => match e.action with
  | .revote 1 => some ((t.node 1).writer, (t.node 1).election) | _ => none) ==
  [(none, .inProgress)]
-- A node that has won may lose to a new voter, which forgets nothing yet; a winner that
-- counts a vote it beats votes again and forgets the writer.
def newVoter : State :=
  let s := initial { nodes := 2 }
  s.setNode 1 { s.node 1 with election := .inProgress, writer := none }
#guard ((next { nodes := 2 } newVoter).filterMap fun (e, t) => match e.action with
  | .lose 0 1 => some ((t.node 0).election, (t.node 0).writer) | _ => none) == [(.lost, some 1)]
#guard ((next { nodes := 2 } newVoter).filterMap fun (e, t) => match e.action with
  | .lose 1 0 => some ((t.node 0).election, (t.node 0).writer) | _ => none) ==
  [(.inProgress, none)]
-- No second loss to the same node while its no-vote is pending.
def afterLose : Option State := stepTo { nodes := 2 } voting (· matches .lose 1 0)
#guard (afterLose.bind (stepTo { nodes := 2 } · (· matches .revote 1))).map
  (fun s => (next { nodes := 2 } s).any fun (e, _) => e.action matches .lose 1 0) == some false
-- An update-delay request reaching a node that knows the attribute: two outcomes, and only a
-- changed delay starts an election (no writer known here).
def delayAt : State :=
  { nodes := [{ attrs := [1], inbox := [.msg 0 (.update (.delay 1 0) none none false false) false] }],
    parts := [[0]], views := [[0]], budget := {} }
#guard ((next { nodes := 1 } delayAt).filterMap fun (e, t) => match e.action with
  | .deliver .. => some (t.node 0).election | _ => none) == [.none, .inProgress]
#guard ((next { nodes := 1 } delayAt).filterMap fun (e, _) =>
  if e.action matches .deliver .. then some e.delayChanged else none) == [false, true]
-- A node that never voted loses without making the winner vote again.
def nonVoter : State :=
  let s := initial { nodes := 2 }
  s.setNode 1 { s.node 1 with election := .none, writer := none }
#guard ((next { nodes := 2 } nonVoter).filterMap fun (e, t) => match e.action with
  | .lose 1 0 => some ((t.node 0).election, (t.node 1).election) | _ => none) == [(.won, .lost)]
-- An attribute manager may crash again while it starts.
#guard (joined.map fun s => (next crashBounds { s with budget := { s.budget with daemonCrash := 1 } }).any
  fun (e, _) => e.action matches .daemonCrash 1) == some true
-- No revote when nobody votes.
#guard !((next { nodes := 2 } (initial { nodes := 2 })).any fun (e, _) => e.action matches .revote _)
-- From every node down, the first attribute manager starts alone.
#guard ((next { nodes := 2 } (initialDown { nodes := 2 })).map fun (e, t) => match e.action with
  | .boot n p => some (n, p, t.parts) | _ => none) == [some (0, [], [[0]]), some (1, [], [[1]])]
end Attrd
