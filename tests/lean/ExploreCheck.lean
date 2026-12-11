-- SPDX-License-Identifier: GPL-2.0-or-later
-- Tests of PcmkVerif.Model.Explore on small systems whose answers are known by hand, and of
-- the attrd model's delivery at a split, run by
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

/-- The state after node 0 sets attribute 1 for itself, waiting for nothing. -/
def afterUpdate : Option State :=
  ((next attrdBounds (initial attrdBounds)).find? fun (e, _) => match e.action with
    | .update 0 1 0 (some _) none => true | _ => false).map (·.2)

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
end Attrd
