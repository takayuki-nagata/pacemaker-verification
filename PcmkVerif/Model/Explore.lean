-- SPDX-License-Identifier: GPL-2.0-or-later
import Std.Data.HashMap

/-!
# Bounded exploration

A breadth-first enumeration of the states of a transition system that are reachable within
a number of steps, which checks stated properties of every state and of every step on the
way. It is ours, not Pacemaker's: the models of the daemons are transition systems, and an
*explored* claim (see `docs/METHODOLOGY.md`) is a verdict of this program on one of them.

The enumeration is total: it runs one layer of the breadth-first search per unit of fuel
(the depth), and stops early, as incomplete, when it has seen as many states as allowed.
A complete run without violations means that every state and step within the depth satisfies
the properties: `PcmkVerif.Proofs.Explore.explore_sound` proves it of these definitions. The
explored claims still trust the compiled code that runs them.
-/

namespace PcmkVerif.Model.Explore

/-- A transition system: its initial states, and the events enabled in a state with the
state each leads to.

upstream: none (the explorer is ours) -/
structure System (S E : Type) where
  init : List S
  next : S → List (E × S)

/-- A property to check: of every reachable state (`state`), and of every step from a
reachable state that is not the last of the depth (`step`, given the state before, the
event and the state after). Each part holds by default, so a property may have only one.

The exploration counts the states (`applies`, by default all) and the steps (`stepApplies`,
by default none) to which a property applies, so that one without violations is seen not to
hold only vacuously: a property that only says something of some states (for example,
settled ones) names them, and a property of steps names the steps it is about.

upstream: none (the explorer is ours) -/
structure Property (S E : Type) where
  name : String
  state : S → Bool := fun _ => true
  step : S → E → S → Bool := fun _ _ _ => true
  applies : S → Bool := fun _ => true
  stepApplies : S → E → S → Bool := fun _ _ _ => false

/-- The shortest run found that violates a property: it starts in `start`, an initial
state, takes the `events` in order and ends in `last`. For a violated step property, the
last event is the violating step.

upstream: none (the explorer is ours) -/
structure Counterexample (S E : Type) where
  property : String
  start : S
  events : List E
  last : S

/-- The verdict of an exploration.

* `states`: distinct states seen (each was checked against the state properties);
* `complete`: every state reachable within the depth was seen (the run did not stop at the
  limit on states);
* `exhausted`: moreover no state beyond the depth is reachable and every step out of the
  last layer satisfies the step properties, so the result holds for every depth;
* `violations`: violating states plus violating steps, counted once per property for each
  state and for each entry of `next` (an entry that `next` lists twice counts twice);
* `counterexamples`: for each violated property, one shortest run that violates it;
* `applicable`: for each property, the number of states and steps checked to which it
  applies (`Property.applies`, `Property.stepApplies`).

upstream: none (the explorer is ours) -/
structure Result (S E : Type) where
  states : Nat
  complete : Bool
  exhausted : Bool
  violations : Nat
  counterexamples : List (Counterexample S E)
  applicable : List (String × Nat)

/-- Walk the parent links from `s` back to an initial state, at most `fuel` links. Returns
the initial state reached and the events from it to `s`.

upstream: none (the explorer is ours) -/
def pathTo {S E : Type} [BEq S] [Hashable S]
    (parent : Std.HashMap S (Option (S × E))) : Nat → S → List E → S × List E
  | 0, s, acc => (s, acc)
  | fuel + 1, s, acc =>
    match parent.get? s with
    | some (some (p, e)) => pathTo parent fuel p (e :: acc)
    | _ => (s, acc)

/-- The state of an exploration between two steps.

upstream: none (the explorer is ours) -/
structure Search (S E : Type) [BEq S] [Hashable S] where
  parent : Std.HashMap S (Option (S × E)) := {}
  violations : Nat := 0
  found : List (Counterexample S E) := []
  truncated : Bool := false
  applicable : List (String × Nat) := []

/-- Record a violation of the property `name` by the run that reaches `s` and then takes
`tail` to `last`; the first one found for a property is kept, which breadth-first order
makes a shortest one.

upstream: none (the explorer is ours) -/
def Search.violate {S E : Type} [BEq S] [Hashable S] (st : Search S E) (name : String)
    (s : S) (tail : List E) (last : S) : Search S E :=
  let st := { st with violations := st.violations + 1 }
  if st.found.any (·.property == name) then st
  else
    let (start, events) := pathTo st.parent st.parent.size s []
    { st with found := st.found ++ [{ property := name, start, events := events ++ tail, last }] }

/-- Count one more state or step to which the property `name` applies.

upstream: none (the explorer is ours) -/
def Search.count {S E : Type} [BEq S] [Hashable S] (st : Search S E) (name : String) :
    Search S E :=
  { st with applicable := match st.applicable.lookup name with
    | some n => st.applicable.map fun (k, v) => if k == name then (k, n + 1) else (k, v)
    | none => st.applicable ++ [(name, 1)] }

/-- Check the state properties of `s`, which the search has just recorded.

upstream: none (the explorer is ours) -/
def Search.checkState {S E : Type} [BEq S] [Hashable S] (props : List (Property S E))
    (st : Search S E) (s : S) : Search S E :=
  props.foldl (init := st) fun st p =>
    let st := if p.applies s then st.count p.name else st
    if p.state s then st else st.violate p.name s [] s

/-- Record `s` as newly seen, reached from `from?`, unless the limit on states is reached.
Returns the new search and whether `s` was added.

upstream: none (the explorer is ours) -/
def Search.add {S E : Type} [BEq S] [Hashable S] (props : List (Property S E))
    (maxStates : Nat) (st : Search S E) (s : S) (from? : Option (S × E)) : Search S E × Bool :=
  if st.parent.contains s then (st, false)
  else if st.parent.size ≥ maxStates then ({ st with truncated := true }, false)
  else (Search.checkState props { st with parent := st.parent.insert s from? } s, true)

/-- Check the step `e` from `s`, which the search has recorded, to `t`.

upstream: none (the explorer is ours) -/
def Search.checkStep {S E : Type} [BEq S] [Hashable S] (props : List (Property S E))
    (st : Search S E) (s : S) (e : E) (t : S) : Search S E :=
  props.foldl (init := st) fun st p =>
    let st := if p.stepApplies s e t then st.count p.name else st
    if p.step s e t then st else st.violate p.name s [e] t

/-- Take the steps `steps` from `s`: check each and add the state it leads to, until the limit on
states is reached. Returns the search and `out` with the new states.

upstream: none (the explorer is ours) -/
def Search.expand {S E : Type} [BEq S] [Hashable S] (props : List (Property S E))
    (maxStates : Nat) (s : S) : List (E × S) → Search S E → Array S → Search S E × Array S
  | [], st, out => (st, out)
  | (e, t) :: steps, st, out =>
    if st.truncated then (st, out)
    else
      let (st, added) := Search.add props maxStates (st.checkStep props s e t) t (some (s, e))
      Search.expand props maxStates s steps st (if added then out.push t else out)

/-- Expand every state of `frontier`: check each step from it and add each new state.
Returns the search and the next frontier.

upstream: none (the explorer is ours) -/
def Search.layer {S E : Type} [BEq S] [Hashable S] (sys : System S E)
    (props : List (Property S E)) (maxStates : Nat) (st : Search S E) (frontier : Array S) :
    Search S E × Array S :=
  frontier.foldl (init := (st, #[])) fun (st, out) s =>
    if st.truncated then (st, out) else Search.expand props maxStates s (sys.next s) st out

/-- Run `depth` more layers from `frontier`.

upstream: none (the explorer is ours) -/
def Search.run {S E : Type} [BEq S] [Hashable S] (sys : System S E)
    (props : List (Property S E)) (maxStates : Nat) :
    Nat → Search S E → Array S → Search S E × Array S
  | 0, st, frontier => (st, frontier)
  | depth + 1, st, frontier =>
    if st.truncated || frontier.isEmpty then (st, frontier)
    else
      let (st, next) := Search.layer sys props maxStates st frontier
      Search.run sys props maxStates depth st next

/-- Explore the states of `sys` reachable within `depth` steps, seeing at most `maxStates`
distinct states, and check `props` on them.

upstream: none (the explorer is ours) -/
def explore {S E : Type} [BEq S] [Hashable S] (sys : System S E) (props : List (Property S E))
    (depth maxStates : Nat) : Result S E :=
  let (st, init) := sys.init.foldl (init := (({} : Search S E), (#[] : Array S)))
    fun (st, out) s =>
      let (st, added) := Search.add props maxStates st s none
      (st, if added then out.push s else out)
  let (st, frontier) := Search.run sys props maxStates depth st init
  -- Beyond the depth, nothing more is reachable when the states of the last layer have no
  -- successor outside what was seen; their steps, which the search did not check, must
  -- also satisfy the step properties for the result to hold at every depth.
  let exhausted := !st.truncated &&
    frontier.all fun s => (sys.next s).all fun (e, t) =>
      st.parent.contains t && props.all fun p => p.step s e t
  { states := st.parent.size, complete := !st.truncated, exhausted,
    violations := st.violations, counterexamples := st.found,
    applicable := props.map fun p => (p.name, (st.applicable.lookup p.name).getD 0) }

end PcmkVerif.Model.Explore
