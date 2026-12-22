-- SPDX-License-Identifier: GPL-2.0-or-later
import Std.Data.HashMap

/-!
# Trace validation

Whether a recorded run of the implementation is a run of a model: a *validator* pairs a
transition system (its kinds of events, and the transitions of each kind) with a monitor of
the trace, whose configuration records how much of the trace has been consumed and what it
has learned (for example which request of the trace is which request of the model). Every
transition must consume, in order, the observations it makes; a *skip* consumes observations
without a transition (for example a query, which changes nothing).

`search` looks for a sequence of transitions and skips that consumes the whole trace, depth first
and preferring the transitions whose `turn` the validator puts earlier, then configurations that
consumed more (and, among those, transitions that the validator `rank`s higher), within a limit
on the configurations it sees. When it finds one, it returns its *witness*: for every move, the
kind of event and the index of the transition among those `gen` gives, or the index of the skip.
`checkWitness` replays a witness and accepts only a run of the system that the monitor accepts;
`PcmkVerif.Proofs.Validate` proves that, so the search itself need not be trusted for an
acceptance. A rejection (nothing found) or an inconclusive result (the limit was reached) carries
the configuration that consumed the most, for triage.
-/

namespace PcmkVerif.Model.Validate

/-- A transition system (`kinds`, `gen`) with a monitor of a trace (`step`, `skip`, `done`).
`guide` lists the kinds that the search tries. It must name every kind of `kinds` that has a
transition the monitor allows: a rejection relies on that. (A kind it names outside `kinds`
would only be refused by the replay.) `enabled` decides whether a kind is one of `kinds`, for
the replay, which need not list them all. `progress` counts the observations a configuration has
consumed. `rank` orders the transitions from a configuration that consume as much: the search
tries those ranked higher first. It cannot turn an acceptance into a rejection or back: a
witness is still checked by the replay, and a rejection still means that the search saw every
configuration it can reach (through every transition `guide` names), whatever the order. It
can change which witness is found, how many configurations are seen before it, and so whether
the limit is reached first. `turn` goes before both: the search tries the transitions with a
higher turn before those with a lower one, even when these consume more; like `rank`, it only
orders the search.

upstream: none (the validator is ours) -/
structure Validator (S K E C : Type) where
  kinds : S → List K
  enabled : S → K → Bool
  gen : S → K → List (E × S)
  guide : C → S → List K
  step : C → S → E → S → Option C
  skip : C → S → List C
  done : C → S → Bool
  progress : C → Nat
  rank : C → S → E → S → Nat := fun _ _ _ _ => 0
  turn : C → S → E → S → Nat := fun _ _ _ _ => 1

/-- The transitions of the system from `s`.

upstream: none (the validator is ours) -/
def Validator.next {S K E C : Type} (v : Validator S K E C) (s : S) : List (E × S) :=
  (v.kinds s).flatMap (v.gen s)

/-- One move of a witness: the transition with index `index` of kind `kind`, or the skip
with index `index`.

upstream: none (the validator is ours) -/
inductive Move (K : Type) where
  | step (kind : K) (index : Nat)
  | skip (index : Nat)
  deriving Repr, BEq

/-- Replay a witness from state `s` and configuration `c`: every move must be a transition
of the system that the monitor allows (or a skip it offers), and the monitor must be done at
the end.

upstream: none (the validator is ours) -/
def checkWitness {S K E C : Type} (v : Validator S K E C) :
    S → C → List (Move K) → Bool
  | s, c, [] => v.done c s
  | s, c, .step k i :: w =>
    if v.enabled s k then
      match (v.gen s k)[i]? with
      | some (e, t) =>
        match v.step c s e t with
        | some c' => checkWitness v t c' w
        | none => false
      | none => false
    else false
  | s, c, .skip i :: w =>
    match (v.skip c s)[i]? with
    | some c' => checkWitness v s c' w
    | none => false

/-- The result of a search: a witness, or the configuration that consumed the most, with
the number of configurations seen.

upstream: none (the validator is ours) -/
inductive Outcome (S K C : Type) where
  | accepted (witness : List (Move K)) (configs : Nat)
  | rejected (furthest : S × C) (configs : Nat)
  | inconclusive (furthest : S × C) (configs : Nat)

/-- The moves from a configuration, with what they lead to, their turn
(`Validator.turn`; 1 for a skip) and their rank (`Validator.rank`; 0 for a skip).

upstream: none (the validator is ours) -/
def rankedSuccessors {S K E C : Type} (v : Validator S K E C) (x : S × C) :
    List (Move K × (S × C) × Nat × Nat) :=
  let (s, c) := x
  ((v.skip c s).zipIdx.map fun (c', i) => (Move.skip i, (s, c'), 1, 0)) ++
  (v.guide c s).flatMap fun k =>
    (v.gen s k).zipIdx.filterMap fun ((e, t), i) =>
      (v.step c s e t).map fun c' => (Move.step k i, (t, c'), v.turn c s e t, v.rank c s e t)

/-- The moves from a configuration, with what they lead to.

upstream: none (the validator is ours) -/
def successors {S K E C : Type} (v : Validator S K E C) (x : S × C) :
    List (Move K × (S × C)) :=
  (rankedSuccessors v x).map fun (m, y, _) => (m, y)

/-- Follow the parents of `x` back to the start (at most `fuel` of them), collecting the
moves.

upstream: none (the validator is ours) -/
def pathTo {X M : Type} [BEq X] [Hashable X] (parent : Std.HashMap X (Option (X × M))) :
    Nat → X → List M → List M
  | 0, _, acc => acc
  | fuel + 1, x, acc =>
    match parent.get? x with
    | some (some (p, m)) => pathTo parent fuel p (m :: acc)
    | _ => acc

/-- Insert into a list sorted by `key`, ascending (stable).

upstream: none (the validator is ours) -/
def insertBy {X : Type} (key : X → Nat) (x : X) : List X → List X
  | [] => [x]
  | y :: ys => if key x < key y then x :: y :: ys else y :: insertBy key x ys

/-- Insert into a list sorted by `key`, ascending in the order of pairs (stable).

upstream: none (the validator is ours) -/
def insertByPair {X : Type} (key : X → Nat × Nat) (x : X) : List X → List X
  | [] => [x]
  | y :: ys =>
    let (a, b) := key x
    let (a', b') := key y
    if a < a' || (a == a' && b < b') then x :: y :: ys else y :: insertByPair key x ys

/-- Search for a run that consumes the whole trace from `s0` and `c0`, seeing at most
`maxConfigs` configurations. Depth first: the moves of a configuration are pushed so that
those with the highest turn (`Validator.turn`) are tried first, and among those the one
consuming the most, among those consuming as much the one ranked
highest (`Validator.rank`), and among those ranked as high, the one `successors` lists first.

upstream: none (the validator is ours) -/
def search {S K E C : Type} [BEq S] [Hashable S] [BEq C] [Hashable C]
    (v : Validator S K E C) (s0 : S) (c0 : C) (maxConfigs : Nat) : Outcome S K C := Id.run do
  if v.done c0 s0 then return .accepted [] 1
  let mut parent : Std.HashMap (S × C) (Option ((S × C) × Move K)) := Std.HashMap.emptyWithCapacity
  parent := parent.insert (s0, c0) none
  let mut stack : Array (S × C) := #[(s0, c0)]
  let mut furthest := (s0, c0)
  for _ in [0:maxConfigs + 1] do
    match stack.back? with
    | none => return .rejected furthest parent.size
    | some x =>
      stack := stack.pop
      -- Sorted by progress and rank, the moves `successors` lists first last among equals, and
      -- then by turn (a stable sort). They are taken in the reverse order, the best first, so
      -- that of two moves to one configuration the better one counts, and then pushed so that
      -- the stack tries the best first.
      let sorted := (rankedSuccessors v x).reverse.foldl
        (fun acc m => insertByPair (fun m => (v.progress m.2.1.2, m.2.2.2)) m acc) []
      let next := sorted.foldl (fun acc m => insertBy (·.2.2.1) m acc) []
      let mut fresh : List (S × C) := []
      for (m, y, _) in next.reverse do
        if parent.contains y then continue
        if parent.size ≥ maxConfigs then return .inconclusive furthest parent.size
        parent := parent.insert y (some (x, m))
        if v.progress y.2 > v.progress furthest.2 then furthest := y
        if v.done y.2 y.1 then return .accepted (pathTo parent parent.size y []) parent.size
        fresh := y :: fresh
      stack := stack ++ fresh.toArray
  return .inconclusive furthest parent.size

end PcmkVerif.Model.Validate
