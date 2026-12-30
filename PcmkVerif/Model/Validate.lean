-- SPDX-License-Identifier: GPL-2.0-or-later
import PcmkVerif.Model.Explore
import Std.Data.HashMap
import Std.Data.HashSet

/-!
# Trace validation

Whether a recorded run of the implementation is a run of a model: a *validator* pairs a
transition system (its kinds of events, and the transitions of each kind) with a monitor of
the trace, whose configuration records how much of the trace has been consumed and what it
has learned (for example which request of the trace is which request of the model). Every
transition must consume, in order, the observations it makes; a *skip* consumes observations
without a transition (for example a query, which changes nothing).

A model's monitor defines its observations and their times, a configuration that extends
`Positions`, and the rest of its `Validator`: what a transition consumes, and which kinds the search
tries, in which order.

`search` looks for a sequence of transitions and skips that consumes the whole trace, depth first
and preferring the transitions whose `turn` the validator puts earlier, then configurations that
consumed more (and, among those, transitions that the validator `rank`s higher), within a limit
on the configurations it sees. When it finds one, it returns its *witness*: for every move, the
kind of event and the index of the transition among those `gen` gives, or the index of the skip.
`checkWitness` replays a witness and accepts only a run of the system that the monitor accepts;
`PcmkVerif.Proofs.Validate` proves that, so the search itself need not be trusted for an
acceptance. A rejection (nothing found) or an inconclusive result (the limit was reached) carries
the configuration that consumed the most, for triage.

A rejection relies on `Validator.guide` naming every kind of event that the monitor allows. When it
does, there is no run that the monitor accepts (`PcmkVerif.Proofs.Validate.search_rejected`). For the
attribute manager and the controllers that is proved (`guide_complete` in `PcmkVerif.Proofs.Attrd` and
`PcmkVerif.Proofs.Controld`).
`checkGuide` tests on a trace that it does, at every configuration the search can reach, and
`Validator.guideGapsAlong` at some of those that a witness goes through.
-/

namespace PcmkVerif.Model.Validate

/-- What is left of a list from each position on, the whole list first and the empty one last. They
share their ends, so together they take no more room than two lists.

upstream: none (the validator is ours) -/
def suffixes {O : Type} : List O → List (List O)
  | [] => [[]]
  | o :: os => (o :: os) :: suffixes os

/-- What is left of each sequence of a trace from each position on (`suffixes`), so that a monitor
need not walk a sequence of thousands of observations to where it is.

upstream: none (the validator is ours) -/
def allSuffixes {O : Type} (seqs : List (List O)) : Array (Array (List O)) :=
  (seqs.map fun seq => (suffixes seq).toArray).toArray

/-- What is left of sequence `j` from position `p` on, from `allSuffixes`: the sequence without its
first `p` (`PcmkVerif.Proofs.Validate.rest_eq_drop`).

upstream: none (the validator is ours) -/
def rest {O : Type} (all : Array (Array (List O))) (j p : Nat) : List O :=
  (all.getD j #[]).getD p []

/-- How far a monitor has consumed each sequence of a trace. The configuration of a model's monitor
extends it, and looks up the trace with the functions below, which take what is left of the
sequences from each position on (`allSuffixes`).

upstream: none (the validator is ours) -/
structure Positions where
  pos : List Nat
  deriving BEq, Hashable, Repr

namespace Positions

/-- What the monitor has not consumed yet of sequence `j`.

upstream: none (the validator is ours) -/
def rest {O : Type} (rests : Array (Array (List O))) (c : Positions) (j : Nat) : List O :=
  Validate.rest rests j (c.pos.getD j 0)

/-- The next observation of sequence `j`.

upstream: none (the validator is ours) -/
def head {O : Type} (rests : Array (Array (List O))) (c : Positions) (j : Nat) : Option O :=
  (c.rest rests j).head?

/-- Whether a step that began at `t`, or an observation at `t` that is consumed without one (a skip),
may be consumed now: no sequence still has an observation that happened, at the latest (`latest`),
more than a millisecond before.

upstream: none (the validator is ours) -/
def inOrder {O : Type} (rests : Array (Array (List O))) (latest : O → Nat) (c : Positions)
    (t : Nat) : Bool :=
  (List.range rests.size).all fun j => match c.head rests j with
    | some o => t ≤ latest o + 1
    | none => true

/-- Whether every sequence is consumed.

upstream: none (the validator is ours) -/
def finished {O : Type} (rests : Array (Array (List O))) (c : Positions) : Bool :=
  (List.range rests.size).all fun j => (c.head rests j).isNone

/-- How many observations the monitor has consumed.

upstream: none (the validator is ours) -/
def consumed (c : Positions) : Nat := c.pos.foldl (· + ·) 0

end Positions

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

/-- The configurations that a search has seen, each with the one it was reached from and the move
(none for the start).

upstream: none (the validator is ours) -/
abbrev Parents (S K C : Type) [BEq S] [Hashable S] [BEq C] [Hashable C] :=
  Std.HashMap (S × C) (Option ((S × C) × Move K))

/-- Add the configurations that the moves from `x` lead to, in the order of the list, to those seen:
`parent`, the one that consumed the most (`furthest`) and the new ones, the last first (`fresh`). Ends
the search at one where the monitor is done, or when it would see more than `maxConfigs`.

upstream: none (the validator is ours) -/
def addMoves {S K E C : Type} [BEq S] [Hashable S] [BEq C] [Hashable C]
    (v : Validator S K E C) (maxConfigs : Nat) (x : S × C) :
    List (Move K × (S × C) × Nat × Nat) → Parents S K C → S × C → List (S × C) →
      Except (Outcome S K C) (Parents S K C × (S × C) × List (S × C))
  | [], parent, furthest, fresh => .ok (parent, furthest, fresh)
  | (m, y, _) :: ms, parent, furthest, fresh =>
    if parent.contains y then addMoves v maxConfigs x ms parent furthest fresh
    else if parent.size ≥ maxConfigs then .error (.inconclusive furthest parent.size)
    else
      let parent := parent.insert y (some (x, m))
      if v.done y.2 y.1 then .error (.accepted (pathTo parent parent.size y []) parent.size)
      else
        let furthest := if v.progress y.2 > v.progress furthest.2 then y else furthest
        addMoves v maxConfigs x ms parent furthest (y :: fresh)

/-- The moves from a configuration in the order in which the search tries them, the best first: sorted
by progress and rank, the moves `successors` lists first last among equals, and then by turn (a
stable sort), and all that reversed. Of two moves to one configuration, the better one counts.

upstream: none (the validator is ours) -/
def orderedSuccessors {S K E C : Type} (v : Validator S K E C) (x : S × C) :
    List (Move K × (S × C) × Nat × Nat) :=
  let sorted := (rankedSuccessors v x).reverse.foldl
    (fun acc m => insertByPair (fun m => (v.progress m.2.1.2, m.2.2.2)) m acc) []
  (sorted.foldl (fun acc m => insertBy (·.2.2.1) m acc) []).reverse

/-- Go on with a search from the configurations still to expand (`stack`, the next one last),
expanding at most `fuel` of them.

upstream: none (the validator is ours) -/
def searchFrom {S K E C : Type} [BEq S] [Hashable S] [BEq C] [Hashable C]
    (v : Validator S K E C) (maxConfigs : Nat) :
    Nat → Parents S K C → S × C → Array (S × C) → Outcome S K C
  | 0, parent, furthest, _ => .inconclusive furthest parent.size
  | fuel + 1, parent, furthest, stack =>
    match stack.back? with
    | none => .rejected furthest parent.size
    | some x =>
      -- The new ones are pushed so that the stack tries the best first.
      match addMoves v maxConfigs x (orderedSuccessors v x) parent furthest [] with
      | .error o => o
      | .ok (parent, furthest, fresh) =>
        searchFrom v maxConfigs fuel parent furthest (stack.pop ++ fresh.toArray)

/-- Search for a run that consumes the whole trace from `s0` and `c0`, seeing at most
`maxConfigs` configurations. Depth first: the moves of a configuration are pushed so that
those with the highest turn (`Validator.turn`) are tried first, and among those the one
consuming the most, among those consuming as much the one ranked
highest (`Validator.rank`), and among those ranked as high, the one `successors` lists first.

upstream: none (the validator is ours) -/
def search {S K E C : Type} [BEq S] [Hashable S] [BEq C] [Hashable C]
    (v : Validator S K E C) (s0 : S) (c0 : C) (maxConfigs : Nat) : Outcome S K C :=
  if v.done c0 s0 then .accepted [] 1
  else searchFrom v maxConfigs (maxConfigs + 1)
    (Std.HashMap.emptyWithCapacity.insert (s0, c0) none) (s0, c0) #[(s0, c0)]

/-- What `Validator.guideAt` finds at one configuration: the kinds where the guide and the system
disagree (`gaps`), the kinds with a transition that the monitor allows (`allowed`), and the
configurations that the moves the search tries lead to (`next`).

upstream: none (a test of the validator) -/
structure GuideAt (S K C : Type) where
  gaps : List K
  allowed : List K
  next : List (S × C)

/-- Compare the guide with the system at one configuration. A gap is a kind with a transition
that the monitor allows which is one of `kinds` but not named by `guide` (the search would miss a
run), or which `guide` names though it is not one of `kinds` (no run of the system has it) or
`enabled` refuses it (the replay would refuse a witness).

upstream: none (a test of the validator) -/
def Validator.guideAt {S K E C : Type} [BEq K] (v : Validator S K E C) (s : S) (c : C) :
    GuideAt S K C :=
  let after (k : K) : List (S × C) := (v.gen s k).filterMap fun (e, t) =>
    (v.step c s e t).map (t, ·)
  let kinds := v.kinds s
  let guide := v.guide c s
  let tried := (guide.map fun k => (k, after k)).filter (!·.2.isEmpty)
  let missed := kinds.filter fun k => !guide.contains k && !(after k).isEmpty
  let foreign := (tried.map (·.1)).filter fun k => !(kinds.contains k && v.enabled s k)
  { gaps := missed ++ foreign, allowed := tried.map (·.1) ++ missed,
    next := (v.skip c s).map (s, ·) ++ tried.flatMap (·.2) }

/-- The gaps of the guide (`Validator.guideAt`) at every `every`-th configuration that a witness goes
through, from the first, for traces whose configurations are too many for `checkGuide`. A kind is
listed once for each configuration where it is a gap. That the guide has none there does not say
that it loses no run: another run may go elsewhere. A witness that the replay refuses is followed
up to the move that is none. (`at_` counts the moves so far.)

upstream: none (a test of the validator) -/
def Validator.guideGapsAlong {S K E C : Type} [BEq K] (v : Validator S K E C) (every : Nat)
    (at_ : Nat := 0) : S → C → List (Move K) → List K
  | s, c, w => (if at_ % every = 0 then (v.guideAt s c).gaps else []) ++ match w with
    | [] => []
    | .skip i :: w => match (v.skip c s)[i]? with
      | some c' => v.guideGapsAlong every (at_ + 1) s c' w
      | none => []
    | .step k i :: w => match (v.gen s k)[i]? with
      | some (e, t) => match v.step c s e t with
        | some c' => v.guideGapsAlong every (at_ + 1) t c' w
        | none => []
      | none => []

/-- What the run of a witness says of a property (`Explore.Property`): to how many of its states and
steps the property applies, how many violate it, and the first violation, as the number of moves up
to it (0: the start) and the configuration there. A state counts each time the run comes to it, and
a violation that lasts counts in every state until it ends.

upstream: none (the validator is ours) -/
structure Judged (C : Type) where
  name : String
  checked : Nat := 0
  violated : Nat := 0
  first : Option (Nat × C) := none

/-- Count one state or step: whether the property applies to it, and whether it holds there. As in an
exploration, a violation counts even where the property says that it does not apply.

upstream: none (the validator is ours) -/
def Judged.count {C : Type} (j : Judged C) (applies holds : Bool) (at_ : Nat) (c : C) : Judged C :=
  { j with
    checked := j.checked + applies.toNat, violated := j.violated + (!holds).toNat,
    first := if holds then j.first else j.first.or (some (at_, c)) }

/-- Judge properties on the run that a witness replays from `s`: every state but `s` itself, and every
step. A skip takes no step. A witness that the replay refuses is followed up to the move that is
none. (`at_` counts the moves so far.)

upstream: none (the validator is ours) -/
def Validator.judgeFrom {S K E C : Type} (v : Validator S K E C) :
    Nat → S → C → List (Move K) → List (Explore.Property S E × Judged C) →
      List (Explore.Property S E × Judged C)
  | _, _, _, [], js => js
  | at_, s, c, .skip i :: w, js => match (v.skip c s)[i]? with
    | some c' => v.judgeFrom (at_ + 1) s c' w js
    | none => js
  | at_, s, c, .step k i :: w, js => match (v.gen s k)[i]? with
    | some (e, t) => match v.step c s e t with
      | some c' => v.judgeFrom (at_ + 1) t c' w <| js.map fun (p, j) =>
          (p, (j.count (p.stepApplies s e t) (p.step s e t) (at_ + 1) c').count
            (p.applies t) (p.state t) (at_ + 1) c')
      | none => js
    | none => js

/-- Judge properties on the run that a witness replays from `s`, in every state and every step. This is
one run that explains the trace, not the only one: another may violate a property that this one does
not, or the other way round.

upstream: none (the validator is ours) -/
def Validator.judge {S K E C : Type} (v : Validator S K E C) (ps : List (Explore.Property S E))
    (s : S) (c : C) (w : List (Move K)) : List (Judged C) :=
  (v.judgeFrom 0 s c w (ps.map fun p =>
    (p, ({ name := p.name } : Judged C).count (p.applies s) (p.state s) 0 c))).map (·.2)

/-- The result of `checkGuide`: how many configurations it reached, whether these are all that
the search can reach, the gaps (`Validator.guideAt`) with where they are, and the kinds that had
a transition the monitor allows somewhere, one for each value of `tag`.

upstream: none (a test of the validator) -/
structure GuideCheck (S K C : Type) where
  configs : Nat
  complete : Bool
  gaps : List (K × S × C)
  allowed : List K

/-- Compare the guide with the system (`Validator.guideAt`) at every configuration that the search
can reach from `s0` and `c0`, up to `maxConfigs` of them, whether or not the trace is accepted.
When it is complete without a gap, the guide loses no run of this trace: by induction along a run
that the monitor allows, each configuration on it is reached, and so its next kind is
named. That is a test of the traces it is given, not a proof for others. `tag` groups the kinds to
report as allowed (their constructor, say), to see which kinds the test exercised.

upstream: none (a test of the validator) -/
def checkGuide {S K E C : Type} [BEq S] [Hashable S] [BEq C] [Hashable C] [BEq K]
    (v : Validator S K E C) (tag : K → Nat) (s0 : S) (c0 : C) (maxConfigs : Nat) :
    GuideCheck S K C := Id.run do
  let mut seen : Std.HashSet (S × C) := Std.HashSet.emptyWithCapacity.insert (s0, c0)
  let mut stack : List (S × C) := [(s0, c0)]
  let mut gaps : List (K × S × C) := []
  let mut allowed : List K := []
  for _ in [0:maxConfigs + 1] do
    match stack with
    | [] => return { configs := seen.size, complete := true, gaps, allowed }
    | (s, c) :: rest =>
      stack := rest
      let here := v.guideAt s c
      gaps := here.gaps.map (·, s, c) ++ gaps
      for k in here.allowed do
        unless allowed.any (tag · == tag k) do allowed := k :: allowed
      for y in here.next do
        if seen.contains y then continue
        if seen.size ≥ maxConfigs then
          return { configs := seen.size, complete := false, gaps, allowed }
        seen := seen.insert y
        stack := y :: stack
  return { configs := seen.size, complete := false, gaps, allowed }

end PcmkVerif.Model.Validate
