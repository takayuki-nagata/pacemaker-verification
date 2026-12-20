-- SPDX-License-Identifier: GPL-2.0-or-later
import PcmkVerif.Model.Cib.Cluster

/-!
# The replicated CIB: properties to explore

The statements of `PcmkVerif.Spec.Cib` about the copies of the CIB, decided on the states and
steps of `PcmkVerif.Model.Cib.Cluster` for the explorer: `agreementB` (`Spec.Cib.Agreement`,
of the state the primaries' digests lead to from every state where nothing is on its way) and
`joinHighestB` (`Spec.Cib.JoinHighest`, of every step in which a DC asks for a CIB to be
copied to all nodes). `PcmkVerif.Proofs.Cib` shows that each, where
it holds, establishes the statement.

**Settled.** The specification counts a cluster as settled only if nothing Pacemaker does by
itself would change a copy, its periodic comparison of the copies included. The model fires
the primary's timer for digests only within a budget (`ping`), so a state in which that budget
is spent and a ping would still repair a copy is not settled by that reading. `settledB`
therefore asks, besides `State.settled`, that one more round of digests of every primary,
taken by the model's own steps (`pingRound`), leaves every copy as it is. A round that does
not come to rest within its steps counts as changing nothing, so that such a state is checked
rather than passed over.

**Agreement after the repairs.** A state in which a round would still change a copy is not
settled, and the state the round leads to may lie beyond the budget of pings, so a
disagreement that only the round leaves behind would never be checked. `agreementB`
therefore checks, from every state where `State.settled` holds, the state that rounds of
digests lead to (`repair`: one round after another while a round changes a copy, at most one
more than the number of nodes), and agreement there if it is settled. A state still changing
after that many rounds is not settled and is not checked, nor is a cluster whose copies would
keep changing at every round (the specification says nothing of one that never settles).
-/

namespace PcmkVerif.Model.Cib

/-- The state reached from `s` by processing what is on its way, in at most `fuel` steps: at
each step the first event of `next` that orders a message or delivers one.

upstream: none (a run of the model, for the properties) -/
def quiet (bounds : Bounds) : Nat → State → State
  | 0, s => s
  | fuel + 1, s =>
    match (next bounds s).find? (fun (e, _) => match e.action with
      | .order _ => true
      | .deliver _ _ => true
      | _ => false) with
    | some (_, t) => quiet bounds fuel t
    | none => s

/-- Whether nothing is on its way: no running node has a message to send or to process.

upstream: none (a run of the model, for the properties) -/
def State.idle (s : State) : Bool :=
  s.nodes.all fun n => n.status != .running || (n.inbox.isEmpty && n.outbox.isEmpty)

/-- The state reached from `s` when the timer for digests of `n` fires: by the first `ping`
event of `n` in `next`, or none.

upstream: none (a run of the model, for the properties) -/
def pingOf (bounds : Bounds) (s : State) (n : NodeId) : Option State :=
  ((next bounds s).find? fun (e, _) => match e.action with
    | .ping m => m == n
    | _ => false).map (·.2)

/-- One more round of digests from `s`: the budget of pings raised by the number of running
primaries, the timer of each of them fired in the order of the nodes, and then every message
ordered and processed (within a number of steps that covers the ping, the answers and the
copies of every primary).

upstream: none (a run of the model, for the properties) -/
def pingRound (bounds : Bounds) (s : State) : State :=
  let ids := nodeIds bounds.nodes
  let primaries := ids.filter fun n => s.running n && (s.node n).primary
  let s := { s with budget := { s.budget with pings := s.budget.pings + primaries.length } }
  let s := primaries.foldl (fun s n => (pingOf bounds s n).getD s) s
  quiet bounds ((6 * bounds.nodes + 2) * (bounds.nodes + 1)) s

/-- Whether the cluster has settled in the sense of `Spec.Cib.Snapshot.settled`: `State.settled`,
and one more round of digests (`pingRound`) changes no copy. A round that does not come to
rest within its steps counts as changing nothing, so that such a state is checked rather than
passed over.

upstream: none (the model's notion of a settled cluster) -/
def settledB (bounds : Bounds) (s : State) : Bool :=
  s.settled && (let t := pingRound bounds s; !t.idle || t.cibs == s.cibs)

/-- Rounds of digests from `s`, at most `fuel`: one round after another while a round comes to
rest and changes a copy.

upstream: none (a run of the model, for the properties) -/
def repair (bounds : Bounds) : Nat → State → State
  | 0, s => s
  | fuel + 1, s =>
    let t := pingRound bounds s
    if t.idle && t.cibs != s.cibs then repair bounds fuel t else s

/-- The state that `agreementB` checks for `s`: what rounds of digests lead to, at most one more
than the number of nodes.

upstream: none (a run of the model, for the properties) -/
def repaired (bounds : Bounds) (s : State) : State :=
  repair bounds (bounds.nodes + 1) s

/-- `Spec.Cib.Agreement` for every part, decided: from a state where nothing is on its way, no
node is unjoined and no join is unfinished, the state the rounds of digests lead to, if it has settled, has the
running nodes of every part hold the same CIB.

upstream: none (the decision of a property of the specification) -/
def agreementB (bounds : Bounds) (s : State) : Bool :=
  !s.settled || !settledB bounds (repaired bounds s) || (repaired bounds s).agree

/-- The states `agreementB` says something of.

upstream: none (the decision of a property of the specification) -/
def agreementApplies (bounds : Bounds) (s : State) : Bool :=
  s.settled && settledB bounds (repaired bounds s)

/-- The request of a join to copy a CIB to all nodes that the step from `s` by `e` to `t` makes,
if it makes one: the DC's offers (the nodes with the versions they offered), and the version
of the CIB it asks to be copied, as it is in that step (that of the best offer's node, or the
DC's own). A finalize that starts the join again makes none. It reads the request from the
message the step appends to the DC's outbox, which relies on `finalize` sending exactly one.

upstream: daemons/controld/controld_join_dc.c:do_dc_join_finalize @ Pacemaker-2.1.11 (read
from the model's step: the DC's finalized join and the message it sent) -/
def joinSync (s : State) (e : Event) (t : State) : Option (List (NodeId × Version) × Version) :=
  match e.action with
  | .finalize d =>
    match (s.node d).join, (t.node d).join, (t.node d).outbox.getLast? with
    | some j, some j', some (_, m) =>
      if !j'.finalized then none
      else match m with
        | .syncToAll host => some (j.offered, (s.node host).cib.version)
        | .replace c => some (j.offered, c.version)
        | _ => none
    | _, _, _ => none
  | _ => none

/-- `Spec.Cib.JoinHighest`, decided on a step: if it asks for a CIB to be copied to all nodes,
that CIB's version is not lower than any version offered in the join.

upstream: none (the decision of a property of the specification) -/
def joinHighestB (s : State) (e : Event) (t : State) : Bool :=
  match joinSync s e t with
  | some (offered, asked) => offered.all fun (_, v) => compareVersions asked v != .lt
  | none => true

/-- The properties of the replicated CIB for its explorations, within `bounds`.

upstream: none (the properties of the exploration) -/
def properties (bounds : Bounds) : List (Explore.Property State Event) :=
  [{ name := "agreement", state := agreementB bounds, applies := agreementApplies bounds },
   { name := "join-highest", step := joinHighestB, applies := fun _ => false,
     stepApplies := fun s e t => (joinSync s e t).isSome }]

end PcmkVerif.Model.Cib
