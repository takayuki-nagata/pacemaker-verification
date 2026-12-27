-- SPDX-License-Identifier: GPL-2.0-or-later
import PcmkVerif.Model.Cib.Cluster

/-!
# The replicated CIB: properties to explore

The statements of `PcmkVerif.Spec.Cib` about the copies of the CIB, decided on the states and
steps of `PcmkVerif.Model.Cib.Cluster` for the explorer: `agreementB` (`Spec.Cib.Agreement`,
of the state the primaries' digests lead to from every state where nothing is on its way) and
`joinHighestB` (`Spec.Cib.JoinHighest`, of every step in which a node that a join asked for its
CIB copies it to all nodes). `PcmkVerif.Proofs.Cib` shows that each, where
it holds, establishes the statement.

Two more are decided that the specification does not have, expectations of this project
(`PcmkVerif.Model.Cib.Expect`): `notRolledBackB` (`expectNotRolledBack`, of every step in which a
node takes a copy of a peer's CIB) and `convergesB` (`expectConverges`, of every state where
nothing is on its way). `PcmkVerif.Proofs.CibExpect` shows the same of them.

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
each step the first event of `next` that delivers a message or orders one. (Only the kinds that do
are tried, as `next` makes the transitions of all others too.)

upstream: none (a run of the model, for the properties) -/
def quiet (bounds : Bounds) : Nat → State → State
  | 0, s => s
  | fuel + 1, s =>
    match ((kindsWith [] bounds s).filter fun
      | .order _ | .deliver _ => true
      | _ => false).findSome? (fun k => (gen s k).head?) with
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
  if enabled bounds s (.ping n) then (gen s (.ping n)).head?.map (·.2) else none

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
running nodes of every part hold the same CIB. (Whether it has settled takes another round, so it is
asked last, only where the CIBs differ.)

upstream: none (the decision of a property of the specification) -/
def agreementB (bounds : Bounds) (s : State) : Bool :=
  !s.settled || (let u := repaired bounds s; u.agree || !settledB bounds u)

/-- The states `agreementB` says something of.

upstream: none (the decision of a property of the specification) -/
def agreementApplies (bounds : Bounds) (s : State) : Bool :=
  s.settled && settledB bounds (repaired bounds s)

/-- The copy to all nodes that a join asked another node for and that the step from `s` by `e` to
`t` makes, if it makes one: the node asked processes the DC's request and takes its snapshot.
Returns the versions the running nodes of the DC's part held when the DC asked, less those of
nodes that have left since (recorded with the request, `Msg.syncToAll`), and the version of the
CIB copied, as it is copied. A copy the DC makes of its own CIB is not judged: the DC takes it
outside corosync's order (`Spec.Cib.JoinHighest` leaves it open).

upstream: daemons/based/based_messages.c:sync_our_cib @ Pacemaker-2.1.11 (the copy the node
asked makes, read from the model's step) -/
def joinSync (s : State) (e : Event) (_t : State) :
    Option (List (NodeId × Version) × Version) :=
  match e.action with
  | .deliver h (.msg _ (.syncToAll host held) _) =>
    if host == h then some (held, (s.node h).cib.version) else none
  | _ => none

/-- `Spec.Cib.JoinHighest`, decided on a step: if it copies to all nodes a CIB that a join asked
for, that CIB's version is not lower than any version the nodes of the part held when the DC
asked.

upstream: none (the decision of a property of the specification) -/
def joinHighestB (s : State) (e : Event) (t : State) : Bool :=
  match joinSync s e t with
  | some (held, asked) => held.all fun (_, v) => compareVersions asked v != .lt
  | none => true

/-- The copy that the step from `s` by `e` has a node take, if `Expect.expectNotRolledBack` says
something of it: the receiver, the sender (another node) and the copy, when the receiver's version
check takes the copy, and the sender runs in the receiver's part and its CIB is not lower than the
copy. A sender whose CIB is lower has started again since from an older CIB on its disk.

That the CIB is not lower stands for `Expect.Taken.ahead`, and holds in more cases: of a sender that
started again from a CIB on its disk with the version of the copy (without its status section) or has
counted up to it since, and of one that has taken the copy of a third node since. A violation may
come from these, so it has to be read; that there is none covers them too.

upstream: lib/cib/cib_ops.c:cib_process_replace @ Pacemaker-2.1.11 (the copy it takes, read from
the model's step) -/
def copyTaken (s : State) (e : Event) : Option (NodeId × NodeId × Cib) :=
  match e.action with
  | .deliver h (.msg src (.replace c) _) =>
    if src != h && replaceCheck (s.node h).cib.version c.version == .ok && s.running src &&
        (s.partOf h).contains src && compareVersions (s.node src).cib.version c.version != .lt
    then some (h, src, c) else none
  | _ => none

/-- `Expect.expectNotRolledBack`, decided on a step: if a node takes a copy (`copyTaken`), every
element that it held as the sender holds it now (or that neither held) is unchanged.

upstream: none (the decision of an expected property) -/
def notRolledBackB (s : State) (e : Event) (t : State) : Bool :=
  match copyTaken s e with
  | some (h, src, _) =>
    let before := (s.node h).cib.content
    let after := (t.node h).cib.content
    (before ++ after).all fun (k, _) =>
      lookup before k != lookup (s.node src).cib.content k || lookup after k == lookup before k
  | none => true

/-- `Expect.expectConverges` for every part, decided: from a state where nothing is on its way, no
node is unjoined and no join is unfinished, the state that rounds of digests lead to has the running
nodes of every part hold the same CIB. Unlike `agreementB`, it also judges a cluster that these
rounds do not bring to rest.

upstream: none (the decision of an expected property) -/
def convergesB (bounds : Bounds) (s : State) : Bool :=
  !s.settled || (repaired bounds s).agree

/-- The properties of the replicated CIB for its explorations, within `bounds`: those of the
specification, then the expected ones.

upstream: none (the properties of the exploration) -/
def properties (bounds : Bounds) : List (Explore.Property State Event) :=
  [{ name := "agreement", state := agreementB bounds, applies := agreementApplies bounds },
   { name := "join-highest", step := joinHighestB, applies := fun _ => false,
     stepApplies := fun s e t => (joinSync s e t).isSome },
   { name := "not-rolled-back", step := notRolledBackB, applies := fun _ => false,
     stepApplies := fun s e _ => (copyTaken s e).isSome },
   { name := "converges", state := convergesB bounds, applies := State.settled }]

end PcmkVerif.Model.Cib
