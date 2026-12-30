-- SPDX-License-Identifier: GPL-2.0-or-later
/-!
# Elections (`lib/cluster/election.c`)

The elections that the controllers hold for the DC and the attribute managers for the writer: what
one node does with its own candidacy and with the votes and no-votes that it gets. What a daemon
does with the result is in the model of that daemon. The controllers (`PcmkVerif.Model.Controld`)
use this one; the model of the attribute manager has its own, simpler one.

A node is a number, and the order of the numbers is that of the names (`strcasecmp`). Feature
sets are numbers too, in the order of `compare_version`.

**Time.** A state holds no time, so that a cluster of nodes can have finitely many states. What
depends on the time is an argument of the step (`Reading`): the processor time that the node uses,
which may be an old value (`getUptime`, called when the node votes and when it compares itself with
another active node that voted, and at no other time), and whether its last loss is recent.

Left out: the detection of election storms, which logs and writes a blackbox and changes nothing
else; messages that are not well formed; a failure of `getrusage`; a timeout of zero, with which the
timer would never start (`vote` always starts it); a change of the timeout while the timer runs, which
starts it anew; and the overflow of the number of votes.
-/

namespace PcmkVerif.Model.Election

/-- A node, by index; a lower one has a name that sorts first.

upstream: none (the model's names of the nodes) -/
abbrev NodeId := Nat

/-- Where the node's own part in the last election stands. `start` is also that of a node that has
taken part in none.

upstream: include/crm/cluster/election_internal.h:election_result @ Pacemaker-2.1.11 (without
`election_error`, which is only returned, never stored) -/
inductive Standing where
  | start | inProgress | lost | won
  deriving BEq, Hashable, Repr, DecidableEq

/-- An election object.

* `state`, `count`: `state` and `count`, the number of the node's last vote;
* `voted`: the nodes in the table `voted`, sorted; none when there is no table;
* `timer`: whether `timeout` runs;
* `lossSet`: whether `last_election_loss` is set.

upstream: lib/cluster/election.c:election_s @ Pacemaker-2.1.11 -/
structure State where
  state : Standing := .start
  count : Nat := 0
  voted : Option (List NodeId) := none
  timer : Bool := false
  lossSet : Bool := false
  deriving BEq, Hashable, Repr, DecidableEq

/-- A message of an election: a vote for its sender, or the answer to the vote number `round` of
`owner`, a no-vote. (The version that a no-vote carries is not used.)

upstream: lib/cluster/election.c:vote @ Pacemaker-2.1.11 -/
inductive Msg where
  | vote (round version cpu : Nat)
  | noVote (owner : NodeId) (round : Nat)
  deriving BEq, Hashable, Repr, DecidableEq

/-- What the time decides in one step: the processor time that the node uses for itself, and
whether at most `LOSS_DAMPEN` seconds have passed since its last loss (used only if there is one).

upstream: none (the model's view of the time, see above) -/
structure Reading where
  cpu : Nat := 0
  lossRecent : Bool := false
  deriving BEq, Hashable, Repr, DecidableEq

/-! ## The processor time -/

/-- The value that `get_uptime` keeps, and until when (in whole seconds).

upstream: lib/cluster/election.c:get_uptime @ Pacemaker-2.1.11 (its static variables) -/
structure Uptime where
  expires : Nat := 0
  value : Nat := 0
  deriving BEq, Repr, DecidableEq

/-- The processor time that a node uses at the time `now`, when it really used `actual`: the value
that was kept, if that has not expired, and what is kept from now on, for two more seconds.

upstream: lib/cluster/election.c:get_uptime @ Pacemaker-2.1.11 (with `STORM_INTERVAL`) -/
def getUptime (u : Uptime) (now actual : Nat) : Nat × Uptime :=
  let value := if u.expires < now then actual else u.value
  (value, { expires := now + 2, value })

/-! ## The comparison -/

/-- What decides between two nodes.

upstream: lib/cluster/election.c:election_count_vote @ Pacemaker-2.1.11 (what it compares) -/
structure Candidate where
  version : Nat
  cpu : Nat
  name : NodeId
  deriving Repr, DecidableEq

/-- Whether node `self` is preferred to node `peer`, whose vote it has.

upstream: lib/cluster/election.c:election_count_vote @ Pacemaker-2.1.11 (and `compare_age`) -/
def prefers (self peer : Candidate) : Bool :=
  if peer.version < self.version then false
  else if self.version < peer.version then true
  else if self.cpu < peer.cpu then false
  else if peer.cpu < self.cpu then true
  else !(peer.name < self.name)

/-! ## The election object -/

/-- Stop the timer and forget the votes.

upstream: lib/cluster/election.c:election_reset @ Pacemaker-2.1.11 -/
def reset (e : State) : State := { e with timer := false, voted := none }

/-- Stop the timer.

upstream: lib/cluster/election.c:election_timeout_stop @ Pacemaker-2.1.11 -/
def timeoutStop (e : State) : State := { e with timer := false }

/-- Forget the vote of a node that left.

upstream: lib/cluster/election.c:election_remove @ Pacemaker-2.1.11 -/
def remove (e : State) (peer : NodeId) : State := { e with voted := e.voted.map (·.erase peer) }

/-- Forget the last loss.

upstream: lib/cluster/election.c:election_clear_dampening @ Pacemaker-2.1.11 -/
def clearDampening (e : State) : State := { e with lossSet := false }

/-- The node wins. (The caller is to do what its callback does.)

upstream: lib/cluster/election.c:election_complete @ Pacemaker-2.1.11 (also what
`election_timer_cb` does) -/
def complete (e : State) : State := reset { e with state := .won }

/-- The node votes for itself, unless it is no active member: the election afterwards and the
message to all.

upstream: lib/cluster/election.c:election_vote @ Pacemaker-2.1.11 -/
def vote (e : State) (version : Nat) (r : Reading) (active : Bool) : State × Option Msg :=
  if active then
    ({ reset e with state := .inProgress, count := e.count + 1, timer := true },
      some (.vote (e.count + 1) version r.cpu))
  else (e, none)

/-- Whether the node wins as enough nodes answered, where `active` nodes are active members; the
election afterwards, and whether it won.

upstream: lib/cluster/election.c:election_check @ Pacemaker-2.1.11 -/
def check (e : State) (active : Nat) : State × Bool :=
  match e.voted with
  | none => (e, false)
  | some voted => if active ≤ voted.length then (complete e, true) else (e, false)

/-- Insert a node into a sorted list of distinct nodes.

upstream: none (canonical form of the model's sets) -/
def insertVoter (n : NodeId) : List NodeId → List NodeId
  | [] => [n]
  | m :: ms => if n < m then n :: m :: ms else if n == m then m :: ms else m :: insertVoter n ms

/-- Count the vote or no-vote of `peer` for the node itself.

upstream: lib/cluster/election.c:record_vote @ Pacemaker-2.1.11 -/
def record (e : State) (peer : NodeId) : State :=
  { e with voted := some (insertVoter peer (e.voted.getD [])) }

/-- What the node logs of a message that it processed: `ignored`, as it holds no election; `counted`,
as a voice for itself; `outside`, as the sender is no active member; and how it judges the vote of
another: `pass`, `damped` (it is preferred, but lost recently) or `lost`. Nothing (`silent`) of a
message that is superseded, and of a no-vote to the vote of another, which is an error (upstream
warns of it, which is left out).

upstream: lib/cluster/election.c:election_count_vote @ Pacemaker-2.1.11 (its log messages) -/
inductive Said where
  | silent | ignored | counted | outside | pass | damped | lost
  deriving BEq, Repr, DecidableEq

/-- What processing a message did.

* `election`: the election afterwards; `result`: what the caller is told, none for an error;
* `answer`: the no-vote to the sender, if it gets one;
* `lossNow`: whether `last_election_loss` is now the time of this step;
* `said`: what it logs; `compared`: whether it compared the processor times (`compare_age`).

upstream: lib/cluster/election.c:election_count_vote @ Pacemaker-2.1.11 (its effects) -/
structure Counted where
  election : State
  result : Option Standing
  answer : Option Msg := none
  lossNow : Bool := false
  said : Said := .silent
  compared : Bool := false
  deriving Repr, DecidableEq

/-- The nodes that the message is about: who voted, and for the number of which vote.

upstream: lib/cluster/election.c:parse_election_message @ Pacemaker-2.1.11 (`election_owner` and
`election_id`) -/
def Msg.about (peer : NodeId) : Msg → NodeId × Nat
  | .vote round .. => (peer, round)
  | .noVote owner round => (owner, round)

/-- The node loses to `peer`: it forgets the votes and answers with a no-vote.

upstream: lib/cluster/election.c:election_count_vote @ Pacemaker-2.1.11 (its end) -/
def lose (e : State) (peer : NodeId) (m : Msg) : Counted :=
  let (owner, round) := m.about peer
  { election := { reset e with state := .lost, lossSet := true }, result := some .lost,
    answer := some (.noVote owner round), lossNow := true,
    said := .lost }

/-- Node `self`, with the feature set `version`, processes the vote or no-vote `m` of `peer`, where
`active` says which nodes are active members and `canWin` whether it may win.

A message that changes nothing still returns where the node stands, but for a no-vote of an active
node to the vote of another, which is an error.

upstream: lib/cluster/election.c:election_count_vote @ Pacemaker-2.1.11 -/
def countVote (self : NodeId) (version : Nat) (r : Reading) (canWin : Bool)
    (active : NodeId → Bool) (e : State) (peer : NodeId) (m : Msg) : Counted :=
  let (owner, round) := m.about peer
  let unchanged : Counted := { election := e, result := some e.state }
  if !canWin || !active self then lose e peer m
  else if owner == self && round != e.count then unchanged -- superseded
  else if !active peer then { unchanged with said := .outside }
  else
    -- Its own vote, or a no-vote, is a voice for the node itself.
    let voice : Counted :=
      if owner != self then { election := e, result := none }
      else if e.state = .inProgress then
        { election := record e peer, result := some e.state, said := .counted }
      else { unchanged with said := .ignored }
    match m with
    | .noVote .. => voice
    | .vote _ peerVersion peerCpu =>
      if peer == self then voice
      else
        let preferred := prefers ⟨version, r.cpu, self⟩ ⟨peerVersion, peerCpu, peer⟩
        if preferred && !(e.lossSet && r.lossRecent) then
          { election := { timeoutStop e with state := .start, lossSet := false },
            result := some .start, said := .pass, compared := true }
        else { lose e peer m with said := if preferred then .damped else .lost, compared := true }

end PcmkVerif.Model.Election
