-- SPDX-License-Identifier: GPL-2.0-or-later
import PcmkVerif.Model.Election
import PcmkVerif.Model.Controld.Design

/-!
# The model of the elections against the design properties

The model `PcmkVerif.Model.Election` has four of the design properties that
`PcmkVerif.Model.Controld.Design` states of the elections, `designPreferred`, `designCpuKept`,
`designCounted` and `designWon` (theorems `design_*`), for every state of an election and every
message, reachable or not; `designWon` only where a node is active. It has steps for what they say
can happen (`can_*`, each by an example). What a controller does with an election
(`designReaction`, `designVoting`) is not compared here. These are facts about the model, and say
of Pacemaker only what the reading of the code in the properties does.
-/

namespace PcmkVerif.Proofs.Election

open PcmkVerif.Model
open PcmkVerif.Model.Election
open PcmkVerif.Model.Controld

/-- A standing in the words of the design properties. -/
def standingOf : Election.Standing → Design.Standing
  | .start => .toVote
  | .inProgress => .waiting
  | .lost => .lost
  | .won => .won

/-- A candidate in the words of the design properties. -/
def candidateOf (c : Election.Candidate) : Design.Candidate := ⟨c.version, c.cpu, c.name⟩

theorem design_preferred (a b : Election.Candidate) :
    Design.designPreferred (candidateOf a) (candidateOf b) (prefers a b = true) := by
  unfold Design.designPreferred prefers candidateOf
  repeat' split
  all_goals simp_all
  all_goals omega

/-! ## The processor time -/

/-- `u` is what was kept when the time was used last, at `lastUse` with `lastValue`. -/
theorem design_cpuKept (lastUse lastValue now actual : Nat) :
    Design.designCpuKept
      { lastUse, lastValue, now, actual,
        value := (getUptime { expires := lastUse + 2, value := lastValue } now actual).1 } := by
  unfold Design.designCpuKept getUptime
  by_cases h : now ≤ lastUse + 2
  · simp [h, Nat.not_lt.mpr h]
  · simp [h, Nat.lt_of_not_le h]

/-- What is kept after a use is what `design_cpuKept` starts from. -/
theorem getUptime_kept (u : Uptime) (now actual : Nat) :
    (getUptime u now actual).2 = { expires := now + 2, value := (getUptime u now actual).1 } := rfl

/-- The value is the one kept or the real one, so a model in which a node freely takes either has
every value that Pacemaker can use. -/
theorem getUptime_either (u : Uptime) (now actual : Nat) :
    (getUptime u now actual).1 = u.value ∨ (getUptime u now actual).1 = actual := by
  unfold getUptime
  by_cases h : u.expires < now <;> simp [h]

/-- A node can use a value for longer than the two seconds, if it uses it again in between. -/
theorem can_keep_cpu :
    let u := (getUptime {} 10 5).2
    let u := (getUptime u 12 7).2
    (getUptime u 14 9).1 = 5 := by decide

/-! ## Votes -/

/-- What a controller's election becomes by a message: the controller also forgets the votes when it
is told that it is to vote (`do_election_count_vote`). -/
def heard (self version : Nat) (r : Reading) (canWin : Bool) (active : Nat → Bool) (e : State)
    (peer : Nat) (m : Msg) : Counted :=
  let c := countVote self version r canWin active e peer m
  if c.result = some .start then { c with election := reset c.election } else c

/-- Whether a message is a no-vote. -/
def isNoVote : Msg → Bool
  | .vote .. => false
  | .noVote .. => true

/-- What a vote names as the feature set and the processor time of its sender. -/
def candidate (peer : Nat) : Msg → Election.Candidate
  | .vote _ version cpu => ⟨version, cpu, peer⟩
  | .noVote .. => ⟨0, 0, peer⟩

/-- What the step `heard` shows of a message. Whether it is recorded and whether the timer goes on
are read from the same step of a node that has no votes yet and whose timer runs. What becomes of the
votes that the node has does not show here: `heard_ends` and `heard_keeps` say that. -/
def seenCount (self version : Nat) (r : Reading) (canWin : Bool) (active : Nat → Bool) (e : State)
    (peer : Nat) (m : Msg) : Design.Counted :=
  let c := heard self version r canWin active e peer m
  let fresh := heard self version r canWin active { e with voted := none, timer := true } peer m
  { canWin, active := active self, noVote := isNoVote m, fromSelf := peer == self,
    own := (m.about peer).1 == self, current := (m.about peer).2 == e.count,
    senderActive := active peer,
    preferred := prefers ⟨version, r.cpu, self⟩ (candidate peer m),
    lostLately := e.lossSet && r.lossRecent,
    before := standingOf e.state, after := standingOf c.election.state,
    recorded := fresh.election.voted == some [peer], answered := c.answer.isSome,
    keepsCount := fresh.election.timer, lossNow := c.lossNow,
    result := c.result.map standingOf }

/-- A node that cannot take part loses by any message. -/
theorem countVote_barred {self version : Nat} {r : Reading} {canWin : Bool} {active : Nat → Bool}
    {e : State} {peer : Nat} {m : Msg} (h : canWin = false ∨ active self = false) :
    countVote self version r canWin active e peer m = lose e peer m := by
  rcases h with h | h <;> simp [countVote, h]

/-- What the vote of another node does to a node that can take part. -/
theorem countVote_peer {self version : Nat} {r : Reading} {active : Nat → Bool} {e : State}
    {peer round pv pc : Nat} (ha : active self = true) (hs : peer ≠ self) :
    countVote self version r true active e peer (.vote round pv pc) =
      if active peer = false then { election := e, result := some e.state, said := .outside }
      else if prefers ⟨version, r.cpu, self⟩ ⟨pv, pc, peer⟩ &&
          !(e.lossSet && r.lossRecent) then
        { election := { timeoutStop e with state := .start, lossSet := false },
          result := some .start, said := .pass, compared := true }
      else { lose e peer (.vote round pv pc) with
        said := if prefers ⟨version, r.cpu, self⟩ ⟨pv, pc, peer⟩ then .damped else .lost,
        compared := true } := by
  cases hp : active peer <;> simp only [countVote, Msg.about, ha, hp] <;> simp [hs]

/-- What a no-vote, or the node's own vote, does to a node that can take part. -/
theorem countVote_voice {self version : Nat} {r : Reading} {active : Nat → Bool} {e : State}
    {peer : Nat} {m : Msg} (ha : active self = true) (h : isNoVote m = true ∨ peer = self) :
    countVote self version r true active e peer m =
      if (m.about peer).1 = self ∧ (m.about peer).2 ≠ e.count then
        { election := e, result := some e.state }
      else if active peer = false then
        { election := e, result := some e.state, said := .outside }
      else if (m.about peer).1 ≠ self then { election := e, result := none }
      else if e.state = .inProgress then
        { election := record e peer, result := some e.state, said := .counted }
      else { election := e, result := some e.state, said := .ignored } := by
  cases m with
  | noVote owner round =>
    cases hp : active peer <;> by_cases ho : owner = self <;> simp [countVote, Msg.about, ha, hp, ho]
  | vote round pv pc =>
    have hs : peer = self := by simpa [isNoVote] using h
    subst hs
    simp [countVote, Msg.about, ha]

theorem design_counted (self version : Nat) (r : Reading) (canWin : Bool) (active : Nat → Bool)
    (e : State) (peer : Nat) (m : Msg) :
    Design.designCounted (seenCount self version r canWin active e peer m) := by
  unfold Design.designCounted Design.Counted.Loses Design.Counted.TakesUp seenCount heard
  by_cases hb : canWin = false ∨ active self = false
  · rw [countVote_barred hb, countVote_barred hb]
    rcases hb with hb | hb <;> simp [hb, lose, reset, standingOf]
  · obtain ⟨hw, ha⟩ : canWin = true ∧ active self = true := by simpa using hb
    subst hw
    by_cases hv : isNoVote m = true ∨ peer = self
    · rw [countVote_voice ha hv, countVote_voice ha hv]
      have hn : (m.about peer).1 ≠ self → isNoVote m = true := by
        cases m with
        | noVote => simp [isNoVote]
        | vote => simpa [Msg.about, isNoVote] using hv
      rcases hv with hv | hv <;> cases hp : active peer <;> by_cases ho : (m.about peer).1 = self <;>
        by_cases hc : (m.about peer).2 = e.count <;> cases hs : e.state <;>
        simp_all [reset, record, insertVoter, standingOf]
    · obtain ⟨hn, hs⟩ : isNoVote m = false ∧ peer ≠ self := by simpa using hv
      cases m with
      | noVote => simp [isNoVote] at hn
      | vote round pv pc =>
        rw [countVote_peer ha hs, countVote_peer ha hs]
        cases hp : active peer
        · cases hst : e.state <;> simp [ha, hs, hst, isNoVote, reset, standingOf]
        · simp only [candidate]
          generalize prefers ⟨version, r.cpu, self⟩ ⟨pv, pc, peer⟩ = q
          generalize (e.lossSet && r.lossRecent) = l
          cases q <;> cases l <;>
            simp [ha, hs, isNoVote, Msg.about, lose, reset, timeoutStop, standingOf]

/-- A node that loses or takes up a vote forgets the votes that it had, and its timer stops. -/
theorem heard_ends (self version : Nat) (r : Reading) (canWin : Bool) (active : Nat → Bool)
    (e : State) (peer : Nat) (m : Msg)
    (h : (seenCount self version r canWin active e peer m).Loses ∨
      (seenCount self version r canWin active e peer m).TakesUp) :
    (heard self version r canWin active e peer m).election.voted = none ∧
      (heard self version r canWin active e peer m).election.timer = false := by
  unfold Design.Counted.Loses Design.Counted.TakesUp seenCount at h
  unfold heard
  by_cases hb : canWin = false ∨ active self = false
  · rw [countVote_barred hb]
    simp [lose, reset]
  · obtain ⟨hw, ha⟩ : canWin = true ∧ active self = true := by simpa using hb
    subst hw
    obtain ⟨hn, hs, hp⟩ : isNoVote m = false ∧ peer ≠ self ∧ active peer = true := by
      rcases h with h | h <;> simp_all
    cases m with
    | noVote => simp [isNoVote] at hn
    | vote round pv pc =>
      rw [countVote_peer ha hs]
      generalize prefers ⟨version, r.cpu, self⟩ ⟨pv, pc, peer⟩ = q
      generalize (e.lossSet && r.lossRecent) = l
      cases q <;> cases l <;> simp [hp, lose, reset, timeoutStop]

/-- A message by which a node that waits for votes neither loses nor is to vote, and that is not
recorded, changes nothing: the votes stay, and the timer. -/
theorem heard_keeps (self version : Nat) (r : Reading) (canWin : Bool) (active : Nat → Bool)
    (e : State) (peer : Nat) (m : Msg) (hw : e.state = .inProgress)
    (hl : ¬ (seenCount self version r canWin active e peer m).Loses)
    (ht : ¬ (seenCount self version r canWin active e peer m).TakesUp)
    (hr : (seenCount self version r canWin active e peer m).recorded = false) :
    (heard self version r canWin active e peer m).election = e := by
  have hd := design_counted self version r canWin active e peer m
  have hrec : ¬ ((m.about peer).1 = self ∧ (m.about peer).2 = e.count ∧ active peer = true) := by
    intro ⟨ho, hc, hp⟩
    have := hd.2.2.2.2.2.2.mpr ⟨hl, by simp [seenCount, ho], by simp [seenCount, hc],
      by simp [seenCount, hp], by simp [seenCount, hw, standingOf]⟩
    simp [hr] at this
  clear hd hr
  unfold Design.Counted.Loses at hl
  unfold Design.Counted.TakesUp at ht
  simp only [seenCount] at hl ht
  obtain ⟨hc, ha⟩ : canWin = true ∧ active self = true := by
    constructor <;> (apply Classical.byContradiction; intro h; simp_all)
  subst hc
  unfold heard
  by_cases hv : isNoVote m = true ∨ peer = self
  · rw [countVote_voice ha hv]
    cases hp : active peer <;> by_cases ho : (m.about peer).1 = self <;>
      by_cases hn : (m.about peer).2 = e.count <;> first
        | (simp [ho, hn, hw]; done)
        | exact absurd ⟨ho, hn, hp⟩ hrec
  · obtain ⟨hn, hs⟩ : isNoVote m = false ∧ peer ≠ self := by simpa using hv
    cases m with
    | noVote => simp [isNoVote] at hn
    | vote round pv pc =>
      rw [countVote_peer ha hs]
      cases hp : active peer
      · simp [hw]
      · exfalso
        simp only [ha, hp, hn] at hl ht
        revert hl ht
        generalize prefers ⟨version, r.cpu, self⟩ (candidate peer (.vote round pv pc)) = q
        generalize (e.lossSet && r.lossRecent) = l
        cases q <;> cases l <;> simp [hs]

/-- A vote that is recorded joins those that the node has. -/
theorem heard_recorded (self version : Nat) (r : Reading) (active : Nat → Bool) (e : State)
    (peer : Nat) (m : Msg) (ha : active self = true) (hp : active peer = true)
    (h : isNoVote m = true ∨ peer = self) (ho : m.about peer = (self, e.count))
    (hs : e.state = .inProgress) :
    (heard self version r true active e peer m).election = record e peer := by
  simp [heard, countVote_voice ha h, ho, hp, hs]

/-- What starts the two seconds after a loss also sets the time of the last loss, from any state. -/
theorem loss_set (self version : Nat) (r : Reading) (canWin : Bool) (active : Nat → Bool)
    (e : State) (peer : Nat) (m : Msg)
    (h : (countVote self version r canWin active e peer m).lossNow = true) :
    (countVote self version r canWin active e peer m).election.lossSet = true := by
  by_cases hb : canWin = false ∨ active self = false
  · simp [countVote_barred hb, lose]
  · obtain ⟨hw, ha⟩ : canWin = true ∧ active self = true := by simpa using hb
    subst hw
    by_cases hv : isNoVote m = true ∨ peer = self
    · rw [countVote_voice ha hv] at h
      repeat' split at h
      all_goals simp at h
    · obtain ⟨hn, hs⟩ : isNoVote m = false ∧ peer ≠ self := by simpa using hv
      cases m with
      | noVote => simp [isNoVote] at hn
      | vote round pv pc =>
        rw [countVote_peer ha hs] at h ⊢
        revert h
        generalize prefers ⟨version, r.cpu, self⟩ ⟨pv, pc, peer⟩ = q
        generalize (e.lossSet && r.lossRecent) = l
        cases active peer <;> cases q <;> cases l <;> simp [lose]

/-- A new vote forgets the answers to the one before, and its answers name it by a new number. -/
theorem vote_anew (e : State) (version : Nat) (r : Reading) :
    (vote e version r true).1.voted = none ∧ (vote e version r true).1.timer = true ∧
      (vote e version r true).1.state = .inProgress ∧
      (vote e version r true).2 = some (.vote (vote e version r true).1.count version r.cpu) ∧
      (vote e version r true).1.count ≠ e.count := by
  simp [vote, reset]

/-- The vote of a node that left no longer counts. -/
theorem can_forget_voter : (remove { voted := some [1, 2] } 1).voted = some [2] := by decide

/-- All nodes that are left can lose at the same time. Of three nodes, 1 and 2 lost to node 0 a
moment ago, which then left, before either took it for the DC (else they would forget the loss,
`clearDampening`). Both voted since; each gets the vote of the other, and node 1, though preferred,
answers with a no-vote. -/
theorem can_all_lose :
    let lately : Reading := { cpu := 5, lossRecent := true }
    let e : State := { state := .inProgress, count := 1, timer := true, lossSet := true }
    let active := fun n => n != 0
    prefers ⟨0, 5, 1⟩ ⟨0, 5, 2⟩ = true ∧
      (countVote 1 0 lately true active e 2 (.vote 1 0 5)).election.state = .lost ∧
      (countVote 1 0 lately true active e 2 (.vote 1 0 5)).answer = some (.noVote 2 1) ∧
      (countVote 2 0 lately true active e 1 (.vote 1 0 5)).election.state = .lost := by decide

/-- The late vote of a node that has left still has a node told that it lost, or that it is to
vote. -/
theorem can_tell_old_result :
    let r : Reading := { cpu := 5 }
    (countVote 1 0 r true (· != 0) { state := .lost } 0 (.vote 1 0 9)).result = some .lost ∧
      (countVote 1 0 r true (· != 0) {} 0 (.vote 1 0 9)).result = some .start := by decide

/-! ## Winning -/

/-- Another moment to count: enough votes. One node at least is active (upstream, a node with a table
that is empty wins when none is, not even itself). -/
theorem design_won (e : State) (electing : Bool) (active : Nat) (h : 0 < active) :
    Design.designWon
      { timeout := false, electing, answers := (e.voted.getD []).length, active,
        wins := electing && (check e active).2 } := by
  cases hv : e.voted with
  | none => simp [Design.designWon, check, hv]
  | some voted =>
    by_cases hl : active ≤ voted.length
    · have : 0 < voted.length := by omega
      cases electing <;> simp [Design.designWon, check, hv, hl, this]
    · cases electing <;> simp [Design.designWon, check, hv, hl]

/-- A node that wins, by the count or by the time, has won and starts from nothing. -/
theorem check_won (e : State) (active : Nat) (h : (check e active).2 = true) :
    (check e active).1 = complete e ∧ (complete e).state = .won ∧ (complete e).voted = none ∧
      (complete e).timer = false := by
  refine ⟨?_, rfl, rfl, rfl⟩
  unfold check at *
  split at h
  · simp at h
  · split at h <;> simp_all

/-- A node wins as soon as it has as many votes as nodes are active; `check` is not told which nodes
these are. -/
theorem can_win_by_number :
    (check { state := .inProgress, voted := some [1, 2] } 2).2 = true := by decide

end PcmkVerif.Proofs.Election
