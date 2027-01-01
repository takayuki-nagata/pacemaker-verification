-- SPDX-License-Identifier: GPL-2.0-or-later
import PcmkVerif.Model.Controld
import PcmkVerif.Proofs.Election

/-!
# The model of a controller against the design properties

The model of one controller (`PcmkVerif.Model.Controld`) has the design properties of the join and
those on the states, the role of the DC, the inputs and the votes that
`PcmkVerif.Model.Controld.Design` states (theorems `design_*`, `phase_*` and `raised_*`), and it has
steps for what they say can happen (`can_*`, each by an example). `coverage/design/controld.json`
lists which theorems belong to which property, and what they leave open. These are facts about the
model, and say of Pacemaker only what the reading of the code in the properties does.

Most properties are about a single action or event, so the theorems are about the function of the
model for it, not about the whole step of the state machine that it is part of (`step`). A `seen*`
definition says what such a function shows in the words of a property. Many of them look at a node
whose queue is empty, or that has no actions left, so that what is there afterwards is new.
-/

namespace PcmkVerif.Proofs.Controld

open PcmkVerif.Model
open PcmkVerif.Model.Controld
open PcmkVerif.Model.Controld.Design (State Input Action Phase designTable)
open PcmkVerif.Model.Election (NodeId Reading)

/-! ## Small steps -/

@[simp] theorem map_n (s : Step) (f : Node → Node) : (s.map f).n = f s.n := rfl
@[simp] theorem map_out (s : Step) (f : Node → Node) : (s.map f).out = s.out := rfl
@[simp] theorem emit_n (s : Step) (e : Effect) : (s.emit e).n = s.n := rfl
@[simp] theorem emit_out (s : Step) (e : Effect) : (s.emit e).out = s.out ++ [e] := rfl

/-- The actions of an input come on top of those that are left. -/
theorem want_all (as : List Act) (n : Node) :
    as.foldl Node.want n = { n with acts := as.foldl (fun l a => addAct a l) n.acts } := by
  induction as generalizing n with
  | nil => rfl
  | cons a as ih => simp only [List.foldl_cons, ih]; rfl

/-! What a step logs changes nothing else, and is no concern of the design properties. -/

attribute [local simp] Node.say Step.say

section
variable (n : Node) (l : List Note)
@[simp] theorem log_self : (n.log l).self = n.self := rfl
@[simp] theorem log_feature : (n.log l).feature = n.feature := rfl
@[simp] theorem log_state : (n.log l).state = n.state := rfl
@[simp] theorem log_queue : (n.log l).queue = n.queue := rfl
@[simp] theorem log_acts : (n.log l).acts = n.acts := rfl
@[simp] theorem log_te : (n.log l).te = n.te := rfl
@[simp] theorem log_writes : (n.log l).writes = n.writes := rfl
@[simp] theorem log_woken : (n.log l).woken = n.woken := rfl
@[simp] theorem log_deferred : (n.log l).deferred = n.deferred := rfl
@[simp] theorem log_table : (n.log l).table = n.table := rfl
@[simp] theorem log_expectedDown : (n.log l).expectedDown = n.expectedDown := rfl
@[simp] theorem log_exited : (n.log l).exited = n.exited := rfl
@[simp] theorem log_staysDown : (n.log l).staysDown = n.staysDown := rfl
@[simp] theorem log_starting : (n.log l).starting = n.starting := rfl
@[simp] theorem log_dc : (n.log l).dc = n.dc := rfl
@[simp] theorem log_haveCib : (n.log l).haveCib = n.haveCib := rfl
@[simp] theorem log_dcName : (n.log l).dcName = n.dcName := rfl
@[simp] theorem log_election : (n.log l).election = n.election := rfl
@[simp] theorem log_dcTimer : (n.log l).dcTimer = n.dcTimer := rfl
@[simp] theorem log_integrationTimer : (n.log l).integrationTimer = n.integrationTimer := rfl
@[simp] theorem log_finalizationTimer : (n.log l).finalizationTimer = n.finalizationTimer := rfl
@[simp] theorem log_primary : (n.log l).primary = n.primary := rfl
@[simp] theorem log_quorum : (n.log l).quorum = n.quorum := rfl
@[simp] theorem log_peers : (n.log l).peers = n.peers := rfl
@[simp] theorem log_joinId : (n.log l).joinId = n.joinId := rfl
@[simp] theorem log_membershipId : (n.log l).membershipId = n.membershipId := rfl
@[simp] theorem log_peerSeq : (n.log l).peerSeq = n.peerSeq := rfl
@[simp] theorem log_highestSeq : (n.log l).highestSeq = n.highestSeq := rfl
@[simp] theorem log_best : (n.log l).best = n.best := rfl
@[simp] theorem log_failedSyncs : (n.log l).failedSyncs = n.failedSyncs := rfl
@[simp] theorem log_graph : (n.log l).graph = n.graph := rfl
@[simp] theorem log_query : (n.log l).query = n.query := rfl
@[simp] theorem log_syncs : (n.log l).syncs = n.syncs := rfl
@[simp] theorem log_records : (n.log l).records = n.records := rfl
@[simp] theorem log_active (p : NodeId) : (n.log l).active p = n.active p := rfl
@[simp] theorem log_activeCount : (n.log l).activeCount = n.activeCount := rfl
@[simp] theorem log_phase (p : NodeId) : (n.log l).phase p = n.phase p := rfl
@[simp] theorem log_phaseCount (ph : Phase) : (n.log l).phaseCount ph = n.phaseCount ph := rfl
end

/-! What a controller expects of the nodes, and writes of their states, changes nothing else either. -/

attribute [local simp] Node.expect Node.writeStates Node.stateSeen Node.noDowns

section
variable (n : Node) (f : FenceState → FenceState)
@[simp] theorem onFencing_self : (n.onFencing f).self = n.self := rfl
@[simp] theorem onFencing_feature : (n.onFencing f).feature = n.feature := rfl
@[simp] theorem onFencing_state : (n.onFencing f).state = n.state := rfl
@[simp] theorem onFencing_queue : (n.onFencing f).queue = n.queue := rfl
@[simp] theorem onFencing_acts : (n.onFencing f).acts = n.acts := rfl
@[simp] theorem onFencing_woken : (n.onFencing f).woken = n.woken := rfl
@[simp] theorem onFencing_deferred : (n.onFencing f).deferred = n.deferred := rfl
@[simp] theorem onFencing_table : (n.onFencing f).table = n.table := rfl
@[simp] theorem onFencing_expectedDown : (n.onFencing f).expectedDown = n.expectedDown := rfl
@[simp] theorem onFencing_notes : (n.onFencing f).notes = n.notes := rfl
@[simp] theorem onFencing_exited : (n.onFencing f).exited = n.exited := rfl
@[simp] theorem onFencing_staysDown : (n.onFencing f).staysDown = n.staysDown := rfl
@[simp] theorem onFencing_starting : (n.onFencing f).starting = n.starting := rfl
@[simp] theorem onFencing_dc : (n.onFencing f).dc = n.dc := rfl
@[simp] theorem onFencing_haveCib : (n.onFencing f).haveCib = n.haveCib := rfl
@[simp] theorem onFencing_dcName : (n.onFencing f).dcName = n.dcName := rfl
@[simp] theorem onFencing_election : (n.onFencing f).election = n.election := rfl
@[simp] theorem onFencing_dcTimer : (n.onFencing f).dcTimer = n.dcTimer := rfl
@[simp] theorem onFencing_integrationTimer : (n.onFencing f).integrationTimer = n.integrationTimer := rfl
@[simp] theorem onFencing_finalizationTimer : (n.onFencing f).finalizationTimer = n.finalizationTimer := rfl
@[simp] theorem onFencing_primary : (n.onFencing f).primary = n.primary := rfl
@[simp] theorem onFencing_quorum : (n.onFencing f).quorum = n.quorum := rfl
@[simp] theorem onFencing_peers : (n.onFencing f).peers = n.peers := rfl
@[simp] theorem onFencing_joinId : (n.onFencing f).joinId = n.joinId := rfl
@[simp] theorem onFencing_membershipId : (n.onFencing f).membershipId = n.membershipId := rfl
@[simp] theorem onFencing_peerSeq : (n.onFencing f).peerSeq = n.peerSeq := rfl
@[simp] theorem onFencing_highestSeq : (n.onFencing f).highestSeq = n.highestSeq := rfl
@[simp] theorem onFencing_best : (n.onFencing f).best = n.best := rfl
@[simp] theorem onFencing_failedSyncs : (n.onFencing f).failedSyncs = n.failedSyncs := rfl
@[simp] theorem onFencing_graph : (n.onFencing f).graph = n.graph := rfl
@[simp] theorem onFencing_query : (n.onFencing f).query = n.query := rfl
@[simp] theorem onFencing_syncs : (n.onFencing f).syncs = n.syncs := rfl
@[simp] theorem onFencing_records : (n.onFencing f).records = n.records := rfl
@[simp] theorem onFencing_writes : (n.onFencing f).writes = n.writes := rfl
@[simp] theorem onFencing_active (p : NodeId) : (n.onFencing f).active p = n.active p := rfl
@[simp] theorem onFencing_ids : (n.onFencing f).ids = n.ids := rfl
@[simp] theorem onFencing_phase (p : NodeId) : (n.onFencing f).phase p = n.phase p := rfl
@[simp] theorem onFencing_phaseCount (ph : Phase) : (n.onFencing f).phaseCount ph = n.phaseCount ph := rfl
@[simp] theorem onFencing_held : (n.onFencing f).te.bind (·.held) = n.te.bind (·.held) := by
  cases h : n.te <;> simp [Node.onFencing, h]
end

/-! ## The states -/

/-- The input `i` in the queue, alone. -/
def entry (i : Input) (data : Option (NodeId × Msg) := none) : Entry := { input := .input i, data }

/-- The actions that a change of the state from `last` by the input `i` leaves to be done, when none
were left. -/
def actsOf (last : State) (i : Input) : List Act :=
  let (next, acts) := designTable last i
  let l := (acts.map Act.table ++ haltActs last i).foldl (fun l a => addAct a l) []
  if next = last then l else
    let l := addAct (if next = .integration then .integrationStart else .integrationStop) l
    let l := addAct (if next = .finalizeJoin then .finalizationStart else .finalizationStop) l
    let l := if next ≠ .pending then addAct (.table .dcTimerStop) l else l
    if next = .recovery then addAct (.table .recover) l
    else if next ≠ .pending then l.filter (· ≠ .table .recover) else l

/-- What the look at the join leaves alone. -/
theorem checkCounts_keeps (n : Node) :
    n.checkCounts.acts = n.acts ∧ n.checkCounts.state = n.state ∧ n.checkCounts.dcName = n.dcName ∧
      n.checkCounts.primary = n.primary ∧ n.checkCounts.election = n.election ∧
      n.checkCounts.integrationTimer = n.integrationTimer ∧
      n.checkCounts.finalizationTimer = n.finalizationTimer ∧ n.checkCounts.dcTimer = n.dcTimer ∧
      n.checkCounts.dc = n.dc := by
  unfold Node.checkCounts Node.raise Node.push Node.raiseFirst
  repeat' split
  all_goals simp

theorem enter_keeps (n : Node) (last : State) :
    (n.enter last).state = n.state ∧ (n.enter last).dc = n.dc ∧
    (n.enter last).integrationTimer = n.integrationTimer ∧
    (n.enter last).finalizationTimer = n.finalizationTimer ∧ (n.enter last).dcTimer = n.dcTimer ∧
    (n.enter last).election.timer =
      (n.election.timer && (n.state = .election || last = .releaseDc)) ∧
    (n.state = .election ∨ n.state = .pending → (n.enter last).dcName = none) ∧
    (n.state = .pending → (n.enter last).primary = false) ∧
    (n.enter last).acts =
      (let next := n.state
       let l := addAct (if next = .integration then .integrationStart else .integrationStop) n.acts
       let l := addAct (if next = .finalizeJoin then .finalizationStart else .finalizationStop) l
       let l := if next ≠ .pending then addAct (.table .dcTimerStop) l else l
       if next = .recovery then addAct (.table .recover) l
       else if next ≠ .pending then l.filter (· ≠ .table .recover) else l) := by
  have hc := checkCounts_keeps
  cases h : n.state <;> by_cases hl : last = .releaseDc <;> by_cases hj : last = .finalizeJoin <;>
    simp [Node.enter, Node.writeNodes, Node.want, Node.unwant, Node.forgetDc, Election.timeoutStop, h, hl, hj, hc]

/-- The first timer actions of a set, done: whether a timer runs that ran or not (`runs`). -/
def after (acts : List Act) (stop begins : Act) (runs : Bool) : Bool :=
  acts.contains begins || (runs && !acts.contains stop)

/-- What the step `Node.take` shows of a change of the state by the input `i`. The timers of the
join and of a node without a DC are as the actions that it leaves have them, which come first. -/
def seenEntered (n : Node) (i : Input) : Design.Entered :=
  let m := n.take (entry i)
  { before := n.state, after := m.state, namesDc := m.dcName.isSome, cibSecondary := !m.primary,
    integrationTimer := after m.acts .integrationStop .integrationStart m.integrationTimer,
    finalizationTimer := after m.acts .finalizationStop .finalizationStart m.finalizationTimer,
    givesUp := m.acts.contains (.table .recover),
    electionTimerBefore := n.election.timer, electionTimer := m.election.timer,
    dcTimer := after m.acts (.table .dcTimerStop) (.table .dcTimerStart) m.dcTimer }

/-- The state and the actions after an input, when no action was left before. -/
theorem take_input (n : Node) (i : Input) (h : n.acts = []) :
    (n.take (entry i)).state = (designTable n.state i).1 ∧
      (n.take (entry i)).acts = actsOf n.state i := by
  simp only [Node.take, entry, List.foldl_nil, want_all, actsOf]
  by_cases hs : (designTable n.state i).1 = n.state
  · simp [hs, h]
  · simp only [hs, ite_false]
    refine ⟨(enter_keeps _ _).1, ?_⟩
    rw [(enter_keeps _ _).2.2.2.2.2.2.2.2]
    simp only [Node.say, Node.log, h]

/-- What the actions of a change of the state do to the timers, for all states and inputs. -/
theorem actsOf_timers (last : State) (i : Input) (h : (designTable last i).1 ≠ last)
    (a b c : Bool) :
    let next := (designTable last i).1
    (after (actsOf last i) .integrationStop .integrationStart a = decide (next = .integration)) ∧
    (after (actsOf last i) .finalizationStop .finalizationStart b =
      decide (next = .finalizeJoin)) ∧
    ((actsOf last i).contains (.table .recover) = decide (next = .recovery)) ∧
    (next ≠ .pending →
      after (actsOf last i) (.table .dcTimerStop) (.table .dcTimerStart) c = false) := by
  revert h a b c
  cases last <;> cases i <;> decide

theorem design_entered (n : Node) (i : Input) (h : n.acts = []) :
    Design.designEntered (seenEntered n i) := by
  intro hne
  obtain ⟨hs, ha⟩ := take_input n i h
  simp only [seenEntered] at hne ⊢
  have hne' : (designTable n.state i).1 ≠ n.state := by rw [← hs]; exact fun h => hne h.symm
  obtain ⟨t1, t2, t3, t4⟩ := actsOf_timers n.state i hne' (n.take (entry i)).integrationTimer
    (n.take (entry i)).finalizationTimer (n.take (entry i)).dcTimer
  have hk : ∃ m : Node, n.take (entry i) = m.enter n.state ∧ m.state = (designTable n.state i).1 ∧
      m.election = n.election := by
    refine ⟨{ n with
      state := (designTable n.state i).1,
      acts := ((designTable n.state i).2.map Act.table ++ haltActs n.state i).foldl
        (fun l a => addAct a l) [],
      notes := (n.say "fsa-input" [.word (inputName i), .word (stateName n.state)]).notes },
      ?_, rfl, rfl⟩
    · simp only [Node.take, entry, List.foldl_nil, want_all, h, hne', ite_false, Node.say, Node.log]
  obtain ⟨m, hm, hms, hme⟩ := hk
  obtain ⟨-, -, -, -, -, k1, k2, k3, -⟩ := enter_keeps m n.state
  rw [← hm] at k1 k2 k3
  rw [hms] at k1 k2 k3
  rw [ha, t1, t2, t3, hs, k1, hme]
  refine ⟨fun h => by simp [k2 h], fun h => by simp [k3 h], ?_, ?_, ?_, t4, ?_⟩ <;> simp

/-! ## The election -/

/-- The input that is raised, alone, in a queue that was empty; `fail`, which nothing raises, stands
for any other queue. -/
def raisedIn (queue : List Entry) : Option Input :=
  match queue with
  | [] => none
  | [{ input := .input i, data := none, acts := [] }] => some i
  | _ => some .fail

/-- What the step `doCount` shows, of a node that takes some node for the DC, whose CIB manager is
the primary and whose queue is empty: so it shows if these change. -/
def seenReaction (r : Reading) (src : NodeId) (m : Election.Msg) (n : Node) : Design.Reaction :=
  let after := (doCount r src m { n }).n
  { result := (Election.countVote n.self n.feature r (n.state ≠ .starting) n.active n.election src
      m).result.map Proofs.Election.standingOf,
    dc := n.dc, starting := n.state = .starting, raised := raisedIn after.queue,
    forgetsDc := after.dcName.isNone, cibSecondary := !after.primary }

theorem design_reaction (r : Reading) (src : NodeId) (m : Election.Msg) (n : Node)
    (hq : n.queue = []) (hp : n.primary = true) (hn : n.dcName.isSome = true) :
    Design.designReaction (seenReaction r src m n) := by
  unfold Design.designReaction seenReaction doCount
  obtain ⟨d, hn⟩ := Option.isSome_iff_exists.mp hn
  dsimp only
  generalize Election.countVote _ _ _ _ _ _ _ _ = c
  obtain ⟨e, res, ans, l⟩ := c
  cases ans <;> rcases res with _ | ⟨_ | _ | _ | _⟩ <;> cases hd : n.dc <;>
    by_cases hs : n.state = .starting <;>
    simp [Proofs.Election.standingOf, Node.raise, Node.push, raisedIn, Node.forgetDc, hs, hd, hq,
      hp, hn]

/-- What the step `doVote` shows, of a node whose queue is empty. -/
def seenVoting (r : Reading) (n : Node) : Design.Voting :=
  let s := doVote r { n }
  { state := n.state, started := !n.starting, dc := n.dc, active := n.active n.self,
    votes := s.out = [.send none (.election (.vote (n.election.count + 1) n.feature r.cpu))] ∧
      s.n.election = { n.election with
        state := .inProgress, count := n.election.count + 1, voted := none, timer := true },
    raised := raisedIn s.n.queue }

theorem design_voting (r : Reading) (n : Node) (hq : n.queue = []) :
    Design.designVoting (seenVoting r n) := by
  unfold Design.designVoting seenVoting doVote
  dsimp only
  generalize n.active n.self = a
  by_cases hb : (n.starting || n.state = .starting || n.state = .recovery || n.state = .stopping ||
      n.state = .terminate) = true
  · have hb' : n.starting = true ∨ n.state = .starting ∨ n.state = .recovery ∨ n.state = .stopping ∨
        n.state = .terminate := by simpa [or_assoc] using hb
    cases hd : n.dc <;> simp [hb, hb', Node.raise, Node.push, raisedIn, hq]
  · have hb' : ¬ (n.starting = true ∨ n.state = .starting ∨ n.state = .recovery ∨
        n.state = .stopping ∨ n.state = .terminate) := by simpa [or_assoc] using hb
    cases a <;> simp [hb, hb', Election.vote, Election.reset, raisedIn, hq]

/-! ## The checks of the join -/

/-- What the check of the join shows, of a DC whose queue is empty. -/
def seenCheck (n : Node) : Design.JoinCheck :=
  { state := n.state, sameMembership := n.membershipId = n.peerSeq,
    reported := !(n.highestSeq < n.peerSeq : Bool), welcomed := n.phaseCount .welcomed,
    integrated := n.phaseCount .integrated, finalized := n.phaseCount .finalized,
    haveCib := n.haveCib, raised := raisedIn (n.checkJoin n.state).1.queue }

theorem design_joinCheck (n : Node) (hq : n.queue = []) : Design.designJoinCheck (seenCheck n) := by
  unfold Design.designJoinCheck seenCheck Node.checkJoin
  by_cases hm : n.membershipId = n.peerSeq
  · refine ⟨by simp [hm], fun _ hs => ?_, fun _ hs => ?_⟩
    · dsimp only at hs ⊢
      by_cases hw : n.phaseCount .welcomed = 0 <;> simp [hm, hs, hw, Node.raiseFirst, raisedIn, hq]
    · dsimp only at hs ⊢
      cases hc : n.haveCib <;> by_cases h1 : n.phaseCount .welcomed = 0 <;>
        by_cases h2 : n.phaseCount .integrated = 0 <;>
        by_cases h3 : n.phaseCount .finalized = 0 <;>
        simp [hm, hs, hc, h1, h2, h3, Node.raise, Node.push, raisedIn, hq]
  · by_cases hh : n.highestSeq < n.peerSeq <;> simp [hm, hh, Node.raiseFirst, raisedIn, hq]

/-- What the look at the join before the scheduler shows, of a DC whose queue is empty. -/
def seenCount (n : Node) : Design.JoinCount :=
  { finalized := n.phaseCount .finalized, confirmed := n.phaseCount .confirmed,
    active := n.activeCount, sameMembership := n.membershipId = n.peerSeq,
    raised := raisedIn n.checkCounts.queue }

theorem design_joinCount (n : Node) (hq : n.queue = []) : Design.designJoinCount (seenCount n) := by
  unfold Design.designJoinCount seenCount Node.checkCounts
  dsimp only
  generalize n.phaseCount .finalized = f
  generalize n.phaseCount .confirmed = c
  generalize n.activeCount = a
  by_cases hf : 0 < f
  · simp [hf, raisedIn, hq]
  · by_cases h1 : c = a
    · simp [hf, h1, raisedIn, hq]
    · by_cases h2 : a < c
      · simp [hf, h1, h2, Node.raise, Node.push, raisedIn, hq]
      · have h3 : c < a := by omega
        by_cases hm : n.membershipId = n.peerSeq <;>
          simp [hf, h1, h2, h3, hm, Node.raiseFirst, raisedIn, hq]

/-! ## The end of the join -/

/-- What the step `doFinalize` shows, of a node with a transition graph (`design_waiting` has the
others). -/
def seenFinalizing (n : Node) : Design.Finalizing :=
  let s := doFinalize { n }
  { unanswered := n.phaseCount .welcomed, judged := n.finalizable,
    transitionDone := n.graph = .done,
    syncs := s.1.out.any fun | .syncFrom _ => true | _ => false, waits := s.2 }

theorem design_finalizing (n : Node) (hg : n.graph ≠ .gone) :
    Design.designFinalizing (seenFinalizing n) := by
  unfold Design.designFinalizing seenFinalizing doFinalize
  dsimp only
  by_cases h1 : n.phaseCount .welcomed = 0
  · by_cases h2 : n.finalizable = 0
    · simp [h1, h2]
    · have : 0 < n.finalizable := by omega
      cases h : n.graph <;> simp_all
  · simp [h1]

/-- What the steps `doFinalize` and `doHalt` show. -/
def seenWaiting (finalizes : Bool) (n : Node) : Design.Waiting :=
  let s := if finalizes then doFinalize { n } else doHalt { n }
  { finalizes, dc := n.dc, graph := n.graph, stops := s.2, undefined := s.1.out = [.undefined] }

theorem design_waiting (finalizes : Bool) (n : Node)
    (h : finalizes = true → n.phaseCount .welcomed = 0 ∧ 0 < n.finalizable) :
    Design.designWaiting (seenWaiting finalizes n) := by
  unfold Design.designWaiting seenWaiting
  cases finalizes
  · have ho : (doHalt { n }).1.out = [] := by unfold doHalt; dsimp only; split <;> rfl
    simp [ho]; simp [doHalt]
  · obtain ⟨h1, h2⟩ := h rfl
    have h2 : n.finalizable ≠ 0 := by omega
    cases hg : n.graph <;> simp [doFinalize, h1, h2, hg]

/-- What the state machine shows as it stops at the action `a`, with the message `data`: `n` is the
node as the action leaves it. `run_stopped` shows that it goes on as `goesOn` says. -/
def seenStopped (n : Node) (a : Act) (data : Option (NodeId × Msg)) : Design.Stopped :=
  let m := n.keep a data
  let entry : Entry := { input := .none, data, acts := addAct a n.acts }
  { asked := n.woken, starts := a = .start, message := data.isSome, goesOn := m.woken,
    kept := m.queue = n.queue ∧ m.acts = addAct a n.acts ∨ m.queue = n.queue ++ [entry] ∧ m.acts = [],
    waits := m.queue = n.queue ++ [entry] }

theorem design_stopped (n : Node) (a : Act) (data : Option (NodeId × Msg)) :
    Design.designStopped (seenStopped n a data) := by
  cases data <;> by_cases h : a = .start <;>
    simp [Design.designStopped, seenStopped, Node.keep, Node.want, h]

/-- After a stop the state machine begins anew, with the trigger cleared, or the step is over. -/
theorem run_stopped (r : Reading) (fuel : Nat) (data : Option (NodeId × Msg)) (s : Step) (a : Act)
    (rest : List Act) (h : s.n.acts = a :: rest)
    (hs : (act r data (s.map ({ · with acts := rest })) a).2 = true) :
    let m := (act r data (s.map ({ · with acts := rest })) a).1.map (·.keep a data)
    run r (fuel + 1) data s =
      if m.n.woken then run r fuel m.n.begin.1 (m.map fun n => n.begin.2) else m := by
  simp only [run, h, hs, Bool.not_true, Bool.false_eq_true, ite_false]

theorem design_dcWritten (n : Node) (quorum joined : Bool) :
    Design.designDcWritten
      { dc := n.dc, joined, quorumChanged := n.quorum != quorum,
        writes := (updateQuorum quorum joined { n }).out = [.writeDc] } := by
  unfold Design.designDcWritten updateQuorum
  cases n.dc <;> cases joined <;> cases n.quorum <;> cases quorum <;> simp

/-! ## The join, on the node that joins -/

theorem design_fromDc (n : Node) (src : NodeId) (h : n.acts = []) :
    Design.designFromDc
      { dc := n.dc, fromSelf := src == n.self, known := n.dcName.isSome,
        fromKnown := n.dcName == some src, taken := (n.updateDc src).2,
        asksAgain := (n.updateDc src).1.acts = [.table .query, .table .dcTimerStart] } := by
  unfold Design.designFromDc Node.updateDc
  dsimp only
  rcases hn : n.dcName with _ | d
  · cases hd : n.dc <;> by_cases hs : src = n.self <;>
      simp [hs, h, Node.want, addAct, Act.priority]
  · have hc : (d = src) = (src = d) := propext eq_comm
    cases hd : n.dc <;> by_cases hs : src = n.self <;> by_cases hk : d = src <;>
      simp_all [Node.want, addAct, Act.priority]

/-- A node that takes the sender of a message for the DC does so from then on, and nothing else
changes but what it logs, and what it expects of nodes. -/
theorem fromDc_taken (n : Node) (src : NodeId) (h : (n.updateDc src).2 = true) :
    ∃ l f, (n.updateDc src).1 = { (n.log l).onFencing f with dcName := some src } := by
  unfold Node.updateDc at *
  split
  · simp_all
  · exact ⟨_, _, rfl⟩

/-- The answer of the CIB manager is always for the last offer: the node forgets the query for an
earlier one (`query_forgotten`). `answered_out` has the request itself. -/
theorem design_offerAnswered (n : Node) (round : Nat) (v : Cib.Version) (known : Bool)
    (h : n.query = some round) :
    Design.designOfferAnswered
      { newer := false, known := n.dcName.isSome,
        requests := (answerQuery v known { n }).out.any fun
          | .send _ (.request ..) => true
          | _ => false } := by
  unfold Design.designOfferAnswered answerQuery
  cases hn : n.dcName <;> simp [h, hn]

/-- What a node sends as it learns the version of its CIB: the request to the node that it takes for
the DC, with the version and the round of the offer, or nothing. -/
theorem answered_out (n : Node) (round : Nat) (v : Cib.Version) (known : Bool)
    (h : n.query = some round) :
    (answerQuery v known { n }).out = match n.dcName with
      | some dc => [.send (some dc) (.request round v n.feature known)]
      | none => [] := by
  unfold answerQuery
  cases hn : n.dcName <;> simp [h, hn]

/-- A new offer replaces the query for the one before, whether it is taken or not. -/
theorem query_forgotten (n : Node) (src : NodeId) (round old : Nat) (h : old ≠ round) :
    (doAnswerOffer src round { n }).n.query ≠ some old := by
  unfold doAnswerOffer Node.updateDc
  dsimp only
  split <;> simp [Node.want, Ne.symm h]

/-- What the step `doAnswerVerdict` shows, of a node with no actions left. -/
def seenVerdict (n : Node) (src : NodeId) (round : Nat) (accepts : Bool) : Design.Verdict :=
  let s := doAnswerVerdict src round accepts { n }
  { accepts, dc := n.dc, fromSelf := src == n.self, taken := (n.updateDc src).2,
    confirms := s.out = [.send (some src) (.confirm round (n.te.bind (·.held)))],
    raised := raisedIn s.n.queue, staysDown := s.n.staysDown }

theorem design_verdict (n : Node) (src : NodeId) (round : Nat) (accepts : Bool)
    (hq : n.queue = []) (ha : n.acts = []) (hs : n.staysDown = false) :
    Design.designVerdict (seenVerdict n src round accepts) := by
  unfold Design.designVerdict seenVerdict doAnswerVerdict Node.updateDc
  cases accepts <;> cases hd : n.dc <;> by_cases hf : src = n.self <;>
    cases hn : n.dcName.any (· != src) <;>
    simp [hf, hd, hq, ha, hs, Node.raiseError, Node.raiseFirst, raisedIn, Node.want]

/-! ## What the join leaves alone -/

@[simp] theorem setPhase_dc (n : Node) (p : NodeId) (ph : Phase) :
    (n.setPhase p ph).dc = n.dc := rfl

@[simp] theorem setPhase_joinId (n : Node) (p : NodeId) (ph : Phase) :
    (n.setPhase p ph).joinId = n.joinId := rfl

@[simp] theorem setPhase_self (n : Node) (p : NodeId) (ph : Phase) :
    (n.setPhase p ph).self = n.self := rfl

theorem updateDc_dc (n : Node) (p : NodeId) : (n.updateDc p).1.dc = n.dc := by
  unfold Node.updateDc; split <;> rfl

theorem checkJoin_keeps (n : Node) (st : State) :
    (n.checkJoin st).1.dc = n.dc ∧ (n.checkJoin st).1.peers = n.peers ∧
      (n.checkJoin st).1.best = n.best ∧ (n.checkJoin st).1.joinId = n.joinId ∧
      (n.checkJoin st).1.acts = n.acts := by
  unfold Node.checkJoin Node.raise Node.push Node.raiseFirst
  repeat' split
  all_goals simp

theorem checkJoin_ids (n : Node) (st : State) : (n.checkJoin st).1.ids = n.ids := by
  unfold Node.checkJoin Node.raise Node.push Node.raiseFirst
  repeat' split
  all_goals rfl

theorem makeOffer_dc (u : Bool) (s : Step) (p : NodeId) : (makeOffer u s p).n.dc = s.n.dc := by
  unfold makeOffer; dsimp only; repeat' split
  all_goals rfl

theorem finalizeFor_dc (s : Step) (p : NodeId) : (finalizeFor s p).n.dc = s.n.dc := by
  unfold finalizeFor; repeat' split
  all_goals rfl

theorem fold_dc (f : Step → NodeId → Step) (h : ∀ s p, (f s p).n.dc = s.n.dc) (ps : List NodeId)
    (s : Step) : (ps.foldl f s).n.dc = s.n.dc := by
  induction ps generalizing s with
  | nil => rfl
  | cons p ps ih => rw [List.foldl_cons, ih, h]

/-! ## The role of the DC -/

theorem doCount_dc (r : Reading) (src : NodeId) (m : Election.Msg) (s : Step) :
    (doCount r src m s).n.dc = s.n.dc := by
  unfold doCount
  dsimp only
  generalize Election.countVote _ _ _ _ _ _ _ _ = c
  obtain ⟨e, res, ans, l⟩ := c
  cases ans <;> rcases res with _ | ⟨_ | _ | _ | _⟩ <;> cases hd : s.n.dc <;>
    by_cases hs : s.n.state = .starting <;> simp [Node.raise, Node.push, Node.forgetDc, hd, hs]

theorem doCheck_dc (s : Step) : (doCheck s).n.dc = s.n.dc := by
  unfold doCheck
  split
  · dsimp only [map_n]; split <;> rfl
  · rfl

theorem doVote_dc (r : Reading) (s : Step) : (doVote r s).n.dc = s.n.dc := by
  unfold doVote; dsimp only; repeat' split
  all_goals rfl

theorem doDcTimerStart_dc (s : Step) : (doDcTimerStart s).n.dc = s.n.dc := by
  unfold doDcTimerStart; dsimp only [map_n]; split <;> rfl

theorem doAnnounce_dc (s : Step) : (doAnnounce s).n.dc = s.n.dc := by
  unfold doAnnounce; split <;> rfl

theorem doAnswerOffer_dc (src : NodeId) (round : Nat) (s : Step) :
    (doAnswerOffer src round s).n.dc = s.n.dc := by
  have h := updateDc_dc { s.n with query := none } src
  unfold doAnswerOffer; dsimp only
  split <;> simpa [Node.want] using h

theorem doAnswerVerdict_dc (src : NodeId) (round : Nat) (accepts : Bool) (s : Step) :
    (doAnswerVerdict src round accepts s).n.dc = s.n.dc := by
  have h := updateDc_dc s.n src
  unfold doAnswerVerdict Node.raiseError Node.raiseFirst; dsimp only
  repeat' split
  all_goals first | rfl | simpa using h

theorem doOfferAll_dc (s : Step) : (doOfferAll s).n.dc = s.n.dc :=
  fold_dc _ (makeOffer_dc false) _ _

/-- To abort a transition leaves the role alone. -/
@[simp] theorem abort_dc (n : Node) (priority : Nat) (restart : Bool) :
    (n.abort priority restart).dc = n.dc := by
  unfold Node.abort; repeat' split
  all_goals rfl

/-- To abort a transition leaves the round of the join alone. -/
@[simp] theorem abort_joinId (n : Node) (priority : Nat) (restart : Bool) :
    (n.abort priority restart).joinId = n.joinId := by
  unfold Node.abort; repeat' split
  all_goals rfl

theorem doOfferOne_dc (asked : Option NodeId) (s : Step) : (doOfferOne asked s).n.dc = s.n.dc := by
  unfold doOfferOne; split
  · simp [checkJoin_keeps, fold_dc _ (makeOffer_dc true)]
  · dsimp only; split <;> simp [makeOffer_dc]

theorem doTakeRequest_dc (src : NodeId) (round : Nat) (v : Cib.Version) (f : Nat) (k : Bool)
    (s : Step) : (doTakeRequest src round v f k s).n.dc = s.n.dc := by
  unfold doTakeRequest; dsimp only; split <;> simp [checkJoin_keeps]

theorem doTakeConfirmation_dc (src : NodeId) (round : Nat) (held : Option Done) (s : Step) :
    (doTakeConfirmation src round held s).n.dc = s.n.dc := by
  unfold doTakeConfirmation; dsimp only; repeat' split
  all_goals rfl

theorem doHalt_dc (s : Step) (restart : Bool) : (doHalt s restart).1.n.dc = s.n.dc := by
  unfold doHalt; dsimp only; split <;> simp

theorem doFinalize_dc (s : Step) : (doFinalize s).1.n.dc = s.n.dc := by
  unfold doFinalize; dsimp only; repeat' split
  all_goals simp [checkJoin_keeps]

theorem updateQuorum_dc (q f : Bool) (s : Step) : (updateQuorum q f s).n.dc = s.n.dc := by
  unfold updateQuorum; dsimp only; split <;> rfl

/-- An action changes the role only if it is `takeOver` or `release`. -/
theorem act_dc (r : Reading) (data : Option (NodeId × Msg)) (s : Step) (a : Act) :
    (act r data s a).1.n.dc =
      if a = .table .takeOver then true else if a = .table .release then false else s.n.dc := by
  have count : (act r data s .count).1.n.dc = s.n.dc := by
    simp only [act]; split <;> first | rfl | exact doCount_dc ..
  have verdict : (act r data s (.table .answerVerdict)).1.n.dc = s.n.dc := by
    simp only [act]; split <;> first | rfl | exact doAnswerVerdict_dc ..
  have offer : (act r data s (.table .answerOffer)).1.n.dc = s.n.dc := by
    simp only [act]; split <;> first | rfl | exact doAnswerOffer_dc ..
  have request : (act r data s (.table .takeRequest)).1.n.dc = s.n.dc := by
    simp only [act]; split <;> first | rfl | exact doTakeRequest_dc ..
  have confirmation : (act r data s (.table .takeConfirmation)).1.n.dc = s.n.dc := by
    simp only [act]; split <;> first | rfl | exact doTakeConfirmation_dc ..
  cases a with
  | table a =>
    cases a <;> first
      | exact verdict
      | exact offer
      | exact request
      | exact confirmation
      | rfl
      | exact doVote_dc r s
      | exact doDcTimerStart_dc s
      | exact updateQuorum_dc _ _ (s.say "dc-recorded")
      | exact doOfferAll_dc s
      | exact doOfferOne_dc _ s
      | exact doFinalize_dc s
      | exact doAnnounce_dc s
  | count => exact count
  | check => exact doCheck_dc s
  | started => simp only [act]; split <;> rfl
  | halt => exact doHalt_dc s false
  | cancel => exact doHalt_dc _ true
  | _ => rfl

theorem take_dc (n : Node) (e : Entry) : (n.take e).dc = n.dc := by
  have hw : ∀ (as : List Act) (n : Node), (as.foldl Node.want n).dc = n.dc := by
    intro as; induction as with
    | nil => intro n; rfl
    | cons a as ih => intro n; rw [List.foldl_cons, ih]; rfl
  unfold Node.take
  dsimp only
  split
  · exact hw _ _
  · exact hw _ _
  · split
    · rw [(enter_keeps _ _).2.1]; exact hw _ _
    · exact hw _ _
  · split
    · exact ((enter_keeps _ _).2.1).trans (hw _ _)
    · exact hw _ _
  · split
    · rw [(enter_keeps _ _).2.1]; exact hw _ _
    · exact hw _ _
  · split
    · rw [hw]; exact hw _ _
    · rw [(enter_keeps _ _).2.1, hw]; exact hw _ _

/-- The actions of the table among one action. -/
def tabled : Act → List Action
  | .table a => [a]
  | _ => []

theorem design_role (r : Reading) (data : Option (NodeId × Msg)) (s : Step) (a : Act) :
    Design.designRole (tabled a) s.n.dc (act r data s a).1.n.dc := by
  rw [act_dc]
  unfold Design.designRole
  cases a with
  | table a => cases a <;> simp [tabled]
  | _ => simp [tabled]

/-! ## The phases of the join -/

/-- Changing the phase of a node that the controller knows. -/
theorem setPhase_phase (n : Node) (p q : NodeId) (ph : Phase) (h : p < n.peers.length) :
    (n.setPhase p ph).phase q = if q = p then nextPhase (n.phase p) ph else n.phase q := by
  unfold Node.setPhase Node.setPeer Node.phase
  by_cases hq : q = p
  · subst hq; simp [h]
  · simp [hq, Ne.symm hq]

@[simp] theorem setPhase_active (n : Node) (p q : NodeId) (ph : Phase) :
    (n.setPhase p ph).active q = n.active q := by
  unfold Node.setPhase Node.setPeer Node.active
  by_cases hq : p = q
  · subst hq
    cases h : n.peers[p]? <;> simp [h, Peer.active]
  · simp [hq]

theorem active_lt {n : Node} {p : NodeId} (h : n.active p = true) : p < n.peers.length := by
  unfold Node.active at h
  apply Classical.byContradiction
  intro hn
  rw [List.getElem?_eq_none (Nat.le_of_not_lt hn)] at h
  simp at h

@[simp] theorem setPhase_length (n : Node) (p : NodeId) (ph : Phase) :
    (n.setPhase p ph).peers.length = n.peers.length := by
  simp [Node.setPhase, Node.setPeer]

theorem checkJoin_phase (n : Node) (st : State) (p : NodeId) :
    (n.checkJoin st).1.phase p = n.phase p := by
  simp [Node.phase, checkJoin_keeps]

/-- To abort a transition, or to give up actions of it, leaves the phases alone. -/
theorem abort_phase (n : Node) (priority : Nat) (restart : Bool) (p : NodeId) :
    (n.abort priority restart).phase p = n.phase p := by
  unfold Node.abort; repeat' split
  all_goals rfl

theorem loseActions_phase (n : Node) (q p : NodeId) : (n.loseActions q).phase p = n.phase p := by
  unfold Node.loseActions; repeat' split
  · rfl
  · rw [abort_phase]; rfl
  · rfl

/-- To give up actions raises nothing: a transition runs then. -/
@[simp] theorem loseActions_queue (n : Node) (p : NodeId) : (n.loseActions p).queue = n.queue := by
  unfold Node.loseActions
  split
  · rfl
  · split
    · rename_i h
      have hg : n.graph = .running := by simp at h; exact h.1
      unfold Node.abort
      dsimp only
      split
      · rfl
      · simp [hg]
    · rfl

/-- A node that leaves, as the DC sees it that is not having it fenced. -/
theorem phase_leave (n : Node) (p : NodeId) (hd : n.dc = true) (h : p < n.peers.length)
    (he : p ∉ n.expectedDown) :
    Design.designPhase .leave (n.phase p) ((n.dcSees p false).phase p) := by
  simp [Design.designPhase, Node.dcSees, hd, he, loseActions_phase, abort_phase, checkJoin_phase,
    setPhase_phase, h, nextPhase, phaseNumber]

theorem phase_round (n : Node) (p : NodeId) :
    Design.designPhase .round (n.phase p) (n.newRound.phase p) := by
  simp only [Design.designPhase, Node.newRound, Node.phase, List.getElem?_map]
  cases n.peers[p]? <;> rfl

theorem offer_phase (n : Node) (p : NodeId) (h : p < n.peers.length) :
    ((n.setPhase p .none).setPhase p .welcomed).phase p = .welcomed := by
  rw [setPhase_phase _ _ _ _ (by simpa using h), setPhase_phase _ _ _ _ h]
  simp [nextPhase, phaseNumber]

theorem phase_offer (s : Step) (p : NodeId) (h : s.n.active p = true) :
    Design.designPhase .offer (s.n.phase p) ((makeOffer false s p).n.phase p) := by
  have hl := active_lt h
  have : (makeOffer false s p).n.phase p = .welcomed := by
    unfold makeOffer
    simp only [h, Bool.not_true, Bool.false_and, Bool.false_eq_true, ite_false]
    exact offer_phase { s.n with membershipId := s.n.peerSeq } p hl
  simp [Design.designPhase, this]

/-- What the request of the present round does to the phase of its sender. -/
theorem takeRequest_phase (n : Node) (src : NodeId) (v : Cib.Version) (f : Nat) (k : Bool)
    (h : src < n.peers.length) :
    (doTakeRequest src n.joinId v f k { n }).n.phase src =
      if (n.judge src v f k).1 then (if n.phase src = .welcomed then .integrated else n.phase src)
      else if f < featureNacked then .nackQuiet else .nack := by
  unfold doTakeRequest
  simp only [ne_eq, not_true_eq_false, ite_false, map_n, checkJoin_phase, Step.say, Node.say,
    log_phase, Node.expect, onFencing_phase]
  rw [setPhase_phase _ _ _ _ (by exact h)]
  have hb (b) (l : List Note) : ({ n.log l with best := b } : Node).phase src = n.phase src := rfl
  rw [hb]
  cases (n.judge src v f k).1 <;> by_cases hf : f < featureNacked <;> cases n.phase src <;>
    simp [hf, nextPhase, phaseNumber]

theorem phase_request (n : Node) (src : NodeId) (v : Cib.Version) (f : Nat) (k : Bool)
    (h : src < n.peers.length) :
    Design.designPhase
      (if (n.judge src v f k).1 then .accept else .reject (!(f < featureNacked : Bool)))
      (n.phase src) ((doTakeRequest src n.joinId v f k { n }).n.phase src) := by
  rw [takeRequest_phase n src v f k h]
  cases (n.judge src v f k).1 <;> by_cases hf : f < featureNacked <;>
    simp [Design.designPhase, hf]

theorem phase_verdict (s : Step) (p : NodeId) (h : s.n.active p = true) :
    Design.designPhase .verdict (s.n.phase p) ((finalizeFor s p).n.phase p) := by
  have hl := active_lt h
  unfold Design.designPhase finalizeFor
  cases hp : s.n.phase p <;> simp [h, hp]
  rw [setPhase_phase _ _ _ _ (by exact hl)]
  simp [hp, nextPhase, phaseNumber]

theorem phase_confirm (n : Node) (src : NodeId) (round : Nat) (held : Option Done)
    (h : src < n.peers.length) :
    Design.designPhase (.confirm (round == n.joinId)) (n.phase src)
      ((doTakeConfirmation src round held { n }).n.phase src) := by
  have hs (ph : Phase) : (n.setPhase src ph).phase src = nextPhase (n.phase src) ph := by
    rw [setPhase_phase _ _ _ _ h, ite_eq_left rfl]
  unfold Design.designPhase doTakeConfirmation
  by_cases hf : n.phase src = .finalized
  · by_cases hj : round = n.joinId
    · simp only [hf, hj, ne_eq, not_true_eq_false, ite_false, beq_self_eq_true, ite_true]
      split <;> exact (hs .confirmed).trans (by rw [hf]; decide)
    · simp only [hf, hj, ne_eq, not_true_eq_false, not_false_eq_true, ite_false, ite_true,
        beq_eq_false_iff_ne.mpr hj, Bool.false_eq_true]
      exact (hs .nack).trans (by rw [hf]; decide)
  · simp [hf]

/-! ## The requests to join -/

/-- What the step `doTakeRequest` shows of a node that has an offer (`welcomed`). -/
def seenRequest (n : Node) (src : NodeId) (round : Nat) (v : Cib.Version) (f : Nat) (k : Bool) :
    Design.Request :=
  { sameRound := round == n.joinId, syncFailed := n.failedSyncs.contains src,
    active := n.active src, compatible := featureCompatible n.feature f,
    best := Cib.betterOffer n.self n.best src v != n.best, schemaKnown := k,
    judgement := match (doTakeRequest src round v f k { n }).n.phase src with
      | .integrated => .accepted
      | .nack | .nackQuiet => .rejected
      | _ => .ignored }

theorem design_judged (n : Node) (src : NodeId) (round : Nat) (v : Cib.Version) (f : Nat) (k : Bool)
    (h : src < n.peers.length) (hw : n.phase src = .welcomed) :
    Design.designJudged (seenRequest n src round v f k) := by
  unfold Design.designJudged seenRequest
  by_cases hr : round = n.joinId
  · subst hr
    rw [takeRequest_phase n src v f k h, hw]
    unfold Node.judge
    by_cases hf : f < featureNacked <;> cases n.failedSyncs.contains src <;> cases n.active src <;>
      cases featureCompatible n.feature f <;> cases k <;>
      by_cases hb : Cib.betterOffer n.self n.best src v = n.best <;> simp [hf, hb]
  · have : (doTakeRequest src round v f k { n }).n.phase src = .welcomed := by
      simp [doTakeRequest, hr, checkJoin_phase, hw]
    simp [this, hr]

/-- An accepted request makes the best offer that of the CIB's design property, a rejected one
leaves the best offer. -/
theorem judged_best (n : Node) (src : NodeId) (v : Cib.Version) (f : Nat) (k : Bool) :
    (n.judge src v f k).2 =
      if (n.judge src v f k).1 then Cib.betterOffer n.self n.best src v else n.best := by
  unfold Node.judge
  dsimp only
  repeat' split
  all_goals simp_all

/-! ## Who gets an offer -/

/-- What an offer changes: the others keep their phase, and all are as active as before. -/
theorem makeOffer_keeps (u : Bool) (s : Step) (p : NodeId) :
    (makeOffer u s p).n.joinId = s.n.joinId ∧ (makeOffer u s p).n.self = s.n.self ∧
      (∀ q, (makeOffer u s p).n.active q = s.n.active q) ∧
      ∀ q, q ≠ p → (makeOffer u s p).n.phase q = s.n.phase q := by
  have ha (n : Node) (k : Nat) (l : List Note) (q : NodeId) :
      ({ n with membershipId := k, notes := l } : Node).active q = n.active q := rfl
  have hp (n : Node) (k : Nat) (l : List Note) (q : NodeId) :
      ({ n with membershipId := k, notes := l } : Node).phase q = n.phase q := rfl
  unfold makeOffer
  generalize (if s.n.membershipId ≠ s.n.peerSeq then _ else _) = l
  by_cases h : s.n.active p = true
  · have hl := active_lt h
    simp only [h, Bool.not_true, Bool.false_eq_true, ite_false]
    split
    · simp [ha, hp]
    · refine ⟨by simp, by simp, fun q => by simp [ha], fun q hq => ?_⟩
      simp only [emit_n, map_n, Step.say, Node.say]
      rw [setPhase_phase _ _ _ _ (by simpa using hl), ite_eq_right hq,
        setPhase_phase _ _ _ _ (by simpa using hl), ite_eq_right hq]
      simp [hp]
  · simp [h]

/-- Whether the node `p` gets an offer. -/
def getsOffer (unknownOnly : Bool) (n : Node) (p : NodeId) : Bool :=
  n.active p && !(unknownOnly && (0 < phaseNumber (n.phase p) : Bool))

@[simp] theorem getsOffer_log (u : Bool) (n : Node) (l : List Note) :
    getsOffer u (n.log l) = getsOffer u n := rfl

theorem makeOffer_out (u : Bool) (s : Step) (p : NodeId) :
    (makeOffer u s p).out =
      if getsOffer u s.n p then s.out ++ [.send (some p) (.offer s.n.joinId)] else s.out := by
  have hm (n : Node) (k : Nat) (l : List Note) (q : NodeId) :
      ({ n with membershipId := k, notes := l } : Node).phase q = n.phase q := rfl
  unfold makeOffer getsOffer
  generalize (if s.n.membershipId ≠ s.n.peerSeq then _ else _) = l
  cases ha : s.n.active p <;> cases u <;> by_cases hp : 0 < phaseNumber (s.n.phase p) <;>
    simp [hp, hm] <;> rfl

/-- Among nodes that are all different, each gets its offer by what held at the beginning. -/
theorem offers_out (u : Bool) (ps : List NodeId) (hn : ps.Nodup) (s : Step) :
    (ps.foldl (makeOffer u) s).out =
      s.out ++ (ps.filter (getsOffer u s.n)).map fun p => .send (some p) (.offer s.n.joinId) := by
  induction ps generalizing s with
  | nil => simp
  | cons p ps ih =>
    obtain ⟨hp, hn⟩ := List.nodup_cons.mp hn
    obtain ⟨hj, -, ha, hk⟩ := makeOffer_keeps u s p
    rw [List.foldl_cons, ih hn, makeOffer_out, hj]
    have : ps.filter (getsOffer u (makeOffer u s p).n) = ps.filter (getsOffer u s.n) := by
      apply List.filter_congr
      intro q hq
      have : q ≠ p := fun h => hp (h ▸ hq)
      simp [getsOffer, ha, hk q this]
    rw [this, List.filter_cons]
    split <;> simp

theorem offers_joinId (u : Bool) (ps : List NodeId) (s : Step) :
    (ps.foldl (makeOffer u) s).n.joinId = s.n.joinId := by
  induction ps generalizing s with
  | nil => rfl
  | cons p ps ih => rw [List.foldl_cons, ih, (makeOffer_keeps u s p).1]

/-- What the offers show about node `p`. `asked` is the node that asked, if one did. -/
def seenOffer (why : Design.Offering) (asked p : NodeId) (n : Node) : Design.OfferMade :=
  let s := match why with
    | .all => doOfferAll { n }
    | .asked => doOfferOne (some asked) { n }
    | .appeared => doOfferOne none { n }
  { why, reachable := n.active p, asker := p == asked, dc := p == n.self, phase := n.phase p,
    offered := s.out.any (· = .send (some p) (.offer s.n.joinId)),
    roundBefore := n.joinId, roundAfter := s.n.joinId }

theorem mem_offers (l : List NodeId) (p : NodeId) (j : Nat) :
    ((l.map fun q => Effect.send (some q) (.offer j)).any (· = .send (some p) (.offer j))) = true ↔
      p ∈ l := by
  simp

theorem mem_ids {n : Node} {p : NodeId} (h : n.active p = true) : p ∈ n.ids := by
  have := active_lt h
  unfold Node.ids
  dsimp only
  split
  · simpa using this
  · by_cases ht : p ∈ n.table <;> simp [ht, this]

theorem eraseDups_nodup (l : List NodeId) : l.eraseDups.Nodup := by
  match l with
  | [] => simp
  | a :: l =>
    rw [List.eraseDups_cons]
    refine List.nodup_cons.mpr ⟨by simp [List.mem_eraseDups], eraseDups_nodup _⟩
termination_by l.length
decreasing_by exact Nat.lt_succ_of_le (List.length_filter_le ..)

/-- The nodes that a join goes through are all different, in whatever order. -/
theorem ids_nodup (n : Node) : n.ids.Nodup := by
  unfold Node.ids
  dsimp only
  split
  · exact List.nodup_range
  · refine List.nodup_append.mpr ⟨(eraseDups_nodup _).filter _, List.nodup_range.filter _, ?_⟩
    intro a ha b hb e
    simp only [List.mem_filter, List.mem_eraseDups] at ha hb
    simp [e ▸ ha.1] at hb

theorem design_offered (why : Design.Offering) (asked p : NodeId) (n : Node) :
    Design.designOffered (seenOffer why asked p n) := by
  have hids : n.ids.Nodup := ids_nodup n
  unfold Design.designOffered seenOffer
  cases why with
  | all =>
    have hact (l : List Note) : ((n.newRound.log l).forgetDc).active p = n.active p := by
      simp only [Node.active, Node.newRound, Node.forgetDc, Node.log, List.getElem?_map]
      cases n.peers[p]? <;> rfl
    simp only [doOfferAll, Step.say, Node.say, map_n, log_joinId, offers_joinId, offers_out _ _ hids, map_out, List.nil_append,
      mem_offers]
    refine ⟨?_, rfl⟩
    simp only [List.mem_filter, getsOffer, Bool.false_and, Bool.not_false, Bool.and_true, and_true,
      hact]
    exact ⟨fun h => h.2, fun h => ⟨mem_ids h, h⟩⟩
  | appeared =>
    simp only [doOfferOne, Step.say, Node.say, map_n, map_out, log_joinId, checkJoin_keeps,
      offers_joinId, offers_out _ _ hids, getsOffer_log, List.nil_append, mem_offers]
    refine ⟨?_, rfl⟩
    simp only [List.mem_filter, getsOffer, Bool.true_and, Bool.and_eq_true]
    constructor
    · rintro ⟨-, h, hp⟩
      refine ⟨h, ?_⟩
      revert hp
      cases n.phase p <;> decide
    · rintro ⟨h, hp⟩
      refine ⟨mem_ids h, h, ?_⟩
      rcases hp with hp | hp | hp <;> rw [hp] <;> decide
  | asked =>
    have ha (q : NodeId) : (n.setPhase asked .none).active q = n.active q := setPhase_active ..
    have hj : (n.setPhase asked .none).joinId = n.joinId := rfl
    generalize hs : makeOffer false { n := n.setPhase asked .none } asked = s
    have hk := makeOffer_keeps false { n := n.setPhase asked .none } asked
    have ho := makeOffer_out false { n := n.setPhase asked .none } asked
    rw [hs] at hk ho
    have hself : s.n.self = n.self := hk.2.1
    have hround : s.n.joinId = n.joinId := hk.1
    have hact (q : NodeId) : s.n.active q = n.active q := (hk.2.2.1 q).trans (ha q)
    have hout : s.out = if n.active asked then [.send (some asked) (.offer n.joinId)] else [] := by
      rw [ho]; simp only [getsOffer, ha, hj]; simp
    have he : (doOfferOne (some asked) { n }).out =
          (if asked ≠ s.n.self then makeOffer false s s.n.self else s).out ∧
        (doOfferOne (some asked) { n }).n.joinId =
          (if asked ≠ s.n.self then makeOffer false s s.n.self else s).n.joinId := by
      rw [← hs]; exact ⟨rfl, abort_joinId _ _ _⟩
    clear hs hk ho ha hj hids
    dsimp only
    rw [he.1, he.2, hself]
    generalize n.self = me
    have hsym (a b : NodeId) (h : a ≠ b) : ¬ b = a := fun e => h e.symm
    by_cases h : asked = me
    · subst h
      cases hn : n.active asked <;> by_cases hp : p = asked
      all_goals first | subst hp | skip
      all_goals simp_all
    · simp only [ne_eq, h, not_false_eq_true, ite_true, makeOffer_out, (makeOffer_keeps ..).1,
        getsOffer, hact, hround, hout]
      by_cases h1 : p = asked
      · subst h1
        cases h3 : n.active p <;> cases h4 : n.active me <;> simp [h, hsym _ _ h]
      · by_cases h2 : p = me
        · subst h2
          cases h3 : n.active asked <;> cases h4 : n.active p <;> simp [h, h1]
        · cases h3 : n.active asked <;> cases h4 : n.active me <;>
            simp [h1, h2, hsym _ _ h1, hsym _ _ h2]

/-! ## The end of a synchronization -/

/-- What the step `finishSync` shows, of a node with an empty queue and no actions left, in which
the CIB of `from_` was not known to be a problem. `verdicts` is the condition under which the step
goes on to `finalizeFor`; `synced_verdicts` shows that the step sends just what that does. -/
def seenSynced (n : Node) (from_ : NodeId) (result : SyncEnd) : Design.Synced :=
  let s := finishSync from_ result { n }
  { ok := result = .ok, oldData := result = .old, dc := n.dc,
    finalizing := n.state = .finalizeJoin, unanswered := n.phaseCount .welcomed,
    accepted := n.phaseCount .integrated, pendingConfirm := n.phaseCount .finalized,
    sameMembership := n.membershipId = n.peerSeq, raised := raisedIn s.n.queue,
    barred := s.n.failedSyncs.contains from_,
    verdicts := n.dc && n.state = .finalizeJoin && result = .ok &&
      !({ n with haveCib := true }.checkJoin n.state).2 }

theorem insertVoter_contains (p : NodeId) (l : List NodeId) :
    (Election.insertVoter p l).contains p = true := by
  induction l with
  | nil => simp [Election.insertVoter]
  | cons q l ih =>
    unfold Election.insertVoter
    split
    · simp
    · split
      · simp_all
      · simp only [List.contains_cons, ih, Bool.or_true]

theorem finalizeFor_failedSyncs (ps : List NodeId) (s : Step) :
    (ps.foldl finalizeFor s).n.failedSyncs = s.n.failedSyncs := by
  induction ps generalizing s with
  | nil => rfl
  | cons p ps ih =>
    rw [List.foldl_cons, ih]
    unfold finalizeFor; repeat' split
    all_goals rfl

theorem checkJoin_failedSyncs (n : Node) (st : State) :
    (n.checkJoin st).1.failedSyncs = n.failedSyncs := by
  unfold Node.checkJoin Node.raise Node.push Node.raiseFirst
  repeat' split
  all_goals rfl

/-- When the check of the join says that all is done. -/
theorem checkJoin_done (n : Node) (h : n.haveCib = true) :
    (n.checkJoin .finalizeJoin).2 = true ↔ n.membershipId = n.peerSeq ∧
      n.phaseCount .welcomed = 0 ∧ n.phaseCount .integrated = 0 ∧ n.phaseCount .finalized = 0 := by
  unfold Node.checkJoin
  by_cases hm : n.membershipId = n.peerSeq <;> by_cases h1 : n.phaseCount .welcomed = 0 <;>
    by_cases h2 : n.phaseCount .integrated = 0 <;> by_cases h3 : n.phaseCount .finalized = 0 <;>
    simp [hm, h, h1, h2, h3]

theorem design_synced (n : Node) (from_ : NodeId) (result : SyncEnd) (hq : n.queue = [])
    (ha : n.acts = []) (hf : n.failedSyncs.contains from_ = false) :
    Design.designSynced (seenSynced n from_ result) := by
  unfold Design.designSynced
  refine ⟨?_, ?_, ?_⟩
  · cases result <;> simp [seenSynced, finishSync, Node.raiseError, raisedIn, hq, ha]
  · cases result with
    | ok =>
      have : (finishSync from_ .ok { n }).n.failedSyncs = n.failedSyncs := by
        unfold finishSync
        dsimp only
        repeat' split
        all_goals simp_all [finalizeFor_failedSyncs, checkJoin_failedSyncs]
      simp only [seenSynced, this, hf]; decide
    | old =>
      have : (finishSync from_ .old { n }).n.failedSyncs = n.failedSyncs := rfl
      simp only [seenSynced, this, hf]; decide
    | failed =>
      have : (finishSync from_ .failed { n }).n.failedSyncs =
        Election.insertVoter from_ n.failedSyncs := rfl
      simp only [seenSynced, this, insertVoter_contains]; decide
  · have hc : ({ n with haveCib := true }.checkJoin .finalizeJoin).2 = true ↔
        n.membershipId = n.peerSeq ∧ n.phaseCount .welcomed = 0 ∧ n.phaseCount .integrated = 0 ∧
          n.phaseCount .finalized = 0 := checkJoin_done { n with haveCib := true } rfl
    unfold seenSynced
    by_cases hs : n.state = .finalizeJoin
    · rw [← hs] at hc
      dsimp only
      generalize ({ n with haveCib := true }.checkJoin n.state).2 = b at hc ⊢
      by_cases hm : n.membershipId = n.peerSeq <;> by_cases h1 : n.phaseCount .welcomed = 0 <;>
        by_cases h2 : n.phaseCount .integrated = 0 <;>
        by_cases h3 : n.phaseCount .finalized = 0 <;>
        simp only [hm, h1, h2, h3, true_and, false_and, and_false, iff_true, iff_false,
          Bool.not_eq_true] at hc <;>
        cases result <;> cases n.dc <;> simp [hs, hc, hm, h1, h2, h3, Nat.pos_iff_ne_zero]
    · simp [hs]

/-- The verdicts are what `finalizeFor` sends, to each node in turn. -/
theorem synced_verdicts (n : Node) (from_ : NodeId) (result : SyncEnd) :
    (finishSync from_ result { n }).out =
      if (seenSynced n from_ result).verdicts then
        let s : Step := { n := ({ n with haveCib := true }.checkJoin n.state).1 }
        (n.ids.foldl finalizeFor
          (s.say "sync-notifies" [.num n.joinId, .num s.n.finalizable])).out
      else [] := by
  cases result with
  | ok =>
    have hi : ({ n with haveCib := true }.checkJoin n.state).1.ids = n.ids := checkJoin_ids _ _
    unfold seenSynced finishSync
    dsimp only
    rw [hi]
    by_cases hd : n.dc = true <;> by_cases hs : n.state = .finalizeJoin <;>
      cases hc : ({ n with haveCib := true }.checkJoin n.state).2 <;> simp [hd, hs, checkJoin_keeps]
  | _ => simp [seenSynced, finishSync]

/-! ## What raises the inputs -/

/-- The inputs in the queue. -/
def inputs (n : Node) : List Queued := n.queue.map (·.input)

/-- The queue has just the input that the design property names, if it names one. -/
def Raises (dc : Bool) (e : Design.Event) (after : Node) : Prop :=
  inputs after = (Design.designRaised dc e).toList.map .input

/-- A node at rest: nothing in the queue, and no actions left. -/
def Rests (n : Node) : Prop := n.queue = [] ∧ n.acts = []

theorem raised_timers (n : Node) (h : Rests n) :
    Raises n.dc .dcTimer (n.popped .dc) ∧
      Raises n.dc (.integrationTimer (n.phaseCount .welcomed ≠ 0)) (n.popped .integration) ∧
      Raises n.dc (.finalizationTimer (n.state = .finalizeJoin)) (n.popped .finalization) ∧
      Raises n.dc .won (n.popped .election) := by
  obtain ⟨hq, ha⟩ := h
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp [Raises, inputs, Design.designRaised, Node.popped, Node.raise, Node.push, hq]
  · have hc (l : List Note) : ({ n.log l with integrationTimer := false } : Node).phaseCount
        .welcomed = n.phaseCount .welcomed := rfl
    simp only [Raises, inputs, Design.designRaised, Node.popped, Node.say, hc]
    by_cases h1 : n.phaseCount .welcomed = 0 <;>
      simp [h1, Node.raiseError, Node.raiseFirst, hq, ha]
  · by_cases h1 : n.state = .finalizeJoin <;>
      simp [Raises, inputs, Design.designRaised, Node.popped, Node.raise, Node.push, hq, h1]
  · simp [Raises, inputs, Design.designRaised, Node.popped, Node.raise, Node.push, hq]

/-- An election won by the count raises the same as one won by the time. -/
theorem raised_won (n : Node) (h : Rests n) (hs : n.state = .election)
    (hw : (Election.check n.election n.activeCount).2 = true) :
    Raises n.dc .won (doCheck { n }).n := by
  simp [Raises, inputs, Design.designRaised, doCheck, hs, hw, Node.raise, Node.push, h.1]

theorem raised_syncFailed (n : Node) (from_ : NodeId) (result : SyncEnd) (h : Rests n)
    (hr : result ≠ .ok) : Raises n.dc .syncFailed (finishSync from_ result { n }).n := by
  cases result <;>
    simp_all [Raises, inputs, Design.designRaised, finishSync, Node.raiseError, h.1, h.2]

theorem raised_dcTimerStarted (n : Node) (h : Rests n) :
    Raises n.dc .dcTimerStarted (doDcTimerStart { n }).n := by
  cases hd : n.dc <;>
    simp [Raises, inputs, Design.designRaised, doDcTimerStart, Node.raise, Node.push, h.1, hd]

/-- A message of another DC, at a DC. -/
theorem raised_otherDc (n : Node) (src : NodeId) (m : Msg) (h : Rests n) (hd : n.dc = true)
    (hm : m.fromDc = true) (hs : src ≠ n.self) :
    Raises n.dc (.otherDc (n.state = .election)) (receive src m n) := by
  by_cases he : n.state = .election <;>
    simp [Raises, inputs, Design.designRaised, receive, Node.wake, hd, hm, hs, he,
      Node.raiseError, h.1, h.2]

/-- The messages of a join: those for the DC, and a DC's to a node that is no DC or to itself. -/
theorem raised_messages (n : Node) (src : NodeId) (round : Nat) (v : Cib.Version) (f : Nat)
    (k b : Bool) (held : Option Done) (h : Rests n) :
    Raises n.dc .asked (receive src .announce n) ∧
      Raises n.dc .requested (receive src (.request round v f k) n) ∧
      Raises n.dc .confirmed (receive src (.confirm round held) n) ∧
      (n.dc = false ∨ src = n.self →
        Raises n.dc .offered (receive src (.offer round) n) ∧
          Raises n.dc .judged (receive src (.ack round b) n)) := by
  cases hd : n.dc <;> by_cases hs : src = n.self <;>
    simp [Raises, inputs, Design.designRaised, receive, Node.wake, hd, hs, Node.raise, Node.push,
      h.1, Msg.fromDc,
      Msg.toDc]

theorem active_iff {n : Node} {p : NodeId} (q : Peer) (h : n.peers[p]? = some q) :
    n.active p = (q.member && q.online) := by simp [Node.active, h, Peer.active]

/-- What a node knows of `p` after a change of what it knows of it. -/
theorem setPeer_active (n : Node) (p : NodeId) (f : Peer → Peer) (q : Peer)
    (h : n.peers[p]? = some q) : (n.setPeer p f).active p = (f q).active := by
  simp [Node.active, Node.setPeer, h]

/-- The node that this one takes for the DC, and that is another, leaves the process group, or the
membership. (A DC takes only itself for the DC.) -/
theorem raised_dcLeft (n : Node) (p : NodeId) (q : Peer) (h : Rests n) (hd : n.dc = false)
    (hn : n.dcName = some p) (hs : p ≠ n.self) (hp : n.peers[p]? = some q) (ho : q.online = true)
    (hst : n.state ≠ .stopping) : Raises n.dc .dcLeft (n.processChanged p false) := by
  have ha := setPeer_active n p ({ · with known := true, online := false }) q hp
  have ha' (l : List Note) : (({ n with notes := l }.setPeer p
      ({ · with known := true, online := false })).removeVoter p).active p = false := by
    refine Eq.trans ?_ (ha.trans ?_)
    · rfl
    · simp [Peer.active]
  simp only [Raises, inputs, Design.designRaised, hd, Node.processChanged, hp]
  simp [Node.dcSees, Node.wake, Node.raise, Node.push, Node.removeVoter, Node.setPeer, hst, hs,
    hn, hd, h.1] at ha' ⊢
  simp [ha', ho]

/-- As above, when the other source, Corosync's membership, tells it first. -/
theorem raised_dcReaped (n : Node) (p : NodeId) (q : Peer) (h : Rests n) (hd : n.dc = false)
    (hn : n.dcName = some p) (hs : p ≠ n.self) (hp : n.peers[p]? = some q) (hk : q.known = true)
    (ho : q.active = false) (h1 : n.state ≠ .integration) (h2 : n.state ≠ .finalizeJoin) :
    Raises n.dc .dcLeft (n.reap p) := by
  have ha : n.active p = false := by simpa [Node.active, hp] using ho
  simp [Raises, inputs, Design.designRaised, Node.reap, ha, hp, hk, hd, hn, hs, h1, h2,
    Node.raise, Node.push,
    Node.setPhase, Node.setPeer, h.1]

/-- The controller finds that it is no longer in the membership itself. -/
theorem raised_selfReaped (n : Node) (q : Peer) (h : Rests n) (hp : n.peers[n.self]? = some q)
    (hk : q.known = true) (ho : q.active = false) (h1 : n.state ≠ .integration)
    (h2 : n.state ≠ .finalizeJoin) : Raises n.dc .selfLeft (n.reap n.self) := by
  have ha : n.active n.self = false := by simpa [Node.active, hp] using ho
  simp [Raises, inputs, Design.designRaised, Node.reap, ha, hp, hk, h1, h2, Node.raise, Node.push,
    Node.setPhase, Node.setPeer, h.1]

/-- Another node appears: its controller, when Corosync has the node already. -/
theorem raised_peerAppeared (n : Node) (p : NodeId) (q : Peer) (h : Rests n)
    (hp : n.peers[p]? = some q) (hm : q.member = true) (ho : q.online = false)
    (hst : n.state ≠ .stopping) : Raises n.dc .peerAppeared (n.processChanged p true) := by
  have ha (l : List Note) :
      ((n.log l).setPeer p ({ · with known := true, online := true })).active p = true := by
    rw [setPeer_active _ _ _ _ (by exact hp)]; simp [Peer.active, hm]
  simp only [Raises, inputs, Design.designRaised, Node.processChanged, hp]
  cases hd : n.dc <;> simp [ho, ha, Node.dcSees, Node.raiseFirst] <;>
    simp [Node.setPeer, Node.wake, hd, hst, h.1]

/-! ## What can happen -/

/-- A member, node 0 of three; node 1 is the DC and node 2 has left. -/
def member : Node :=
  { self := 0, state := .notDc, starting := false, dcName := some 1, peerSeq := 2, quorum := true,
    election := { state := .lost },
    peers := [{ known := true, member := true, online := true },
      { known := true, member := true, online := true }, { known := true }] }

/-- The same, with node 2 a member too. -/
def third : Node :=
  { member with peers := member.peers.modify 2 ({ · with member := true, online := true }) }

/-- The DC, node 0 of two, in the second phase of the join number 2. -/
def finalizing : Node :=
  { self := 0, state := .finalizeJoin, starting := false, dc := true, dcName := some 0,
    primary := true, quorum := true, graph := .done, joinId := 2, membershipId := 1,
    peerSeq := 1, highestSeq := 1,
    peers := [{ known := true, member := true, online := true, join := .integrated },
      { known := true, member := true, online := true, join := .integrated }] }

/-- The late vote of a node that has left does not count, and still a member that lost the last
election forgets the DC, which is there, and goes back to `pending`. -/
theorem can_forget_dc :
    let s := deliver {} 2 (.election (.vote 7 featureSet 9)) member
    s.n.state = .pending ∧ s.n.dcName = none ∧ s.n.election = member.election ∧
      member.active 1 = true ∧ member.active 2 = false := by decide +kernel

/-- Such a vote has a node that took part in no election call for one. -/
theorem can_call_election :
    let s := deliver {} 2 (.election (.vote 7 featureSet 9)) { member with election := {} }
    s.n.state = .election ∧ s.out = [.send none (.election (.vote 1 featureSet 0))] := by
  decide +kernel

/-- A DC that calls for an election keeps its role while the election goes on. -/
theorem can_keep_role :
    let s := deliver {} 1 (.noop true) finalizing
    s.n.state = .election ∧ s.n.dc = true := by decide +kernel

/-- A controller that has not started does not vote, but goes on to `pending`. -/
theorem can_abstain :
    let s := doVote {} { n := { member with state := .starting, starting := true } }
    s.out = [] ∧ s.n.queue = [{ input := .input .pending }] := by decide +kernel

/-- The first phase of the join runs out of time while a node is silent: the DC goes to the second
phase and finalizes nothing. -/
theorem can_wait_for_silent :
    let n := { finalizing with
      state := .integration, integrationTimer := true,
      peers := finalizing.peers.modify 1 ({ · with join := .welcomed }) }
    let s := timer {} .integration n
    s.n.state = .finalizeJoin ∧ s.n.finalizationTimer = true ∧ s.out = [] := by decide +kernel

/-- When the silent node only leaves the process group, a node that was accepted goes on waiting for
its verdict. -/
theorem can_leave_waiting :
    let n := { finalizing with
      finalizationTimer := true,
      peers := finalizing.peers.modify 1 ({ · with join := .welcomed }) }
    let s := groupChanged {} [1] [] n
    s.n.state = .finalizeJoin ∧ s.n.phase 0 = .integrated ∧ s.n.phase 1 = .none ∧
      s.n.finalizationTimer = true ∧ s.out = [] ∧ s.n.queue = [] ∧ s.n.acts = [] := by
  decide +kernel

/-- A finalization that is tried while a transition runs waits for its end; without one it asks for
the synchronization at once. -/
theorem can_hold_finalization :
    let n := { finalizing with graph := .running, acts := [.table .finalize] }
    let s := deliver {} 1 (.noop false) n
    s.out = [] ∧ s.n.acts = [.table .finalize] ∧
      (graphEnds {} false s.n).out = [.syncFrom 0] ∧
      (deliver {} 1 (.noop false) { n with graph := .done }).out = [.syncFrom 0] := by
  decide +kernel

/-- A DC that loses the election while a finalization waits tries that again without a graph. -/
theorem can_finalize_without_graph :
    let s := deliver {} 1 (.election (.vote 4 featureSet 9))
      { finalizing with graph := .running, acts := [.table .finalize] }
    s.out = [.send (some 1) (.election (.noVote 1 4)), .undefined] := by decide +kernel

/-- While a transition runs, the DC that wants it to stop leaves a vote in its queue. -/
theorem can_leave_message :
    let n := { finalizing with
      state := .transitionEngine, graph := .running, haveCib := true,
      peers := finalizing.peers.map ({ · with join := .confirmed }) }
    let s := deliver {} 1 (.election (.vote 4 featureSet 9)) (deliver {} 1 .announce n).n
    s.out = [] ∧ s.n.queue.head?.map (·.acts) = some [.count, .check] := by decide +kernel

/-- When only a rejected node is left, the join is over as the CIBs are synchronized, and that node
is not told. -/
theorem can_withhold_nack :
    let n := { finalizing with
      syncs := [0],
      peers := [{ known := true, member := true, online := true, join := .confirmed },
        { known := true, member := true, online := true, join := .nack }] }
    let s := syncDone {} 0 .ok n
    s.n.state = .policyEngine ∧ s.n.phase 1 = .nack ∧ s.out = [.writeDc] := by decide +kernel

/-- The end of a synchronization of an earlier round (from node 1) has the DC send the verdicts of
the present one, whose own synchronization (from node 0) still runs. -/
theorem can_mix_rounds :
    let s := syncDone {} 0 .ok { finalizing with syncs := [1, 0], best := some (0, ⟨0, 1, 0⟩) }
    s.out = [.send (some 0) (.ack 2 true), .send (some 1) (.ack 2 true)] ∧ s.n.syncs = [0] := by
  decide +kernel

/-- A synchronization that fails during an election makes the node the DC, though it did not win. -/
theorem can_lead_unwon :
    let n := { member with
      state := .election, dcName := none, syncs := [1],
      election := { state := .inProgress, count := 1, timer := true } }
    let s := syncDone {} 0 .failed n
    s.n.dc = true ∧ s.n.state = .integration ∧ s.n.election.state ≠ .won := by decide +kernel

/-- A member that gets an offer of another DC than its own takes it. -/
theorem can_take_other_dc :
    let s := deliver {} 2 (.offer 4) third
    third.dcName = some 1 ∧ s.n.dcName = some 2 ∧ s.out = [.queryCib] := by decide +kernel

/-- A node that waits drops the offer of a second DC, and asks again. -/
theorem can_drop_second_dc :
    let s := deliver {} 2 (.offer 4) { third with state := .pending }
    s.n.dcName = none ∧ s.n.dcTimer = true ∧ s.out = [.send none .announce] := by decide +kernel

/-- An offer is not answered when the DC was forgotten meanwhile. -/
theorem can_leave_unanswered :
    let n := (deliver {} 1 (.offer 4) { member with state := .pending }).n
    n.query = some 4 ∧
      (queryDone {} ⟨0, 1, 0⟩ true (deliver {} 1 (.election (.vote 9 featureSet 9)) n).n).out =
        [] := by decide +kernel

/-- A rejection by a node that is not the DC, for a round that the node took no part in, ends its
controller for good. -/
theorem can_die_by_any_nack :
    let s := deliver {} 2 (.ack 1 false) { third with state := .pending }
    s.n.exited = true ∧ s.n.staysDown = true ∧ third.dcName = some 1 := by decide +kernel

end PcmkVerif.Proofs.Controld
