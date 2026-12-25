-- SPDX-License-Identifier: GPL-2.0-or-later
import PcmkVerif.Model.Cib
import PcmkVerif.Model.Cib.Expect
import PcmkVerif.Proofs.Cib
import PcmkVerif.Proofs.CibDesign

/-!
# The model of the copies of the CIB against the expected properties

`PcmkVerif.Model.Cib.Expect` says what the properties are: expectations of this project, not of
the specification. Some hold of the model and some do not; where one does not, the model follows a
behaviour of Pacemaker that a finding describes, or that is to be looked at.

* What processing one request does satisfies the two about a request (`expect_failureKeeps`,
  `expect_epochAsked`), for any node and request, except where the model has the moves of finding
  F-0014 (`movedTransactions`): `expect_epochAsked_moved` shows a violation. The model has no
  `cib_create`, so it says nothing of finding F-0017.
* A copy that has what its sender has now undoes nothing (`expect_notRolledBack_current`): a
  violation needs a sender whose CIB is no longer the one it copied.
* Where `notRolledBackB` and `convergesB` hold, the step or state has the property
  (`notRolledBackB_sound`, `convergesB_sound`), so an exploration without violations establishes it
  within its bounds. That they fail is shown by runs in `tests/lean/CibCheck.lean`.
-/

namespace PcmkVerif.Proofs

open PcmkVerif.Model
open PcmkVerif.Model.Cib
open PcmkVerif.Model.Cib.Expect

/-! ## A request -/

/-- Whether one of the requests `subs`, applied in turn from `w`, changes the configuration. -/
def subsAskConfig (w : Cib) : List (List (Key × Option Val)) → Bool
  | [] => false
  | ch :: rest => configOf (applyChanges w.content ch) != configOf w.content ||
      subsAskConfig (applyPatch w ch).1 rest

/-- Whether a request changes the configuration of the CIB `c` it is applied to. -/
def asksConfig (c : Cib) : Request → Bool
  | .modify k v => configOf (setKey k v c.content) != configOf c.content
  | .patch ch _ _ => configOf (applyChanges c.content ch) != configOf c.content
  | .transaction subs => subsAskConfig c subs
  | .replace d => configOf d.content != configOf c.content

/-- Whether a request brings a version itself. -/
def givesVersion : Request → Bool
  | .replace _ => true
  | _ => false

/-- What the outcome `o` of the request `r` on node `n` shows. -/
def processed (n : Node) (r : Request) (o : Out) : Processed (List (Key × Val)) :=
  { before := n.cib.version, after := o.node.cib.version, contentBefore := n.cib.content,
    contentAfter := o.node.cib.content, ok := !o.notes.any isFailure,
    asksConfig := asksConfig n.cib r, givesVersion := givesVersion r }

/-- A request that fails leaves the CIB as it was, for the requests the model has. -/
theorem expect_failureKeeps (n : Node) (src : NodeId) (r : Request) :
    expectFailureKeeps (processed n r (processRequest n src r)) := by
  cases r with
  | modify k v => intro h; simp [processed, processRequest, isFailure] at h
  | transaction subs => intro h; simp [processed, processRequest, isFailure] at h
  | patch ch needs strict =>
    simp only [expectFailureKeeps, processed, processRequest]
    split
    · intro h; simp [isFailure] at h
    · intro _; exact ⟨rfl, rfl⟩
  | replace c =>
    simp only [expectFailureKeeps, processed, processRequest]
    split
    · intro _; exact ⟨rfl, rfl⟩
    · intro h; simp [isFailure] at h

/-- Requests none of which changes the configuration leave `epoch` and the configuration. -/
theorem fold_no_config (subs : List (List (Key × Option Val))) :
    ∀ w : Cib, subsAskConfig w subs = false →
      (subs.foldl (fun w ch => (applyPatch w ch).1) w).version.epoch = w.version.epoch ∧
      configOf (subs.foldl (fun w ch => (applyPatch w ch).1) w).content = configOf w.content := by
  induction subs with
  | nil => intro w _; exact ⟨rfl, rfl⟩
  | cons ch rest ih =>
    intro w h
    simp only [subsAskConfig, Bool.or_eq_false_iff, bne_eq_false_iff_eq] at h
    obtain ⟨hc, hr⟩ := h
    have hi := ih _ hr
    have hp : (applyPatch w ch).1.version.epoch = w.version.epoch ∧
        configOf (applyPatch w ch).1.content = configOf w.content := by
      unfold applyPatch
      by_cases he : applyChanges w.content ch = w.content <;> simp [he, hc, bump]
    exact ⟨hi.1.trans hp.1, hi.2.trans hp.2⟩

/-- What `processRequest` does raises `epoch` only for a change of the configuration that the request
makes. It has no moves: after a refused replacement the model has other outcomes as well
(`movedTransactions`, `expect_epochAsked_moved`). -/
theorem expect_epochAsked (n : Node) (src : NodeId) (r : Request) :
    expectEpochAsked (processed n r (processRequest n src r)) := by
  cases r with
  | modify k v =>
    intro _ h
    simp only [processed, processRequest, applyModify] at h
    simp only [processed, asksConfig, bne_iff_ne, ne_eq]
    intro hc
    split at h
    · simp at h
    · rename_i hv
      cases hs : k.status
      · have := congrArg (lookup · k) hc
        simp only [lookup_configOf k hs, lookup_setKey] at this
        exact hv (by simp [← this])
      · simp [hs, bump] at h
  | patch ch needs strict =>
    intro _ h
    simp only [processed, asksConfig, bne_iff_ne, ne_eq]
    intro hc
    simp only [processed, processRequest] at h
    split at h
    · by_cases he : applyChanges n.cib.content ch = n.cib.content <;>
        simp [applyPatch, he, hc, bump] at h
    · simp at h
  | transaction subs =>
    intro _ h
    cases ha : subsAskConfig n.cib subs
    · obtain ⟨h1, h2⟩ := fold_no_config subs n.cib ha
      simp only [processed, processRequest, applyTransaction] at h
      split at h
      · simp at h
      · simp [h2, bump, h1] at h
    · simpa [processed, asksConfig] using ha
  | replace c => intro h; simp [processed, givesVersion] at h

/-- An outcome that the model has for a transaction after a refused replacement (a member of
`movedTransactions`; that the node refused one is `Node.refused`, which `gen` checks) may count
`epoch` though none of its requests changes the configuration (finding F-0014): here one that sets
an element of the status section. -/
theorem expect_epochAsked_moved :
    ∃ (n : Node) (subs : List (List (Key × Option Val))) (c : Cib),
      c ∈ movedTransactions n.cib subs ∧
      ¬ expectEpochAsked (processed n (.transaction subs) { node := { n with cib := c } }) :=
  ⟨plainNode, [[(⟨true, 0, false⟩, some 1)]],
    { version := ⟨0, 3, 0⟩, content := [(⟨false, 0, false⟩, 1), (⟨true, 0, false⟩, 1)] }, by decide,
    fun h => absurd (h rfl (by decide)) (by decide)⟩

/-! ## A copy -/

/-- What the step from `s` to `t` in which `h` takes a copy from `src` shows. -/
def taken (s t : State) (h src : NodeId) (c : Cib) : Taken Key Val :=
  { before := lookup (s.node h).cib.content, after := lookup (t.node h).cib.content,
    sender := lookup (s.node src).cib.content,
    ahead := s.running src = true ∧ src ∈ s.partOf h ∧
      compareVersions (s.node src).cib.version c.version ≠ .lt }

/-- A copy that leaves the receiver with what the sender has now undoes nothing both have. -/
theorem expect_notRolledBack_current {K V : Type} (t : Taken K V) (h : t.after = t.sender) :
    expectNotRolledBack t := by
  intro _ k hk
  rw [h, hk]

theorem lookup_none_of_not_mem (k : Key) (c : List (Key × Val)) (h : ∀ p ∈ c, p.1 ≠ k) :
    lookup c k = none := by
  simp only [lookup, Option.map_eq_none_iff, List.find?_eq_none]
  intro p hp
  simp [h p hp]

/-- Where `notRolledBackB` holds of a step, a copy that a node takes in it (its version check takes
the copy `c` of another node `src`) satisfies `expectNotRolledBack`. -/
theorem notRolledBackB_sound (s : State) (e : Event) (t : State) (h src : NodeId) (c : Cib)
    (direct : Bool) (hne : src ≠ h) (he : e.action = .deliver h (.msg src (.replace c) direct))
    (hc : replaceCheck (s.node h).cib.version c.version = .ok)
    (hb : notRolledBackB s e t = true) : expectNotRolledBack (taken s t h src c) := by
  rintro ⟨hr, hp, hv⟩ k hk
  have hct : copyTaken s e = some (h, src, c) := by
    simp only [copyTaken, he]
    simp [hne, hc, hr, hp, hv]
  simp only [notRolledBackB, hct, List.all_eq_true] at hb
  simp only [taken] at hk ⊢
  by_cases hm : ∃ p ∈ (s.node h).cib.content ++ (t.node h).cib.content, p.1 = k
  · obtain ⟨p, hp, rfl⟩ := hm
    have := hb p hp
    simpa [hk] using this
  · have hn : ∀ p ∈ (s.node h).cib.content ++ (t.node h).cib.content, p.1 ≠ k :=
      fun p hp he => hm ⟨p, hp, he⟩
    rw [lookup_none_of_not_mem k _ fun p hp => hn p (List.mem_append_right _ hp),
      lookup_none_of_not_mem k _ fun p hp => hn p (List.mem_append_left _ hp)]

/-! ## The copies of a part -/

/-- What `Expect.Quiet` observes of part `p` of the state that rounds of digests lead to from `s`:
the rounds are runs of the model (`repair_rounds`, `pingRound_reaches`). -/
def quietPart (bounds : Bounds) (s : State) (p : List NodeId) : Quiet NodeId Cib :=
  { members := p.filter (repaired bounds s).running, quiet := s.settled = true,
    later := fun n => ((repaired bounds s).node n).cib }

/-- Where `convergesB` holds of a state, every part has the property. -/
theorem convergesB_sound (bounds : Bounds) (s : State) (h : convergesB bounds s = true) :
    ∀ p ∈ (repaired bounds s).parts, expectConverges (quietPart bounds s p) := by
  unfold convergesB at h
  unfold quietPart
  generalize repaired bounds s = u at h ⊢
  intro p hp hs n hn m hm
  simp only at hs hn hm ⊢
  have ha : u.agree = true := by simpa [hs] using h
  simp only [State.agree, State.cibs, List.all_map, List.all_eq_true] at ha
  exact allSame_eq (ha p hp) (n, _) (List.mem_map_of_mem hn) (m, _) (List.mem_map_of_mem hm)

/-- `convergesB` asks for more than `agreementB`: where it holds, so does agreement. -/
theorem agreementB_of_convergesB (bounds : Bounds) (s : State) (h : convergesB bounds s = true) :
    agreementB bounds s = true := by
  unfold convergesB at h
  unfold agreementB
  generalize repaired bounds s = u at h ⊢
  generalize settledB bounds u = w
  cases hs : s.settled <;> simp_all

end PcmkVerif.Proofs
