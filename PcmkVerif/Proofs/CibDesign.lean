-- SPDX-License-Identifier: GPL-2.0-or-later
import PcmkVerif.Model.Cib
import PcmkVerif.Model.Cib.Design
import PcmkVerif.Proofs.Cib

/-!
# The model of the copies of the CIB against the design properties

Two directions (`PcmkVerif.Model.Cib.Design` says what the properties are):

* **satisfies**: what the model's functions for a request, a copy, a write, a start and the
  join do has the property (theorems `design_*`), for any node and request, reachable or not. They
  are not about every transition of the model, which combines these functions;
* **can happen**: the model has a step for what the property says may occur (theorems `can_*`,
  each by an example). A model that lacks a step satisfies every property of that step, so the
  first direction alone does not show that it is missing.

These are facts about the model, and say of Pacemaker only what the reading of the code in
the properties does.
-/

namespace PcmkVerif.Proofs

open PcmkVerif.Model
open PcmkVerif.Model.Cib
open PcmkVerif.Model.Cib.Design

/-! ## A step of the model as the properties see it -/

/-- What differs between two contents. -/
def changeOf (a b : List (Key × Val)) : Change :=
  if b = a then .none else if configOf b = configOf a then .other else .config

/-- Whether a note reports that a request failed. -/
def isFailure : Note → Bool
  | .failed .. | .notApplied .. => true
  | _ => false

/-- What the handler's outcome `o` on node `n` shows of an operation. -/
def seen (op : Op) (input : Version) (found mayCreate : Bool) (n : Node) (o : Out) : Processed :=
  { op, before := n.cib.version, after := o.node.cib.version,
    change := changeOf n.cib.content o.node.cib.content, ok := !o.notes.any isFailure, input, found,
    mayCreate, writeBefore := n.dirty, writeAfter := o.node.dirty }

/-- Whether the elements a request needs are in the CIB of `n`. -/
def hasNeeds (n : Node) (needs : List (Key × Val)) : Bool :=
  needs.all fun (k, v) => lookup n.cib.content k == some v

/-- What processing the request `r` of `src` on node `n` shows. The model's `strict` patch is a
`modify` that may not create, and any other patch a `delete`, though the trace validation also uses
one for a daemon's `modify` that succeeded. -/
def seenRequest (n : Node) (src : NodeId) (r : Request) : Processed :=
  let o := processRequest n src r
  match r with
  | .modify k _ => seen .modify n.cib.version (lookup n.cib.content k).isSome true n o
  | .patch _ needs strict =>
    seen (if strict then .modify else .delete) n.cib.version (hasNeeds n needs) false n o
  | .transaction _ => seen .commit n.cib.version true false n o
  | .replace c => seen .replace c.version true false n o

/-- What processing a copy `c` that `src` sent shows. -/
def seenCopy (n : Node) (src : NodeId) (c : Cib) : Processed :=
  seen .sync c.version true false n (processCopy n src c)

/-! ## Contents -/

deriving instance DecidableEq for Request, Msg, Note

instance : LawfulBEq Key where
  eq_of_beq {a b} h := by
    cases a; cases b
    simp only [BEq.beq, instBEqKey.beq] at h
    simpa using h
  rfl {a} := by cases a; simp [BEq.beq, instBEqKey.beq]

theorem configOf_setKey_status (k : Key) (v : Val) (hk : k.status = true) :
    ∀ c, configOf (setKey k v c) = configOf c := by
  intro c
  induction c with
  | nil => simp [setKey, configOf, hk]
  | cons p rest ih =>
    obtain ⟨k', v'⟩ := p
    simp only [configOf] at ih
    unfold setKey
    split
    · rename_i h; have := eq_of_beq h; subst this; simp [configOf, hk]
    · split
      · simp [configOf, hk]
      · simp [configOf, List.filter_cons, ih]

theorem lookup_setKey (k : Key) (v : Val) : ∀ c, lookup (setKey k v c) k = some v := by
  intro c
  induction c with
  | nil => simp [setKey, lookup]
  | cons p rest ih =>
    obtain ⟨k', v'⟩ := p
    unfold setKey
    split
    · simp [lookup]
    · split
      · simp [lookup]
      · rename_i h _
        have hne : (k' == k) = false := by
          simp only [beq_eq_false_iff_ne, ne_eq]; intro e; subst e; simp at h
        simpa [lookup, List.find?_cons, hne] using ih

theorem lookup_configOf (k : Key) (hk : k.status = false) :
    ∀ c, lookup (configOf c) k = lookup c k := by
  intro c
  induction c with
  | nil => rfl
  | cons p rest ih =>
    obtain ⟨k', v'⟩ := p
    simp only [configOf] at ih
    by_cases h : k' = k
    · subst h; simp [lookup, configOf, hk]
    · have hne : (k' == k) = false := by simpa using h
      cases hs : k'.status <;>
        simpa [lookup, configOf, List.filter_cons, List.find?_cons, hne, hs] using ih

theorem changeOf_self (a : List (Key × Val)) : changeOf a a = .none := by simp [changeOf]

/-- A client's `modify` counts its change once. -/
theorem applyModify_counted (c : Cib) (k : Key) (v : Val) :
    (applyModify c k v).1.version = counted c.version (changeOf c.content (applyModify c k v).1.content)
      ∧ ((applyModify c k v).2 = true ↔
        changeOf c.content (applyModify c k v).1.content = .config) := by
  unfold applyModify
  by_cases h : lookup c.content k = some v
  · simp [h, changeOf_self, counted]
  · have hne : setKey k v c.content ≠ c.content := by
      intro e; exact h (e ▸ lookup_setKey k v c.content)
    cases hs : k.status
    · have hc : configOf (setKey k v c.content) ≠ configOf c.content := by
        intro e
        have := congrArg (lookup · k) e
        simp only [lookup_configOf k hs, lookup_setKey] at this
        exact h this.symm
      simp [h, changeOf, hne, hc, counted, bump]
    · simp [h, changeOf, hne, configOf_setKey_status k v hs, counted, bump]

/-- So does a daemon's request. -/
theorem applyPatch_counted (c : Cib) (ch : List (Key × Option Val)) :
    (applyPatch c ch).1.version = counted c.version (changeOf c.content (applyPatch c ch).1.content)
      ∧ ((applyPatch c ch).2 = true ↔
        changeOf c.content (applyPatch c ch).1.content = .config) := by
  unfold applyPatch
  by_cases h : applyChanges c.content ch = c.content
  · simp [h, changeOf_self, counted]
  · by_cases hc : configOf (applyChanges c.content ch) = configOf c.content <;>
      simp [h, hc, changeOf, counted, bump]

/-- What the requests of a transaction have done to its working copy `w` of `c`: nothing, or
changes outside the configuration that raised `num_updates`, or something that raised `epoch`. -/
def Worked (c w : Cib) : Prop :=
  w.version.adminEpoch = c.version.adminEpoch ∧
    (w = c ∨ (w.version.epoch = c.version.epoch ∧ configOf w.content = configOf c.content ∧
        c.version.numUpdates + 1 ≤ w.version.numUpdates) ∨
      c.version.epoch + 1 ≤ w.version.epoch)

theorem Worked.patch {c w : Cib} (h : Worked c w) (ch : List (Key × Option Val)) :
    Worked c (applyPatch w ch).1 := by
  obtain ⟨ha, h⟩ := h
  unfold applyPatch
  by_cases he : applyChanges w.content ch = w.content
  · simpa [he] using ⟨ha, h⟩
  · by_cases hc : configOf (applyChanges w.content ch) = configOf w.content
    · simp only [beq_iff_eq, he, hc, bne_self_eq_false, bump, Worked, Bool.false_eq_true, ↓reduceIte]
      refine ⟨ha, Or.inr ?_⟩
      rcases h with h | h | h
      · subst h; exact Or.inl ⟨rfl, rfl, Int.le_refl _⟩
      · exact Or.inl ⟨h.1, h.2.1, by omega⟩
      · exact Or.inr h
    · have hb : (configOf (applyChanges w.content ch) != configOf w.content) = true := by simp [hc]
      simp only [beq_iff_eq, he, hb, bump, Worked, ↓reduceIte]
      refine ⟨ha, Or.inr (Or.inr ?_)⟩
      rcases h with h | h | h
      · subst h; exact Int.le_refl _
      · omega
      · omega

theorem Worked.fold {c : Cib} (subs : List (List (Key × Option Val))) :
    ∀ w, Worked c w → Worked c (subs.foldl (fun w ch => (applyPatch w ch).1) w) := by
  induction subs with
  | nil => exact fun _ h => h
  | cons ch rest ih => exact fun w h => ih _ (h.patch ch)

/-! ## The model satisfies the properties -/

/-- Every request leaves the version or raises it. -/
theorem design_versionKept (n : Node) (src : NodeId) (r : Request) :
    designVersionKept (seenRequest n src r) := by
  have key : ∀ c : Cib, c = n.cib ∨ Version.LexLt n.cib.version c.version →
      ¬ Lower c.version n.cib.version := by
    intro c h
    rcases h with h | h
    · subst h; simp [Lower]
    · simp only [Version.LexLt] at h; simp only [Lower]; omega
  cases r with
  | modify k v => exact key _ (applyModify_version n.cib k v)
  | patch ch needs strict =>
    simp only [designVersionKept, seenRequest, seen, processRequest]
    split
    · exact key _ (applyPatch_version n.cib ch)
    · exact key _ (Or.inl rfl)
  | transaction subs => exact key _ (applyTransaction_version n.cib subs)
  | replace c =>
    simp only [designVersionKept, seenRequest, seen, processRequest]
    split
    · exact key _ (Or.inl rfl)
    · rename_i d h; exact key _ (applyClientReplace_version _ _ _ h)

/-- Nor does a copy that a peer sent lower the version. -/
theorem design_versionKept_copy (n : Node) (src : NodeId) (c : Cib) :
    designVersionKept (seenCopy n src c) := by
  simp only [designVersionKept, seenCopy, seen, processCopy_cib]
  split
  · rename_i h; have := replaceCheck_ok_le _ _ h; simp only [Lower]; omega
  · simp [Lower]

/-- A `modify` or `delete` counts its change once. -/
theorem design_counted (n : Node) (src : NodeId) (r : Request) :
    designCounted (seenRequest n src r) := by
  cases r with
  | modify k v => exact fun _ _ => (applyModify_counted n.cib k v).1
  | patch ch needs strict =>
    simp only [designCounted, seenRequest, seen, processRequest]
    split
    · exact fun _ _ => (applyPatch_counted n.cib ch).1
    · intro _ _; simp [changeOf_self, counted]
  | transaction subs => intro _ h; simp [seenRequest, seen] at h
  | replace c => intro _ h; simp [seenRequest, seen] at h

/-- A transaction counts its requests and once more. -/
theorem design_commitCounted (n : Node) (src : NodeId) (r : Request) :
    designCommitCounted (seenRequest n src r) := by
  cases r with
  | modify k v => intro _ h; simp [seenRequest, seen] at h
  | patch ch needs strict => intro _ h; cases strict <;> simp [seenRequest, seen] at h
  | replace c => intro _ h; simp [seenRequest, seen] at h
  | transaction subs =>
    intro _ _
    simp only [seenRequest, seen, processRequest, applyTransaction]
    have hw := Worked.fold (c := n.cib) subs n.cib ⟨rfl, Or.inl rfl⟩
    generalize subs.foldl (fun w ch => (applyPatch w ch).1) n.cib = w at hw
    obtain ⟨ha, hw⟩ := hw
    by_cases he : w = n.cib
    · simp [he, changeOf_self]
    · by_cases hc : configOf w.content = configOf n.cib.content
      · simp only [beq_iff_eq, he, hc, bne_self_eq_false, bump, Bool.false_eq_true, ↓reduceIte]
        refine ⟨ha, ?_, ?_⟩
        · intro h; simp only [changeOf, hc] at h; split at h <;> simp_all
        · intro _
          rcases hw with h | h | h
          · exact absurd h he
          · exact Or.inl ⟨h.1, by omega⟩
          · exact Or.inr (by omega)
      · have hb : (configOf w.content != configOf n.cib.content) = true := by simp [hc]
        simp only [beq_iff_eq, he, hb, bump, ↓reduceIte]
        refine ⟨ha, ?_, ?_⟩
        · intro _
          rcases hw with h | h | h
          · exact absurd h he
          · exact absurd h.2.1 hc
          · exact ⟨by omega, by simp⟩
        · intro h
          have : w.content ≠ n.cib.content := fun e => hc (by rw [e])
          simp [changeOf, this, hc] at h

/-- A request that fails changes nothing. -/
theorem design_failureKeeps (n : Node) (src : NodeId) (r : Request) :
    designFailureKeeps (seenRequest n src r) := by
  cases r with
  | modify k v => intro h; simp [seenRequest, seen, processRequest, isFailure] at h
  | transaction subs => intro h; simp [seenRequest, seen, processRequest, isFailure] at h
  | patch ch needs strict =>
    simp only [designFailureKeeps, seenRequest, seen, processRequest]
    split
    · intro h; simp [isFailure] at h
    · intro _; simp [changeOf_self]
  | replace c =>
    simp only [designFailureKeeps, seenRequest, seen, processRequest]
    split
    · intro _; simp [changeOf_self]
    · intro h; simp [isFailure] at h

/-- Nor does a copy that is refused. -/
theorem design_failureKeeps_copy (n : Node) (src : NodeId) (c : Cib) :
    designFailureKeeps (seenCopy n src c) := by
  simp only [designFailureKeeps, seenCopy, seen, processCopy]
  split
  · intro h; simp [isFailure] at h
  · intro _; simp [changeOf_self]

/-- A `modify` of what is missing fails unless it may create it; a `delete` succeeds. -/
theorem design_missing (n : Node) (src : NodeId) (r : Request) :
    designMissing (seenRequest n src r) := by
  cases r with
  | modify k v => simp [designMissing, seenRequest, seen, processRequest, isFailure]
  | transaction subs => simp [designMissing, seenRequest, seen]
  | replace c => simp [designMissing, seenRequest, seen]
  | patch ch needs strict =>
    simp only [designMissing, seenRequest, seen, processRequest, hasNeeds]
    generalize needs.all _ = b
    cases b <;> cases strict <;> simp [isFailure, changeOf_self]

theorem replaceCheck_ok_iff (e i : Version) : replaceCheck e i = .ok ↔ ¬ Lower i e := by
  unfold replaceCheck Lower
  constructor
  · intro h; repeat' split at h
    all_goals first | (exact absurd h (by decide)) | omega
  · intro h; repeat' split
    all_goals first | rfl | (exfalso; omega)

/-- A client's replacement is taken exactly when it is not lower, and counted on from its own
version. -/
theorem design_replaced (n : Node) (src : NodeId) (r : Request) :
    designReplaced (seenRequest n src r) := by
  cases r with
  | modify k v => simp [designReplaced, seenRequest, seen]
  | transaction subs => simp [designReplaced, seenRequest, seen]
  | patch ch needs strict => cases strict <;> simp [designReplaced, seenRequest, seen]
  | replace c =>
    simp only [designReplaced, seenRequest, seen, processRequest, applyClientReplace]
    have hi := replaceCheck_ok_iff n.cib.version c.version
    by_cases h : replaceCheck n.cib.version c.version = .ok
    · by_cases he : c = n.cib
      · subst he
        simp [isFailure, changeOf_self, Lower, h]
      · simp only [h, he, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, beq_iff_eq]
        refine ⟨fun _ => by simpa [isFailure] using hi.mp h, by simp, fun _ _ => ?_⟩
        by_cases hx : c.content = n.cib.content
        · have hv : c.version ≠ n.cib.version := by
            intro hv; apply he; cases c; cases hn : n.cib; simp_all
          simp [bump, counted, changeOf, hx, hv]
        · by_cases hc : configOf c.content = configOf n.cib.content <;>
            simp [bump, counted, changeOf, hx, hc]
    · have : (replaceCheck n.cib.version c.version != .ok) = true := by simpa using h
      simp only [this, ↓reduceIte]
      have hl := (not_congr hi).mp h
      simpa [isFailure] using hl

/-- A copy that a peer sent is taken exactly when it is not lower, and keeps its version. -/
theorem design_replaced_copy (n : Node) (src : NodeId) (c : Cib) :
    designReplaced (seenCopy n src c) := by
  have hi := replaceCheck_ok_iff n.cib.version c.version
  simp only [designReplaced, seenCopy, seen, processCopy]
  by_cases h : replaceCheck n.cib.version c.version = .ok
  · simpa [h, isFailure] using hi.mp h
  · have hl := (not_congr hi).mp h
    simpa [h, isFailure] using hl

/-- A write becomes pending on a change of the configuration and on every success of a
transaction or a replacement. -/
theorem design_writePending (n : Node) (src : NodeId) (r : Request) :
    designWritePending (seenRequest n src r) := by
  cases r with
  | modify k v =>
    simp [designWritePending, seenRequest, seen, processRequest, isFailure,
      (applyModify_counted n.cib k v).2]
  | transaction subs => simp [designWritePending, seenRequest, seen, processRequest, isFailure]
  | patch ch needs strict =>
    simp only [designWritePending, seenRequest, seen, processRequest]
    split
    · cases strict <;> simp [isFailure, (applyPatch_counted n.cib ch).2]
    · cases strict <;> simp [isFailure, changeOf_self]
  | replace c =>
    simp only [designWritePending, seenRequest, seen, processRequest]
    split <;> simp [isFailure]

/-- So it does for a copy that is taken. -/
theorem design_writePending_copy (n : Node) (src : NodeId) (c : Cib) :
    designWritePending (seenCopy n src c) := by
  simp only [designWritePending, seenCopy, seen, processCopy]
  split <;> simp [isFailure]

/-- Whether a content has an element of the status section. -/
def hasStatus (c : List (Key × Val)) : Bool := c.any fun (k, _) => k.status && !k.root

/-- The attributes of the element `cib` itself in a content. -/
def rootOf (c : List (Key × Val)) : List (Key × Val) := c.filter fun (k, _) => k.status && k.root

/-- A node's CIB in memory and on disk as the properties see them. -/
def diskOf (n : Node) : Disk :=
  { memory := n.cib.version, disk := n.disk.version, diskHasStatus := hasStatus n.disk.content,
    memoryHasStatus := hasStatus n.cib.content,
    sameConfig := configOf n.disk.content == configOf n.cib.content,
    sameRoot := rootOf n.disk.content == rootOf n.cib.content, writePending := n.dirty }

theorem hasStatus_savedOf (c : List (Key × Val)) : hasStatus (savedOf c) = false := by
  simp only [hasStatus, savedOf, List.any_filter, List.any_eq_false]
  rintro ⟨k, _⟩ _
  cases k.status <;> cases k.root <;> simp

theorem configOf_savedOf (c : List (Key × Val)) : configOf (savedOf c) = configOf c := by
  simp only [configOf, savedOf, List.filter_filter]
  congr 1
  funext ⟨k, _⟩
  cases k.status <;> cases k.root <;> simp

theorem rootOf_savedOf (c : List (Key × Val)) : rootOf (savedOf c) = rootOf c := by
  simp only [rootOf, savedOf, List.filter_filter]
  congr 1
  funext ⟨k, _⟩
  cases k.status <;> cases k.root <;> simp

/-- What a write leaves on disk. -/
theorem design_written (n : Node) : designWritten (diskOf (writeDisk n)) := by
  simp [designWritten, diskOf, writeDisk, hasStatus_savedOf, configOf_savedOf, rootOf_savedOf]

/-- What a node starts with. -/
theorem design_started (disk : Cib) : designStarted (diskOf (startFromDisk disk)) := by
  simp [designStarted, diskOf, startFromDisk, hasStatus_savedOf, configOf_savedOf, rootOf_savedOf]

/-! ## The join -/

theorem compareVersions_lt_iff (a b : Version) : compareVersions a b = .lt ↔ Lower a b := by
  unfold compareVersions Lower
  by_cases h1 : a.adminEpoch = b.adminEpoch <;> by_cases h2 : a.epoch = b.epoch <;>
    simp [h1, h2, Int.compare_eq_lt] <;> omega

theorem compareVersions_eq_iff (a b : Version) : compareVersions a b = .eq ↔ a = b := by
  unfold compareVersions
  cases a; cases b
  rename_i a1 a2 a3 b1 b2 b3
  by_cases h1 : a1 = b1 <;> by_cases h2 : a2 = b2 <;> simp [h1, h2]

/-- An offer that the DC accepts becomes the best as the property says. -/
theorem design_bestOffer_accept (dc m : NodeId) (v : Version) (best : Option (NodeId × Version)) :
    designBestOffer (.accept m (m == dc) v) best (betterOffer dc best m v) := by
  unfold designBestOffer betterOffer
  cases best with
  | none => rfl
  | some p =>
    obtain ⟨b, bv⟩ := p
    have hl := compareVersions_lt_iff bv v
    have he := compareVersions_eq_iff bv v
    cases h : compareVersions bv v
    · have := hl.mp h; simp [this, h]
    · have e := he.mp h
      subst e
      by_cases hd : m = dc <;> simp [hd, Lower, h]
    · have n1 : ¬ Lower bv v := fun x => by rw [hl.mpr x] at h; cases h
      have n2 : bv ≠ v := fun x => by rw [he.mpr x] at h; cases h
      simp [n1, n2, h]

/-- An offer to one node keeps the best offer. -/
theorem design_bestOffer_offerOne (j : Join) (d n : NodeId) (reoffer : Bool) :
    designBestOffer .offerOne j.best (j.offerOne d n reoffer).best := rfl

theorem node_of_modifyNode (t s : State) (n : NodeId) (f : Node → Node)
    (h : t.nodes = (s.modifyNode n f).nodes) (hn : n < t.nodes.length) :
    t.node n = f (s.node n) := by
  simp only [h, State.modifyNode, State.setNode, List.length_set] at hn
  simp [State.node, h, State.modifyNode, State.setNode, List.getD_eq_getElem?_getD, hn]

/-- A new round of a join, which a node that is elected starts, holds no best offer. -/
theorem design_bestOffer_round (s : State) (n : NodeId) (e : Event) (t : State)
    (h : (e, t) ∈ gen s (.elect n)) (hn : n < t.nodes.length) :
    ∃ j, (t.node n).join = some j ∧ designBestOffer .round none j.best := by
  obtain ⟨_, _, h⟩ := List.mem_map.mp h
  have ht := (Prod.mk.inj h).2.symm
  have hnodes := congrArg State.nodes ht
  dsimp only at hnodes
  have hnode := node_of_modifyNode t _ n _ hnodes hn
  exact ⟨_, congrArg Node.join hnode, by simp [designBestOffer]⟩

/-- So does the loss of nodes, for the DC of the nodes that stay. -/
theorem design_bestOffer_leave (s : State) (group : List NodeId) (d : NodeId)
    (hg : group.isEmpty = false) (hd : s.dcOf group = some d) (hn : d < s.nodes.length) :
    designBestOffer .leave ((s.node d).join.bind (·.best))
      (((s.afterLoss group).node d).join.bind (·.best)) := by
  simp only [State.afterLoss, hg, hd, designBestOffer, Bool.false_eq_true, ↓reduceIte]
  rw [node_of_modifyNode _ s d _ rfl (by simpa [State.modifyNode, State.setNode] using hn)]
  cases h : (s.node d).join <;> simp [h]

/-- What the acceptance of an offer of `m` by the DC `d` from `s` to `t` shows, when `m` answered
with version `v`: `compared` is the version that the DC records for the offer. -/
def Accepts (s t : State) (d m : NodeId) (v : Version) (r : JoinRequest) : Prop :=
  r.answered = v ∧ r.accepted = (s.node m).cib.version ∧
    ∃ j j', (s.node d).join = some j ∧ (t.node d).join = some j' ∧
      j'.offered = j.offered ++ [(m, r.compared)] ∧ j'.best = betterOffer d j.best m r.compared

/-- An answer has the version that the node's CIB has at that step. -/
theorem design_offerVersion_answer (s : State) (m d : NodeId) (hm : m < s.nodes.length) (e : Event)
    (t : State) (h : (e, t) ∈ gen s (.answer m d)) :
    (t.node m).answers = (s.node m).answers ++ [(d, (s.node m).cib.version)] := by
  have ht := (Prod.mk.inj (List.mem_singleton.mp h)).2
  subst ht
  simp [State.modifyNode, State.setNode, State.node, List.getD_eq_getElem?_getD, hm]

/-- The DC compares the version of the oldest answer to it, whatever the version of the node's CIB
is by then, where the model has answers as steps of their own (`Bounds.answers`). -/
theorem design_offerVersion_accept (s : State) (d m : NodeId) (hd : d < s.nodes.length)
    (hb : s.budget.answers = true) (e : Event) (t : State) (h : (e, t) ∈ gen s (.offer d m)) :
    ∃ v r, ((s.node m).answers.find? (·.1 == d)).map (·.2) = some v ∧ Accepts s t d m v r ∧
      designOfferVersion r := by
  delta gen at h
  simp only [State.offerVersion, hb, ite_true] at h
  split at h
  · rename_i j v hj hv
    have ht := (Prod.mk.inj (List.mem_singleton.mp h)).2
    subst ht
    refine ⟨v, ⟨v, (s.node m).cib.version, v⟩, hv, ⟨rfl, rfl, j,
      { j with offered := j.offered ++ [(m, v)], best := betterOffer d j.best m v }, hj, ?_, rfl,
      rfl⟩, rfl⟩
    by_cases hmd : m = d <;>
      simp [State.modifyNode, State.setNode, State.node, List.getD_eq_getElem?_getD, hd, hmd]
  · cases h

/-- From `s` to `t`, the DC `d` asks for the CIB of `host`: it sends its own to all, or a request
to `host` to do so, or has made such a request to its CIB manager. -/
def Asks (s t : State) (d host : NodeId) : Prop :=
  (host = d ∧ (t.node d).outbox = (s.node d).outbox ++ [(none, .replace (s.node d).cib)]) ∨
  (∃ held, (t.node d).outbox = (s.node d).outbox ++ [(none, .syncToAll host held)]) ∨
  (t.node d).lateSyncs = (s.node d).lateSyncs ++ [host]

/-- The DC asks for the CIB of the node with the best offer it holds, or, when that node is gone,
starts over. -/
theorem design_finalized (s : State) (d : NodeId) (j : Join) (hj : (s.node d).join = some j)
    (hn : d < s.nodes.length) (e : Event) (t : State) (h : (e, t) ∈ gen s (.finalize d)) :
    ∃ host, e.notes = [.finalized d host] ∧ designFinalized d host j.best ∧
      (Asks s t d host ∨
        (host ≠ d ∧ ((s.partOf d).contains host && s.running host) = false ∧
          t = s.unjoin (s.partOf d))) := by
  have hd : ∀ x : Node, (s.setNode d x).node d = x := by
    intro x; simp [State.node, State.setNode, List.getD_eq_getElem?_getD, hn]
  refine ⟨(j.best.map (·.1)).getD d, ?_⟩
  delta gen at h
  simp only [hj] at h
  split at h
  · rename_i hc
    simp only [List.mem_singleton, Prod.mk.injEq] at h
    simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, Bool.not_eq_true'] at hc
    refine ⟨by rw [h.1], by simp [designFinalized], Or.inr ⟨hc.1, hc.2, h.2⟩⟩
  · simp only [List.mem_cons, Prod.mk.injEq] at h
    rcases h with h | h
    · refine ⟨by rw [h.1], by simp [designFinalized], Or.inl ?_⟩
      rw [h.2]
      simp only [Asks, State.apply, hd, finalize]
      cases hb : j.best with
      | none => simp
      | some p =>
        by_cases hp : p.1 = d
        · simp [hp]
        · simp [hp]
    · split at h
      · simp only [List.mem_singleton, Prod.mk.injEq] at h
        refine ⟨by rw [h.1], by simp [designFinalized], Or.inl (Or.inr (Or.inr ?_))⟩
        rw [h.2]
        rw [node_of_modifyNode _ _ d _ rfl (by simpa [State.modifyNode, State.setNode] using hn)]
        rfl
      · simp at h

/-- What processing the answer `c` of `src` to the round `seq` shows, where the digests differ when
the CIBs do or their elements are in different orders (`reordered`). -/
def seenAnswer (n : Node) (src : NodeId) (seq : Nat) (c : Cib) (skip : List Key)
    (reordered : Bool) : DigestAnswer :=
  { latest := seq == n.pingSeq, modified := n.pingModified,
    digestsDiffer := reordered || !sameDigest skip c n.cib, alike := sameDigest skip c n.cib,
    copied := decide ((processPong n src seq c skip reordered).sends = [(some src, .replace n.cib)]) }

/-- The primary sends its CIB to a peer exactly when the peer answers its last request, its CIB was not
marked as modified since (`Node.pingModified`: by an update, also one that changed nothing), and the
digests differ. That they do when the CIBs do holds by the definition of `seenAnswer`, and says
nothing about `processPong`. -/
theorem design_digestCopy (n : Node) (src : NodeId) (seq : Nat) (c : Cib) (skip : List Key)
    (reordered : Bool) : designDigestCopy (seenAnswer n src seq c skip reordered) := by
  refine ⟨?_, fun h => by simp only [seenAnswer] at h ⊢; simp [h]⟩
  simp only [seenAnswer, processPong]
  split
  · rename_i h
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at h
    exact ⟨fun _ => ⟨h.1.1, h.1.2, h.2⟩, fun _ => decide_eq_true rfl⟩
  · rename_i h
    constructor
    · intro h; simp at h
    · rintro ⟨h₁, h₂, h₃⟩; exact absurd (by simp only [h₁, h₂, h₃]; rfl) h

/-! ## What the properties say can happen, the model does -/

/-- A node with an element in the configuration, and an empty disk. -/
def plainNode : Node := { cib := { version := ⟨0, 2, 0⟩, content := [(⟨false, 0, false⟩, 1)] },
                          disk := initialCib }

/-- A `modify` of a missing element can fail, a `delete` of one can succeed. -/
theorem can_missing :
    (∃ n src r, (seenRequest n src r).op = .modify ∧ (seenRequest n src r).ok = false) ∧
    (∃ n src r, (seenRequest n src r).op = .delete ∧ (seenRequest n src r).found = false ∧
      (seenRequest n src r).ok = true) :=
  ⟨⟨plainNode, 0, .patch [] [(⟨true, 0, false⟩, 1)] true, by decide⟩,
   ⟨plainNode, 0, .patch [] [(⟨true, 0, false⟩, 1)] false, by decide⟩⟩

/-- A replacement and a copy can be refused, and taken at an equal version with other contents. -/
theorem can_replaced :
    (∃ n src r, (seenRequest n src r).op = .replace ∧ (seenRequest n src r).ok = true ∧
      (seenRequest n src r).input = (seenRequest n src r).before ∧
      (seenRequest n src r).change = .config) ∧
    (∃ n src r, (seenRequest n src r).op = .replace ∧ (seenRequest n src r).ok = false) ∧
    (∃ n src c, (seenCopy n src c).ok = false) ∧
    (∃ n src c, (seenCopy n src c).ok = true ∧ (seenCopy n src c).input = (seenCopy n src c).before ∧
      (seenCopy n src c).change = .config) :=
  ⟨⟨plainNode, 0, .replace { version := ⟨0, 2, 0⟩ }, by decide⟩,
   ⟨plainNode, 0, .replace initialCib, by decide⟩, ⟨plainNode, 0, initialCib, by decide⟩,
   ⟨plainNode, 0, { version := ⟨0, 2, 0⟩ }, by decide⟩⟩

/-- A transaction that changes nothing, and one that changes only the status section, can make a
write pending. -/
theorem can_writePending :
    (∃ n src r, (seenRequest n src r).op = .commit ∧ (seenRequest n src r).change = .none ∧
      (seenRequest n src r).writeBefore = false ∧ (seenRequest n src r).writeAfter = true) ∧
    (∃ n src r, (seenRequest n src r).op = .commit ∧ (seenRequest n src r).change = .other ∧
      (seenRequest n src r).writeBefore = false ∧ (seenRequest n src r).writeAfter = true) :=
  ⟨⟨plainNode, 0, .transaction [], by decide⟩,
   ⟨plainNode, 0, .transaction [[(⟨true, 0, false⟩, some 1)]], by decide⟩⟩

/-- Take the kinds of `ks` in turn, each its first transition (the state itself once a kind has
none). -/
def follow (s : State) (ks : List Kind) : State :=
  ks.foldl (fun s k => ((gen s k).head?.map (·.2)).getD s) s

/-- A CIB manager that stops being the primary belongs to a part that elects a DC, or its node is not
the DC any more. -/
theorem design_stepDown (bounds : Bounds) (s : State) (n : NodeId)
    (h : Kind.demote n ∈ kinds bounds s) :
    designStepDown (s.unjoined.contains n) (s.node n).dc := by
  have hi : ∀ (c : Prop) [Decidable c] (a b : List Kind),
      (Kind.demote n ∈ if c then a else b) ↔
        if c then Kind.demote n ∈ a else Kind.demote n ∈ b := by
    intro c _ a b; split <;> rfl
  simp only [kinds, kindsWith, daemonKinds, List.mem_append, List.mem_map, List.mem_flatMap,
    List.mem_filter, hi,
    List.mem_cons, reduceCtorEq, List.not_mem_nil, and_false, exists_false, or_false, false_or,
    ite_self, Kind.demote.injEq, exists_eq_right] at h
  rcases h with ⟨_, h⟩ | ⟨a, _, h⟩
  · simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true'] at h
    rcases h.2 with h | h
    · exact Or.inr h
    · exact Or.inl h.2
  · split at h
    · split at h <;> simp at h
    · cases h

/-- The primary may step down while its part elects and it still counts as the DC, and another node
takes over after that. -/
theorem can_stepDown :
    ∃ (b : Bounds) (s : State), Kind.demote 0 ∈ kinds b s ∧ (s.node 0).dc = true ∧
      (((follow s [.demote 0]).node 0).primary = false) ∧
      Kind.elect 1 ∈ kinds b (follow s [.demote 0]) := by
  let b : Bounds := { nodes := 2, reelections := 1, earlyDemotes := true }
  exact ⟨b, follow (initial b) [.reelect 0], by decide +kernel⟩

/-- The controller's state that a node of the model stands for, as far as the join goes: a node
that waits for an election is in `election`, a DC whose join waits for offers in `integration`,
one that asked another node for its CIB in `finalizeJoin`, any other DC in `idle` (which
stands for `policyEngine` and `transitionEngine` too: the model has no transitions), and
any other node in `notDc`. The model has no `pending`, `releaseDc` or `recovery`. -/
def fsaOf (s : State) (n : NodeId) : FsaState :=
  if s.unjoined.contains n then .election
  else if (s.node n).dc then
    match (s.node n).join with
    | some j => if !j.finalized then .integration
        else if j.syncFrom.isSome then .finalizeJoin else .idle
    | none => .idle
  else .notDc

/-- Whether the step from `s` to `t` takes node `n` from the state `a` as the table says for
`input`, where `m` is the node that the input is about: to the state it names, and

* for an offer to one node, `m` is among the nodes whose offer `n` waits for, and `n` keeps the best
  offer it held;
* for a new round, `n` waits for offers and holds none;
* for a request to process, `n` had not accepted one from `m` before, and has now;
* for the end of the offers, `n`'s join was not finalized before, and is now. -/
def follows (a : FsaState) (input : Input) (n m : NodeId) (s t : State) : Prop :=
  fsaOf s n = a ∧ fsaOf t n = (designTable a input).1 ∧
    let j := (s.node n).join
    let j' := (t.node n).join
    match (designTable a input).2 with
    | .offerOne => (j.bind (·.best)).isSome = true ∧ j'.bind (·.best) = j.bind (·.best) ∧
        j'.any (fun j => !j.finalized && j.members.contains m && !j.offered.any (·.1 == m)) = true
    | .offerAll => j'.any (fun j => j.members.contains n && j.offered.isEmpty && j.best.isNone) = true
    | .processRequest => j.any (fun j => !j.offered.any (·.1 == m)) = true ∧
        j'.any (fun j => j.offered.any (·.1 == m)) = true
    | .finalize => j.any (!·.finalized) = true ∧ j'.any (·.finalized) = true
    | .none => True

instance (a : FsaState) (input : Input) (n m : NodeId) (s t : State) :
    Decidable (follows a input n m s t) := by
  unfold follows; dsimp only; split <;> infer_instance

/-- The model has a step that takes some node `n` from the state `a` as the table says for `input`,
by an event that `isInput s n m` accepts as that input to `n`, about the node `m`. -/
def Takes (a : FsaState) (input : Input) (isInput : State → NodeId → NodeId → Action → Bool) : Prop :=
  ∃ (bounds : Bounds) (s : State) (n m : NodeId) (e : Event) (t : State),
    (e, t) ∈ next bounds s ∧ isInput s n m e.action = true ∧ follows a input n m s t

theorem takes_of {a : FsaState} {input : Input} {isInput : State → NodeId → NodeId → Action → Bool}
    (bounds : Bounds) (s : State) (n m : NodeId)
    (h : ((next bounds s).any fun (e, t) =>
      isInput s n m e.action && decide (follows a input n m s t)) = true) :
    Takes a input isInput := by
  obtain ⟨⟨e, t⟩, hm, h⟩ := List.any_eq_true.mp h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  exact ⟨bounds, s, n, m, e, t, hm, h⟩

/-- Node 0, the primary, is to process the answer of node 1 to its request for digests: when both
have the same CIB, or (`ahead`) when node 1 changed its own while apart. -/
def answered (ahead : Bool) : State :=
  follow (initial { nodes := 2, partition := 1, modifies := 1, pings := 1, reorders := 1 })
    ((if ahead then [.partition [0, 1] [1], .modify 1 ⟨false, 0, false⟩ 1, .order 1, .deliver 1,
        .merge [0] [1] (some false)] else []) ++
      [.ping 0, .order 0] ++
      (if ahead then [.deliver 1, .deliver 1, .deliver 0, .deliver 0] else []) ++
      [.deliver 1, .order 1, .deliver 0])

/-- A primary that compares the digest of a peer sends it a copy when their CIBs differ, and may when
they do not in the model, as the order of the elements may. -/
theorem can_digestCopy (ahead : Bool) :
    ∃ (s : State) (seq : Nat) (c : Cib) (e : Event) (t : State),
      (e, t) ∈ next s.budget s ∧ e.action = .deliver 0 (.msg 1 (.pong seq c) true) ∧
      sameDigest [] c (s.node 0).cib = !ahead ∧ e.notes = [.differs 1 (s.node 0).cib.version c.version] ∧
      (t.node 0).outbox = (s.node 0).outbox ++ [(some 1, .replace (s.node 0).cib)] := by
  have key : ((next (answered ahead).budget (answered ahead)).any fun (e, t) =>
      match e.action with
      | .deliver 0 (.msg 1 (.pong _ c) true) =>
        decide (sameDigest [] c ((answered ahead).node 0).cib = !ahead) &&
        decide (e.notes = [.differs 1 ((answered ahead).node 0).cib.version c.version]) &&
        decide ((t.node 0).outbox = ((answered ahead).node 0).outbox ++
          [(some 1, .replace ((answered ahead).node 0).cib)])
      | _ => false) = true := by cases ahead <;> decide +kernel
  obtain ⟨⟨e, t⟩, hm, h⟩ := List.any_eq_true.mp key
  dsimp only at h
  split at h
  · rename_i seq c ha
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    exact ⟨answered ahead, seq, c, e, t, hm, ha, h.1.1, h.1.2, h.2⟩
  · cases h

/-- Bounds with room for the steps of the examples below. -/
def exampleBounds : Bounds :=
  { nodes := 3, partition := 2, modifies := 1, crashReboot := 1, reoffers := 1 }

/-- Three nodes, all parted: node 0 is a DC whose join is done, the others wait for an election. -/
def apart : State :=
  follow (initial exampleBounds) [.partition [0, 1, 2] [2], .partition [0, 1] [1]]

/-- Node 0 waits for the offer of node 1, which joined it again. -/
def integrating : State := follow apart [.merge [0] [1] (some false)]

/-- Node 1 changed its CIB while apart, so node 0's join has its offer as the best. -/
def integrated : State :=
  follow apart [.modify 1 ⟨false, 0, false⟩ 1, .order 1, .deliver 1, .deliver 1, .deliver 1,
    .merge [0] [1] (some false), .offer 0 1]

/-- Node 0 asked node 1 for its CIB. -/
def finalizing : State := follow integrated [.finalize 0]

/-- Node 0, a DC, waits for the answer of node 1 to its offer of a join. -/
def offering : State :=
  follow (initial { exampleBounds with answers := true }) [.reoffer 0 1]

/-- What node 1 does after it answered, before the DC accepts: its CIB changes. -/
def changing : List Kind := [.modify 1 ⟨false, 0, false⟩ 1, .order 1, .deliver 1]

/-- **An offer may be older than the CIB** of the node that made it when the DC accepts it: node 1
answers with the version it has (from `s₀` to `s₁`), then other steps follow (to `s`), and the DC
records the version of the answer, which is not the one that node 1 has by then. -/
theorem can_offerVersion :
    ∃ (s₀ s₁ s t : State) (e₀ e : Event) (ks : List Kind) (r : JoinRequest),
      (e₀, s₁) ∈ next s₀.budget s₀ ∧ e₀.action matches .answer 1 0 ∧
      (s₁.node 1).answers = [(0, (s₀.node 1).cib.version)] ∧ s = follow s₁ ks ∧
      (e, t) ∈ next s.budget s ∧ e.action matches .offer 0 1 ∧
      Accepts s t 0 1 (s₀.node 1).cib.version r ∧ designOfferVersion r ∧
      r.accepted ≠ r.compared := by
  have key : ((next offering.budget offering).any fun (e₀, s₁) =>
      (e₀.action matches .answer 1 0) &&
      decide ((s₁.node 1).answers = [(0, (offering.node 1).cib.version)]) &&
      let s := follow s₁ changing
      decide ((s.node 1).cib.version ≠ (offering.node 1).cib.version) &&
      (next s.budget s).any fun (e, t) => (e.action matches .offer 0 1) &&
        match (s.node 0).join, (t.node 0).join with
        | some j, some j' =>
          decide (j'.offered = j.offered ++ [(1, (offering.node 1).cib.version)]) &&
            decide (j'.best = betterOffer 0 j.best 1 (offering.node 1).cib.version)
        | _, _ => false) = true := by decide +kernel
  obtain ⟨⟨e₀, s₁⟩, hm₀, h⟩ := List.any_eq_true.mp key
  simp only [Bool.and_eq_true] at h
  obtain ⟨⟨ha₀, hans⟩, hne, h⟩ := h
  obtain ⟨⟨e, t⟩, hm, h⟩ := List.any_eq_true.mp h
  simp only [Bool.and_eq_true] at h
  obtain ⟨ha, h⟩ := h
  refine ⟨offering, s₁, follow s₁ changing, t, e₀, e, changing,
    ⟨(offering.node 1).cib.version, ((follow s₁ changing).node 1).cib.version,
      (offering.node 1).cib.version⟩, hm₀, ha₀, of_decide_eq_true hans, rfl, hm, ha,
    ⟨rfl, rfl, ?_⟩, rfl, of_decide_eq_true hne⟩
  split at h
  · rename_i j j' hj hj'
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    exact ⟨j, j', hj, hj', h.1, h.2⟩
  · cases h

/-- Node `m` appears in the part of `n`, for a DC there to offer it a join: their parts merge
without an election, or `m` starts. -/
def appears (_s : State) (n m : NodeId) : Action → Bool
  | .merge a b (some _) => (a.contains n && b.contains m) || (b.contains n && a.contains m)
  | .boot m' part (some _) => m' == m && part.contains n
  | _ => false

/-- The same, but only by parts that merge. -/
def merges (s : State) (n m : NodeId) (a : Action) : Bool :=
  appears s n m a && a matches .merge ..

/-- The DC `n` offers a join to `m` on its request. -/
def requests (_s : State) (n m : NodeId) : Action → Bool
  | .reoffer d m' => d == n && m' == m
  | _ => false

/-- The DC `n` accepts the request of `m` to join. -/
def accepts (_s : State) (n m : NodeId) : Action → Bool
  | .offer d m' => d == n && m' == m
  | _ => false

/-- An election starts in the part of `n`: it merges with that of `m` into one that must elect, or
`m`, which was in it, stops. -/
def startsElection (s : State) (n m : NodeId) : Action → Bool
  | .merge a b none => (a.contains n && b.contains m) || (b.contains n && a.contains m)
  | .crash m' => m' == m && m != n && (s.partOf n).contains m
  | _ => false

/-- `n` is elected. -/
def wins (_s : State) (n _m : NodeId) : Action → Bool
  | .elect n' => n' == n
  | _ => false

/-- The offers to `n` are complete, and it finalizes. -/
def finalizes (_s : State) (n _m : NodeId) : Action → Bool
  | .finalize n' => n' == n
  | _ => false

/-- **A node that appears** is offered a join by a DC in any phase of its own, without an election
and with the best offer it held; the state of a node that waits for an election or is not
the DC stays. -/
theorem can_table_nodeJoin :
    Takes .idle .nodeJoin merges ∧
    Takes .integration .nodeJoin appears ∧ Takes .finalizeJoin .nodeJoin appears ∧
    Takes .election .nodeJoin appears ∧ Takes .notDc .nodeJoin appears :=
  ⟨takes_of exampleBounds apart 0 1 (by decide +kernel),
   takes_of exampleBounds integrating 0 2 (by decide +kernel),
   takes_of exampleBounds finalizing 0 2 (by decide +kernel),
   takes_of exampleBounds (follow apart [.merge [0] [1], .crash 2]) 1 2 (by decide +kernel),
   takes_of exampleBounds (follow (initial exampleBounds) [.crash 2]) 1 2 (by decide +kernel)⟩

/-- **A request to join** is processed in the phase of the offers, and else answered with an offer. -/
theorem can_table_joinRequest :
    Takes .idle .joinRequest requests ∧ Takes .integration .joinRequest accepts ∧
    Takes .finalizeJoin .joinRequest requests :=
  ⟨takes_of exampleBounds (initial exampleBounds) 0 1 (by decide +kernel),
   takes_of exampleBounds integrating 0 1 (by decide +kernel),
   takes_of exampleBounds finalizing 0 1 (by decide +kernel)⟩

/-- **An election** can start from every state the model has. -/
theorem can_table_election :
    Takes .idle .election startsElection ∧ Takes .integration .election startsElection ∧
    Takes .finalizeJoin .election startsElection ∧ Takes .notDc .election startsElection ∧
    Takes .election .election startsElection :=
  ⟨takes_of exampleBounds apart 0 1 (by decide +kernel),
   takes_of exampleBounds integrating 0 2 (by decide +kernel),
   takes_of exampleBounds finalizing 0 2 (by decide +kernel),
   takes_of exampleBounds (initial exampleBounds) 1 0 (by decide +kernel),
   takes_of exampleBounds apart 1 0 (by decide +kernel)⟩

/-- **An election won** starts a new round of the join, and **complete offers** its end. -/
theorem can_table_phases :
    Takes .election .electionDc wins ∧ Takes .integration .integrated finalizes :=
  ⟨takes_of exampleBounds apart 1 1 (by decide +kernel),
   takes_of exampleBounds integrated 0 0 (by decide +kernel)⟩

end PcmkVerif.Proofs
