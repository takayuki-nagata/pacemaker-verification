-- SPDX-License-Identifier: GPL-2.0-or-later
import PcmkVerif.Spec.Cib
import PcmkVerif.Model.Cib
import PcmkVerif.Proofs.Score

/-!
# CIB versions: the model satisfies the specification

The version comparison of `cib_process_replace` (`replaceCheck`,
`PcmkVerif.Model.Cib.Version`) satisfies `PcmkVerif.Spec.IsReplaceCheck`, and so does the
whole check on version attributes written in decimal (`processReplace_spec`): the
documented range of a version's fields is that of a C `int` from 0 up. The other sections
state facts about the model that the documentation does not cover: a replacement with the
same version is applied, a field beyond the documented range reads as -1, what the check of
a patchset's version accepts, and two facts about the steps of the model of the replicated
CIB (`PcmkVerif.Model.Cib.Node`): how a client's change counts the version and when a copy
of a CIB is taken. The last section shows that the checks the explorations of the copies are
to make (`PcmkVerif.Model.Cib.Properties`) establish `Spec.Cib.Agreement` and `Spec.Cib.JoinHighest`
where they hold, and that the rounds of digests these checks take are runs of the model.
-/

namespace PcmkVerif.Proofs

open PcmkVerif.Model
open PcmkVerif.Model.Cib

/-- A version of the specification as the model holds it. -/
def ofSpecVersion (v : Spec.CibVersion) : Version :=
  ⟨v.adminEpoch, v.epoch, v.numUpdates⟩

/-- Whether `cib_process_replace` applies a replacement, on versions of the specification. -/
def replaceAccepts (current replacement : Spec.CibVersion) : Bool :=
  replaceCheck (ofSpecVersion current) (ofSpecVersion replacement) == .ok

/-! ## Replacing the whole CIB -/

/-- The comparison of `cib_process_replace`, applied to the versions of the specification as
integers, satisfies the specification. This is about the comparison alone;
`processReplace_spec` states the check on attributes. -/
theorem replaceCheck_spec : Spec.IsReplaceCheck replaceAccepts := by
  constructor <;> intro c r _ _ h <;> simp only [Spec.CibVersion.Lt] at h <;>
    rcases h with h | ⟨h1, h2⟩ | ⟨h1, h2, h3⟩ <;>
    simp only [replaceAccepts, replaceCheck, ofSpecVersion, Int.ofNat_lt, gt_iff_lt] <;>
    simp_all <;> omega

/-- A replacement with the same version is applied (the specification leaves this open). -/
theorem replaceCheck_same (v : Version) : replaceCheck v v = .ok := by
  simp [replaceCheck]

/-- The version attributes of a version of the specification, written in decimal. -/
def attrsOf (v : Spec.CibVersion) : VersionAttrs :=
  ⟨some (toString v.adminEpoch), some (toString v.epoch), some (toString v.numUpdates)⟩

/-- A natural number written in decimal within the range of a C `int` reads as itself,
whatever the destination held. -/
theorem elementValueInt_toString (n : Nat) (hn : (n : Int) ≤ intMax) (d : Int) :
    elementValueInt (some (toString n)) d = n := by
  have hs : (toString n).toList = Nat.toDigits 10 n := by
    simp [toString, Nat.repr]
  simp only [elementValueInt, hs, scanLL_digits n (by simp only [intMax] at hn; omega)]
  have hlo : intMin ≤ (n : Int) := by simp only [intMin]; omega
  simp [hlo, hn]

/-- The documented largest nonnegative integer is `INT_MAX`. -/
theorem nonnegativeIntegerMax_eq : (Spec.nonnegativeIntegerMax : Int) = intMax := rfl

/-- On the attributes of valid versions written in decimal, the whole check of
`cib_process_replace` is `replaceAccepts`. -/
theorem processReplace_attrsOf (c r : Spec.CibVersion) (hc : c.Valid) (hr : r.Valid) :
    processReplace (attrsOf c) (attrsOf r) = replaceAccepts c r := by
  obtain ⟨hc1, hc2, hc3⟩ := hc
  obtain ⟨hr1, hr2, hr3⟩ := hr
  have b : ∀ n : Nat, n ≤ Spec.nonnegativeIntegerMax → (n : Int) ≤ intMax := fun n h => by
    rw [← nonnegativeIntegerMax_eq]; exact Int.ofNat_le.mpr h
  simp only [processReplace, versionDetails, readVersionInto, attrsOf, replaceAccepts,
    ofSpecVersion, elementValueInt_toString _ (b _ hc1), elementValueInt_toString _ (b _ hc2),
    elementValueInt_toString _ (b _ hc3), elementValueInt_toString _ (b _ hr1),
    elementValueInt_toString _ (b _ hr2), elementValueInt_toString _ (b _ hr3)]

/-- The check of `cib_process_replace` on version attributes in decimal satisfies the
specification, for replacements without a digest (the model leaves digests out). -/
theorem processReplace_spec :
    Spec.IsReplaceCheck (fun c r => processReplace (attrsOf c) (attrsOf r)) := by
  constructor
  · intro c r hc hr h
    rw [processReplace_attrsOf c r hc hr]; exact replaceCheck_spec.higher c r hc hr h
  · intro c r hc hr h
    rw [processReplace_attrsOf c r hc hr]; exact replaceCheck_spec.lower c r hc hr h

/-- Beyond the documented range (where the specification states nothing), a field reads as
-1: a node at (0, 0, 0) refuses a replacement at (0, 2147483648, 0) as older, and a node at
(0, 2147483648, 0) takes one at (0, 0, 5). -/
theorem processReplace_beyond_range :
    processReplace (attrsOf ⟨0, 0, 0⟩) (attrsOf ⟨0, 2147483648, 0⟩) = false ∧
    processReplace (attrsOf ⟨0, 2147483648, 0⟩) (attrsOf ⟨0, 0, 5⟩) = true := by
  decide

/-! ## Checking the version of a patchset -/

/-- The lexicographic order on the model's versions. -/
def Version.LexLt (a b : Version) : Prop :=
  a.adminEpoch < b.adminEpoch ∨
  (a.adminEpoch = b.adminEpoch ∧ a.epoch < b.epoch) ∨
  (a.adminEpoch = b.adminEpoch ∧ a.epoch = b.epoch ∧ a.numUpdates < b.numUpdates)

/-- The first loop of `xml_patch_version_check` finds no difference exactly when the two
versions are equal. -/
theorem compareFields_eq_none (a b : Version) :
    compareFields a.fields b.fields = none ↔ a = b := by
  obtain ⟨a1, a2, a3⟩ := a
  obtain ⟨b1, b2, b3⟩ := b
  simp only [Version.fields, compareFields, Version.mk.injEq]
  repeat' split
  all_goals simp_all <;> omega

/-- It asks for a resync exactly when the current version is lexicographically lower than
the patchset's version of deletions. -/
theorem compareFields_eq_diffResync (a b : Version) :
    compareFields a.fields b.fields = some .diffResync ↔ Version.LexLt a b := by
  obtain ⟨a1, a2, a3⟩ := a
  obtain ⟨b1, b2, b3⟩ := b
  simp only [Version.fields, compareFields, Version.LexLt]
  repeat' split
  all_goals simp_all <;> omega

/-- It finds the patchset old exactly when the current version is lexicographically higher
than the patchset's version of deletions. -/
theorem compareFields_eq_oldData (a b : Version) :
    compareFields a.fields b.fields = some .oldData ↔ Version.LexLt b a := by
  obtain ⟨a1, a2, a3⟩ := a
  obtain ⟨b1, b2, b3⟩ := b
  simp only [Version.fields, compareFields, Version.LexLt]
  repeat' split
  all_goals simp_all <;> omega

/-- The first loop never answers `ok` or `-EINVAL`. -/
theorem compareFields_result : ∀ (ts ds : List Int) (rc : PatchRc),
    compareFields ts ds = some rc → rc = .diffResync ∨ rc = .oldData
  | t :: ts, d :: ds, rc, h => by
    simp only [compareFields] at h
    repeat' split at h
    all_goals (first | (cases h; simp) | exact compareFields_result ts ds rc h)
  | [], _, _, h => by simp [compareFields] at h
  | _ :: _, [], _, h => by simp [compareFields] at h

/-- A patchset passes the version check exactly when its version of deletions is the
current version and some field of its version of additions is greater: when `num_updates`
is not `INT_MAX`, `patchVersionCheck` is `ok` exactly then. (Whether it then applies depends
on its format: see `applyPatchset`.) -/
theorem patchVersionCheck_ok_iff (this : VersionAttrs) (p : Patchset)
    (h : (currentVersion this).numUpdates ≠ intMax) :
    patchVersionCheck this p = some .ok ↔
      let t := currentVersion this
      let vs := patchVersions p { t with numUpdates := t.numUpdates + 1 } t
      vs.2 = t ∧ vs.1.someFieldGreater vs.2 = true := by
  simp only [patchVersionCheck, h, ↓reduceIte]
  generalize patchVersions p _ _ = vs
  obtain ⟨add, del⟩ := vs
  simp only
  cases hc : compareFields (currentVersion this).fields del.fields with
  | some rc =>
    have hne : del ≠ currentVersion this := by
      intro e; rw [e, (compareFields_eq_none _ _).mpr rfl] at hc; cases hc
    rcases compareFields_result _ _ rc hc with e | e <;> subst e <;> simp [hne]
  | none =>
    have heq := ((compareFields_eq_none _ _).mp hc).symm
    cases hg : add.someFieldGreater del <;> simp [heq]

/-- The overflow: when `num_updates` of the current version is `INT_MAX`, the model gives
no answer, whatever the patchset. -/
theorem patchVersionCheck_overflow (this : VersionAttrs) (p : Patchset)
    (h : (currentVersion this).numUpdates = intMax) : patchVersionCheck this p = none := by
  simp [patchVersionCheck, h]

/-- A patchset whose version of additions is lexicographically lower than its version of
deletions still passes the version check when one field of additions is greater: `epoch`
going down from 5 to 4 while `num_updates` goes up. -/
example :
    patchVersionCheck ⟨some "0", some "5", some "3"⟩
      ⟨some "2", some ⟨some "0", some "5", some "3"⟩, some ⟨some "0", some "4", some "9"⟩⟩ =
      some .ok := by decide

/-! ## The replicated CIB -/

/-- `cibadmin --modify` never lowers the version of a node's CIB: it leaves the CIB as it
was, or raises the version lexicographically. This is in the model's arithmetic, which does
not overflow: upstream, a field at `INT_MAX` would overflow (finding F-0011). -/
theorem applyModify_version (c : Cib) (k : Key) (v : Val) :
    (applyModify c k v).1 = c ∨ Version.LexLt c.version (applyModify c k v).1.version := by
  unfold applyModify
  split
  · exact Or.inl rfl
  · right
    cases k.status <;> simp [bump, Version.LexLt] <;> omega

/-- A daemon's request never lowers the version of a node's CIB either: it leaves the CIB as
it was, or raises the version lexicographically (in the model's arithmetic, as above). -/
theorem applyPatch_version (c : Cib) (changes : List (Key × Option Val)) :
    (applyPatch c changes).1 = c ∨
      Version.LexLt c.version (applyPatch c changes).1.version := by
  unfold applyPatch
  by_cases h : (applyChanges c.content changes == c.content) = true
  · simp [h]
  · right
    simp only [h]
    cases configOf (applyChanges c.content changes) != configOf c.content <;>
      simp [bump, Version.LexLt] <;> omega

/-- The lexicographic order on versions is transitive. -/
theorem Version.LexLt.trans {a b c : Version} (h₁ : Version.LexLt a b)
    (h₂ : Version.LexLt b c) : Version.LexLt a c := by
  unfold Version.LexLt at *
  omega

/-- The requests of a transaction, applied in turn to the working copy, never lower its
version. -/
theorem foldPatch_version (subs : List (List (Key × Option Val))) :
    ∀ c : Cib, subs.foldl (fun w ch => (applyPatch w ch).1) c = c ∨
      Version.LexLt c.version (subs.foldl (fun w ch => (applyPatch w ch).1) c).version := by
  induction subs with
  | nil => intro c; exact Or.inl rfl
  | cons ch rest ih =>
    intro c
    simp only [List.foldl_cons]
    rcases applyPatch_version c ch with h | h
    · rw [h]; exact ih c
    · rcases ih (applyPatch c ch).1 with h' | h'
      · right; rw [h']; exact h
      · exact Or.inr (Version.LexLt.trans h h')

/-- Nor does a daemon's transaction: it leaves the CIB as it was, or raises the version
lexicographically (in the model's arithmetic, as above). -/
theorem applyTransaction_version (c : Cib) (subs : List (List (Key × Option Val))) :
    (applyTransaction c subs).1 = c ∨
      Version.LexLt c.version (applyTransaction c subs).1.version := by
  unfold applyTransaction
  by_cases h : (subs.foldl (fun w ch => (applyPatch w ch).1) c == c) = true
  · simp [h]
  · right
    simp only [h]
    have hb : ∀ (v : Version) (b : Bool), Version.LexLt v (bump v b) := by
      intro v b; cases b <;> simp [bump, Version.LexLt] <;> omega
    rcases foldPatch_version subs c with h' | h'
    · rw [h'] at h; simp at h
    · exact Version.LexLt.trans h' (hb _ _)

/-- What `replaceCheck` taking a replacement says of the versions: the replacement's is
lexicographically no lower. -/
theorem replaceCheck_ok_le (e i : Version) (h : replaceCheck e i = .ok) :
    e.adminEpoch < i.adminEpoch ∨ (e.adminEpoch = i.adminEpoch ∧ e.epoch < i.epoch) ∨
      (e.adminEpoch = i.adminEpoch ∧ e.epoch = i.epoch ∧ e.numUpdates ≤ i.numUpdates) := by
  unfold replaceCheck at h
  repeat' split at h
  all_goals first | (exact absurd h (by decide)) | omega

/-- `cibadmin --replace` of the whole CIB never lowers the version of a node's CIB: refused,
or taken with the CIB as it was, or taken with a version lexicographically higher (in the
model's arithmetic, as above). -/
theorem applyClientReplace_version (existing input c : Cib)
    (h : applyClientReplace existing input = some c) :
    c = existing ∨ Version.LexLt existing.version c.version := by
  unfold applyClientReplace at h
  by_cases hc : replaceCheck existing.version input.version = .ok
  · rw [hc] at h
    by_cases he : input = existing
    · subst he
      simp at h
      exact Or.inl h.symm
    · simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, beq_iff_eq, he,
        Option.some.injEq] at h
      subst h
      right
      have hle := replaceCheck_ok_le _ _ hc
      simp only [Version.LexLt, bump]
      split <;> simp only [] <;> omega
  · simp [hc] at h

/-- A copy of a CIB that replaces a node's (`sync_our_cib`) is taken exactly when
`replaceCheck` finds it no older, and then with its own version and content. -/
theorem processCopy_cib (n : Node) (src : NodeId) (c : Cib) :
    (processCopy n src c).node.cib = (if replaceCheck n.cib.version c.version = .ok then c else n.cib) := by
  unfold processCopy
  split <;> simp_all

/-! ## The copies among the nodes: the properties explored -/

/-- State `u` is reachable from state `s` by steps of the model within `bounds`. -/
inductive Reaches (bounds : Bounds) : State → State → Prop where
  | refl (s : State) : Reaches bounds s s
  | step {s t u : State} (e : Event) : (e, t) ∈ next bounds s → Reaches bounds t u →
      Reaches bounds s u

theorem Reaches.trans {bounds : Bounds} {s t u : State} (h₁ : Reaches bounds s t)
    (h₂ : Reaches bounds t u) : Reaches bounds s u := by
  induction h₁ with
  | refl => exact h₂
  | step e he _ ih => exact .step e he (ih h₂)

/-- The kinds with the daemons' requests `l` are `l` and those of the other events. -/
theorem mem_kindsWith (l : List Kind) (b : Bounds) (s : State) (k : Kind) :
    k ∈ kindsWith l b s ↔ k ∈ l ∨ k ∈ kindsWith [] b s := by
  simp only [kindsWith, List.mem_append, List.not_mem_nil, or_false]
  constructor <;> intro h <;> simp only [or_assoc] at h ⊢ <;> grind

/-- A transition of a kind that is not a request of the daemons is one of `next`. -/
theorem mem_next {bounds : Bounds} {s : State} {k : Kind} {et : Event × State}
    (hk : k ∈ kindsWith [] bounds s) (ht : (gen s k).head? = some et) : et ∈ next bounds s :=
  List.mem_flatMap.mpr ⟨k, (mem_kindsWith _ _ _ _).mpr (.inr hk), List.mem_of_head? ht⟩

theorem quiet_reaches (bounds : Bounds) :
    ∀ (fuel : Nat) (s : State), Reaches bounds s (quiet bounds fuel s)
  | 0, s => .refl s
  | fuel + 1, s => by
    simp only [quiet]
    split
    · rename_i e t hf
      obtain ⟨k, hk, ht⟩ := List.exists_of_findSome?_eq_some hf
      exact .step e (mem_next (List.mem_filter.mp hk).1 ht) (quiet_reaches bounds fuel t)
    · exact .refl s

theorem pingOf_reaches (bounds : Bounds) (s : State) (n : NodeId) :
    Reaches bounds s ((pingOf bounds s n).getD s) := by
  unfold pingOf
  split
  · rename_i h
    cases hf : (gen s (.ping n)).head? with
    | none => exact .refl s
    | some et => exact .step et.1 (mem_next (of_decide_eq_true h) hf) (.refl _)
  · exact .refl s

theorem foldl_pingOf_reaches (bounds : Bounds) :
    ∀ (ns : List NodeId) (s : State),
      Reaches bounds s (ns.foldl (fun s n => (pingOf bounds s n).getD s) s) := by
  intro ns
  induction ns with
  | nil => intro s; exact .refl s
  | cons n ns ih =>
    intro s
    rw [List.foldl_cons]
    exact (pingOf_reaches bounds s n).trans (ih _)

/-- The round of digests that `settledB` takes is a run of the model: from the state with the
budget of pings raised by the number of running primaries, the model reaches the state
`pingRound` computes. So what `settledB` asks of that round is about runs of the model, not
about a separate account of the digests. -/
theorem pingRound_reaches (bounds : Bounds) (s : State) :
    Reaches bounds
      { s with budget := { s.budget with pings := s.budget.pings +
          ((nodeIds bounds.nodes).filter fun n => s.running n && (s.node n).primary).length } }
      (pingRound bounds s) :=
  (foldl_pingOf_reaches bounds _ _).trans (quiet_reaches bounds _ _)

/-- `u` follows from `s` by rounds of digests (`pingRound`), each a run of the model by
`pingRound_reaches`. -/
inductive Rounds (bounds : Bounds) : State → State → Prop where
  | refl (s : State) : Rounds bounds s s
  | round {s u : State} : Rounds bounds (pingRound bounds s) u → Rounds bounds s u

/-- The state that `agreementB` checks follows from the state it is asked about by rounds of
digests. -/
theorem repair_rounds (bounds : Bounds) :
    ∀ (fuel : Nat) (s : State), Rounds bounds s (repair bounds fuel s)
  | 0, s => .refl s
  | fuel + 1, s => by
    simp only [repair]
    split
    · exact .round (repair_rounds bounds fuel _)
    · exact .refl s

/-- From a settled state, the rounds of digests stop at once: the state that `agreementB`
checks is the state itself. -/
theorem repaired_of_settledB (bounds : Bounds) (s : State) (h : settledB bounds s = true) :
    repaired bounds s = s := by
  unfold repaired
  simp only [repair]
  unfold settledB at h
  generalize pingRound bounds s = t at h ⊢
  cases hi : t.idle <;> cases hc : (t.cibs == s.cibs) <;> simp_all

/-- A version of the model as a version of the specification (negative fields, which the
model's steps do not produce, read as 0). Agreement needs only that equal versions map to
equal versions, which this gives; `joinHighestB_sound` compares versions, which this would
not preserve for negative fields, so it takes versions of the specification as the model
holds them (`ofSpecVersion`) instead. -/
def toSpecVersion (v : Version) : Spec.CibVersion :=
  ⟨v.adminEpoch.toNat, v.epoch.toNat, v.numUpdates.toNat⟩

/-- What `Spec.Cib.Snapshot` observes of part `p` in state `s`: its running nodes, their CIBs,
and whether the cluster has settled (`settledB`). -/
def cibSnapshot (bounds : Bounds) (s : State) (p : List NodeId) :
    Spec.Cib.Snapshot NodeId (List (Key × Val)) where
  members := p.filter s.running
  cib n := ⟨toSpecVersion (s.node n).cib.version, (s.node n).cib.content⟩
  settled := settledB bounds s = true

theorem allSame_eq {l : List (NodeId × Cib)}
    (h : (match l with
      | [] => true
      | (_, c) :: rest => rest.all (·.2 == c)) = true) :
    ∀ x ∈ l, ∀ y ∈ l, x.2 = y.2 := by
  match l, h with
  | [], _ => intro x hx; cases hx
  | (n, c) :: rest, h =>
    simp only [List.all_eq_true, beq_iff_eq] at h
    have hc : ∀ x ∈ (n, c) :: rest, x.2 = c := by
      intro x hx
      rcases List.mem_cons.mp hx with rfl | hx
      · rfl
      · exact h x hx
    intro x hx y hy
    rw [hc x hx, hc y hy]

/-- Where `agreementB` holds of a state in which nothing is on its way and no join is
unfinished, every part of the state that rounds of digests lead to (`repaired`,
`repair_rounds`) satisfies `Spec.Cib.Agreement`. -/
theorem agreementB_sound (bounds : Bounds) (s : State) (h : agreementB bounds s = true)
    (hs : s.settled = true) :
    ∀ p ∈ (repaired bounds s).parts,
      Spec.Cib.Agreement (cibSnapshot bounds (repaired bounds s) p) := by
  have hu : (repaired bounds s).agree = true ∨ settledB bounds (repaired bounds s) = false := by
    unfold agreementB at h
    rw [hs] at h
    cases hb : settledB bounds (repaired bounds s) <;> simp_all
  generalize repaired bounds s = u at hu ⊢
  intro p hp hset n hn m hm
  simp only [cibSnapshot] at hset hn hm ⊢
  have h : u.agree = true := by
    rcases hu with hu | hu
    · exact hu
    · rw [hu] at hset; cases hset
  simp only [State.agree, State.cibs, List.all_map, List.all_eq_true] at h
  have hsame := allSame_eq (h p hp)
  have hcib := hsame (n, (u.node n).cib) (List.mem_map_of_mem hn)
    (m, (u.node m).cib) (List.mem_map_of_mem hm)
  simp only at hcib
  rw [hcib]

/-- A lower version of the specification is lower in the DC's comparison. -/
theorem compareVersions_of_lt (a b : Spec.CibVersion) (h : Spec.CibVersion.Lt a b) :
    compareVersions (ofSpecVersion a) (ofSpecVersion b) = .lt := by
  simp only [Spec.CibVersion.Lt] at h
  simp only [compareVersions, ofSpecVersion, bne_iff_ne, ne_eq]
  rcases h with h | ⟨h1, h2⟩ | ⟨h1, h2, h3⟩
  · have : (a.adminEpoch : Int) ≠ b.adminEpoch := by omega
    simp only [this, not_false_eq_true, ↓reduceIte]
    exact Int.compare_eq_lt.mpr (by omega)
  · simp only [h1, not_true_eq_false, ↓reduceIte]
    have : (a.epoch : Int) ≠ b.epoch := by omega
    simp only [this, not_false_eq_true, ↓reduceIte]
    exact Int.compare_eq_lt.mpr (by omega)
  · simp only [h1, h2, not_true_eq_false, ↓reduceIte]
    exact Int.compare_eq_lt.mpr (by omega)

/-- Where `joinHighestB` holds of a step that copies to all nodes a CIB a join asked for, the
copy satisfies `Spec.Cib.JoinHighest`, for versions of the specification that are those of the
model (`ofSpecVersion`). -/
theorem joinHighestB_sound (s : State) (e : Event) (t : State)
    (held : List (NodeId × Version)) (asked : Version)
    (hj : joinSync s e t = some (held, asked)) (h : joinHighestB s e t = true)
    (rs : List (NodeId × Spec.CibVersion)) (a : Spec.CibVersion)
    (hrs : held = rs.map fun p => (p.1, ofSpecVersion p.2)) (ha : asked = ofSpecVersion a) :
    Spec.Cib.JoinHighest { held := rs, asked := a } := by
  intro p hp _ _ hlt
  simp only [joinHighestB, hj, List.all_eq_true] at h
  have hmem : (p.1, ofSpecVersion p.2) ∈ held := by
    rw [hrs]; exact List.mem_map_of_mem hp
  have := h _ hmem
  simp only [ha, compareVersions_of_lt a p.2 hlt, bne_self_eq_false, Bool.false_eq_true] at this

end PcmkVerif.Proofs
