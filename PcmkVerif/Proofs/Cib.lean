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
of a CIB is taken.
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

end PcmkVerif.Proofs
