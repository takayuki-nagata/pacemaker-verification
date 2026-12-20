-- SPDX-License-Identifier: GPL-2.0-or-later
import PcmkVerif.Model.Score

/-!
# CIB versions

How the CIB manager reads the version of a CIB (`admin_epoch`, `epoch`, `num_updates`) and
compares versions in two places:

* `cib_process_replace` (`lib/cib/cib_ops.c`): whether a replacement of the whole CIB is
  applied or refused as older (`replaceCheck`);
* `xml_patch_version_check` (`lib/common/patchset.c`), which `xml_apply_patchset` calls with
  `check_version`: whether a patchset applies to the current CIB, is older than it or needs a
  full resync (`patchVersionCheck`).

The attributes are strings (`none` when absent), assumed ASCII without NUL so that one
character is one C `char`. The versions are C `int`s upstream and `Int`s here, always
within the range of a C `int` because of how they are read.

Outside the model: digests (a replacement or patchset that carries one), the body of a
patchset (the model covers only patchsets without changes), and arithmetic that overflows a
C `int` (`patchVersionCheck` returns `none` then).
-/

namespace PcmkVerif.Model.Cib

/-- The smallest C `int` (32 bits on the platforms Pacemaker runs on).

upstream: C library `INT_MIN` -/
def intMin : Int := -(2 ^ 31)

/-- The largest C `int` (32 bits on the platforms Pacemaker runs on).

upstream: C library `INT_MAX` -/
def intMax : Int := 2 ^ 31 - 1

/-- The value `crm_element_value_int` stores for an attribute that is not a valid integer.

upstream: include/crm/common/strings_internal.h:PCMK__PARSE_INT_DEFAULT @ Pacemaker-2.1.11 -/
def parseIntDefault : Int := -1

/-- Read an integer attribute into a destination that holds `dest`: an absent attribute
leaves it, a valid decimal `int` replaces it, and anything else (no digits, beyond
`long long`, beyond `int`) stores `PCMK__PARSE_INT_DEFAULT`.

upstream: lib/common/nvpair.c:crm_element_value_int @ Pacemaker-2.1.11 -/
def elementValueInt (value : Option String) (dest : Int) : Int :=
  match value with
  | none => dest
  | some s =>
    match PcmkVerif.Model.scanLL s.toList with
    | .ok v => if intMin ≤ v ∧ v ≤ intMax then v else parseIntDefault
    | _ => parseIntDefault

/-- The version attributes of one XML element, each `none` when absent.

upstream: include/crm/common/xml_names.h:PCMK_XA_ADMIN_EPOCH @ Pacemaker-2.1.11
(and `PCMK_XA_EPOCH`, `PCMK_XA_NUM_UPDATES`) -/
structure VersionAttrs where
  adminEpoch : Option String := none
  epoch : Option String := none
  numUpdates : Option String := none
  deriving Repr, DecidableEq, Inhabited

/-- A version as the C code holds it: three `int`s, in the order `admin_epoch`, `epoch`,
`num_updates`.

upstream: lib/common/patchset.c:xml_patch_version_check @ Pacemaker-2.1.11
(its arrays `this`, `add`, `del`) -/
structure Version where
  adminEpoch : Int
  epoch : Int
  numUpdates : Int
  deriving Repr, DecidableEq, Hashable, Inhabited

/-- Read the attributes of an element into a version that holds `v`, field by field as
`crm_element_value_int` does.

upstream: lib/common/patchset.c:xml_patch_versions @ Pacemaker-2.1.11
(its loops over `vfields`) -/
def readVersionInto (a : VersionAttrs) (v : Version) : Version :=
  { adminEpoch := elementValueInt a.adminEpoch v.adminEpoch
    epoch := elementValueInt a.epoch v.epoch
    numUpdates := elementValueInt a.numUpdates v.numUpdates }

/-- The version of a CIB element: an absent attribute counts as -1.

upstream: lib/cib/cib_utils.c:cib_version_details @ Pacemaker-2.1.11 -/
def versionDetails (a : VersionAttrs) : Version :=
  readVersionInto a ⟨-1, -1, -1⟩

/-! ## Replacing the whole CIB -/

/-- The outcome of the version comparison of `cib_process_replace`: applied, or refused
because the current value of the named field is greater than the replacement's.

upstream: lib/cib/cib_ops.c:cib_process_replace @ Pacemaker-2.1.11 (its `reason`) -/
inductive ReplaceVerdict where
  | ok
  | olderAdminEpoch
  | olderEpoch
  | olderNumUpdates
  deriving Repr, DecidableEq

/-- Compare the version of a replacement with that of the existing CIB, as
`cib_process_replace` does when the input is a whole `cib` element: the first field that
differs decides, and a replacement with the same version is applied. The versions are not
bounded below: an absent or invalid attribute is -1.

upstream: lib/cib/cib_ops.c:cib_process_replace @ Pacemaker-2.1.11 (lines 365-382) -/
def replaceCheck (existing replacement : Version) : ReplaceVerdict :=
  if replacement.adminEpoch < existing.adminEpoch then .olderAdminEpoch
  else if replacement.adminEpoch > existing.adminEpoch then .ok
  else if replacement.epoch < existing.epoch then .olderEpoch
  else if replacement.epoch > existing.epoch then .ok
  else if replacement.numUpdates < existing.numUpdates then .olderNumUpdates
  else .ok

/-- The legacy return code of `cib_process_replace` for a whole `cib` element without a
digest: `pcmk_ok` when applied, `-pcmk_err_old_data` when refused as older.

upstream: lib/cib/cib_ops.c:cib_process_replace @ Pacemaker-2.1.11 -/
def processReplace (existing replacement : VersionAttrs) : Bool :=
  replaceCheck (versionDetails existing) (versionDetails replacement) == .ok

/-! ## Checking the version of a patchset -/

/-- A patchset as far as its versions go. `format` is its `format` attribute; `removed`
and `added` are the attributes of the elements `xml_patch_versions` reads the versions of
deletions and additions from (format 1: `diff-removed` and `diff-added`, or their `cib`
child; format 2: `source` and `target` under `version`), `none` when the element is absent.
The patchset makes no changes and carries no digest.

upstream: lib/common/patchset.c:xml_patch_versions @ Pacemaker-2.1.11
(the elements it finds with `find_patch_xml_node`) -/
structure Patchset where
  format : Option String := none
  removed : Option VersionAttrs := none
  added : Option VersionAttrs := none
  deriving Repr, DecidableEq, Inhabited

/-- The format of a patchset: 1 unless its `format` attribute says otherwise.

upstream: lib/common/patchset.c:xml_apply_patchset @ Pacemaker-2.1.11
(and `xml_patch_versions`, which read it the same way) -/
def patchFormat (p : Patchset) : Int :=
  elementValueInt p.format 1

/-- The versions of additions and deletions of a patchset, starting from the defaults
`add` and `del`. An unknown format leaves both (`find_patch_xml_node` fails before
anything is read).

upstream: lib/common/patchset.c:xml_patch_versions @ Pacemaker-2.1.11 -/
def patchVersions (p : Patchset) (add del : Version) : Version × Version :=
  if patchFormat p = 1 ∨ patchFormat p = 2 then
    let del := match p.removed with
      | none => del
      | some a => readVersionInto a del
    let add := match p.added with
      | none => add
      | some a => readVersionInto a add
    (add, del)
  else (add, del)

/-- A negative field of the current version counts as 0.

upstream: lib/common/patchset.c:xml_patch_version_check @ Pacemaker-2.1.11 -/
def nonnegative (x : Int) : Int :=
  if x < 0 then 0 else x

/-- The fields of a version in the order the C code loops over them.

upstream: lib/common/patchset.c:xml_patch_version_check @ Pacemaker-2.1.11 (`vfields`) -/
def Version.fields (v : Version) : List Int :=
  [v.adminEpoch, v.epoch, v.numUpdates]

/-- The return codes of checking and applying a patchset that the model can give, as the
legacy codes `xml_apply_patchset` returns: `pcmk_ok`, `-pcmk_err_diff_resync`,
`-pcmk_err_old_data` and `-EINVAL`.

upstream: include/crm/common/results.h:pcmk_err_old_data @ Pacemaker-2.1.11
(and `pcmk_err_diff_resync`, `pcmk_ok`, `EINVAL`) -/
inductive PatchRc where
  | ok
  | diffResync
  | oldData
  | einval
  deriving Repr, DecidableEq

/-- The first loop of `xml_patch_version_check`: the first field where the current
version and the patchset's version of deletions differ decides, a lower current field
asking for a resync and a higher one making the patchset old; `none` when they are equal.

upstream: lib/common/patchset.c:xml_patch_version_check @ Pacemaker-2.1.11 -/
def compareFields : List Int → List Int → Option PatchRc
  | t :: ts, d :: ds =>
    if t < d then some .diffResync
    else if t > d then some .oldData
    else compareFields ts ds
  | _, _ => none

/-- The current version as `xml_patch_version_check` reads it: absent fields are 0, and
negative ones count as 0.

upstream: lib/common/patchset.c:xml_patch_version_check @ Pacemaker-2.1.11 (`this`) -/
def currentVersion (this : VersionAttrs) : Version :=
  { adminEpoch := nonnegative (elementValueInt this.adminEpoch 0)
    epoch := nonnegative (elementValueInt this.epoch 0)
    numUpdates := nonnegative (elementValueInt this.numUpdates 0) }

/-- Some field of `add` is greater than the same field of `del` (not the lexicographic
order: `add` may be lower than `del` in it).

upstream: lib/common/patchset.c:xml_patch_version_check @ Pacemaker-2.1.11 (`changed`) -/
def Version.someFieldGreater (add del : Version) : Bool :=
  decide (add.adminEpoch > del.adminEpoch) || decide (add.epoch > del.epoch) ||
    decide (add.numUpdates > del.numUpdates)

/-- Whether a patchset can be applied to a CIB whose version attributes are `this`: the
current version (`currentVersion`), the patchset's versions of deletions (default: the
current version) and additions (default: the current version with `num_updates` one
higher), the comparison of the current version with that of deletions, and the check that
some field of additions is greater than that of deletions.

`none` when `num_updates` of the current version is `INT_MAX`: the default `this[2] + 1`
then overflows a signed `int`, which is undefined behaviour in C. The C code computes it
whatever the patchset holds.

upstream: lib/common/patchset.c:xml_patch_version_check @ Pacemaker-2.1.11 -/
def patchVersionCheck (this : VersionAttrs) (p : Patchset) : Option PatchRc :=
  let t := currentVersion this
  if t.numUpdates = intMax then none
  else
    let (add, del) := patchVersions p { t with numUpdates := t.numUpdates + 1 } t
    match compareFields t.fields del.fields with
    | some rc => some rc
    | none => if add.someFieldGreater del then some .ok else some .oldData

/-- Why `applyPatchset` gives no answer.

upstream: none (reasons the model gives no return code) -/
inductive NoAnswer where
  /-- The C code overflows a signed `int` (undefined behaviour). -/
  | overflow
  /-- A format 1 patchset passed the check; applying its body is not modelled. -/
  | v1Body
  deriving Repr, DecidableEq

/-- Apply a patchset without changes or digest to a CIB with version attributes `this`,
checking its version first: the result of the check when it fails; otherwise format 2
applies (no changes to make), an unknown format is `-EINVAL`, and format 1 is outside the
model.

upstream: lib/common/patchset.c:xml_apply_patchset @ Pacemaker-2.1.11 (`check_version`
true) -/
def applyPatchset (this : VersionAttrs) (p : Patchset) : Except NoAnswer PatchRc :=
  match patchVersionCheck this p with
  | none => .error .overflow
  | some .ok =>
    if patchFormat p = 2 then .ok .ok
    else if patchFormat p = 1 then .error .v1Body
    else .ok .einval
  | some rc => .ok rc

end PcmkVerif.Model.Cib
