-- SPDX-License-Identifier: GPL-2.0-or-later
import PcmkVerif.Cli.Score
import PcmkVerif.Model.Cib

/-!
# `pcmk-model`: the requests of the CIB versions

Operations (CIB versions, `PcmkVerif.Model.Cib.Version`):

    cib_replace         {"existing": V, "replacement": V}         -> "ok" | "old_data"
    cib_apply_patchset  {"current": V, "format": string|null,
                         "removed": V|null, "added": V|null, "in_cib"?: bool}
                                        -> "ok" | "diff_resync" | "old_data" | "einval"

where `V` is `{"admin_epoch": string|null, "epoch": string|null, "num_updates": string|null}`
(a missing key or `null` is an absent attribute). `cib_replace` replaces a whole `cib`
element without a digest (`cib_process_replace`); `cib_apply_patchset` applies a patchset
without changes or digest with its version checked (`xml_apply_patchset`). In the patchset,
`removed` and `added` are the elements the versions are read from, `null` when absent, and
`in_cib` (format 1 only, default false) puts their attributes on a `cib` child of
`diff-removed` and `diff-added` instead of on those elements: only the harness looks at it.
The harness places the versions where Pacemaker looks for them, so which element
`find_patch_xml_node` picks is not compared, only what is read from it. And since a format 1
patchset that passes the check is `unsupported`, the comparison cannot tell format 1 from
format 2 among the patchsets that pass.

`unsupported`: strings that are not ASCII without NUL, the overflow of a signed `int`
(`num_updates` of the current version at `INT_MAX`), and a format 1 patchset that passes
the check (applying its body is not modelled).
-/

namespace PcmkVerif.Cli

open Lean (Json)
open PcmkVerif.Model.Cib

/-- An optional string attribute of `V`: a missing key is `none` like `null`. -/
def optStrArg (j : Json) (k : String) : Handler (Option String) :=
  match j.getObjVal? k with
  | .ok _ => strArg j k
  | .error _ => pure none

/-- The version attributes `V`. -/
def versionAttrsArg (j : Json) : Handler VersionAttrs := do
  unless j matches .obj _ do throw (.error "version attributes: object expected")
  pure { adminEpoch := ← optStrArg j "admin_epoch", epoch := ← optStrArg j "epoch",
         numUpdates := ← optStrArg j "num_updates" }

/-- An element of a patchset: `V`, or `null` when absent. -/
def elementArg (j : Json) (k : String) : Handler (Option VersionAttrs) := do
  match ← field j k with
  | .null => pure none
  | v => some <$> versionAttrsArg v

def patchRcName : PatchRc → String
  | .ok => "ok"
  | .diffResync => "diff_resync"
  | .oldData => "old_data"
  | .einval => "einval"

/-- Run one operation of the CIB versions on its input. -/
def cibOp (op : String) (input : Json) : Handler Json := do
  match op with
  | "cib_replace" =>
    let existing ← versionAttrsArg (← field input "existing")
    let replacement ← versionAttrsArg (← field input "replacement")
    pure (Json.str (if processReplace existing replacement then "ok" else "old_data"))
  | "cib_apply_patchset" =>
    let current ← versionAttrsArg (← field input "current")
    let p : Patchset :=
      { format := ← strArg input "format", removed := ← elementArg input "removed",
        added := ← elementArg input "added" }
    match input.getObjVal? "in_cib" with
    | .error _ | .ok (.bool _) => pure ()
    | .ok _ => throw (.error "in_cib: boolean expected")
    match applyPatchset current p with
    | .ok rc => pure (Json.str (patchRcName rc))
    | .error .overflow =>
      throw (.unsupported "num_updates + 1 overflows a C int (undefined behaviour)")
    | .error .v1Body => throw (.unsupported "applying a format 1 patchset is not modelled")
  | _ => throw (.unsupported s!"unknown operation: {op}")

end PcmkVerif.Cli
