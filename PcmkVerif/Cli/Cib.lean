-- SPDX-License-Identifier: GPL-2.0-or-later
import PcmkVerif.Cli.Score
import PcmkVerif.Cli.CibTrace
import PcmkVerif.Model.Cib

/-!
# `pcmk-model`: the requests of the CIB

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

Operations (requests on the content, `PcmkVerif.Model.Cib.Node.processRequest`):

    cib_elements, cib_attributes  {"cib": C, "requests": [R, ...]}  -> [STEP, ...]

A node with the CIB `C` processes the requests one after another; the answer has one `STEP` for
each: `{"rc": "ok" | "old_data" | "enxio", "config": bool|null, "version": "a.e.n", "content":
[{"key": K, "value": v}, ...]}`, with the CIB after the request, and whether the request counts
as a change of the configuration (`null` for a replacement). `C` is `{"version", "content"}`,
sorted by key, and a request is one of

    {"op": "modify", "key": K, "value": v}      {"op": "replace", "cib": C}
    {"op": "patch", ...}                        {"op": "transaction", ...}

the last two, and the keys, as in a trace (`PcmkVerif.Cli.CibTrace`). The two operations
differ in what XML the keys stand for, which matters here only for the order below; `form` and
`forms`, which say how a request is made of XML, are ignored (`difftest/cib.py`). That the order of
the elements in the result is not compared, nor whether a write to disk is pending, follows from the
form of the answer. Of a transaction that the commit counts for what its
requests did together, only the last version is compared, not the version after each request.

`unsupported`: versions beyond a C `int` from 0 up, and what depends on the order of the elements,
which the model does not have: a replacement or a transaction that moves elements, and one that
succeeds after a refused replacement, before the CIB changes (finding F-0014; for a transaction,
`movedTransactions` lists what it may do). Like the model, this takes the marks of a refusal to last
until the CIB changes, though upstream a request that changes nothing may clear them.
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

/-! ## Requests on the content -/

/-- The content of a CIB, which must be given as the model holds it: sorted by key, each once. -/
def contentArg (j : Json) (k : String) : Except String (List (Key × Val)) := do
  let content ← (← CibTrace.parseChanges (← CibTrace.field j k)).mapM fun
    | (key, some v) => pure (key, v)
    | (_, none) => throw s!"{k}: an element without a value"
  unless content.foldl (fun c (key, v) => setKey key v c) [] == content do
    throw s!"{k}: not sorted by key, or a key twice"
  pure content

/-- A CIB `{"version": "a.e.n", "content": [{"key": K, "value": v}, ...]}`. -/
def cibArg (j : Json) (k : String) : Except String Cib := do
  let c ← j.getObjVal? k
  pure { version := ← CibTrace.versionField c "version", content := ← contentArg c "content" }

/-- A request: `modify` and `replace` of a client, or one that `CibTrace.parseRequest` reads. -/
def requestArg (j : Json) : Except String Request := do
  match ← CibTrace.field (α := String) j "op" with
  | "modify" =>
    pure (.modify (← CibTrace.parseKey (← j.getObjVal? "key")) (← CibTrace.field j "value"))
  | "replace" => .replace <$> cibArg j "cib"
  | _ => CibTrace.parseRequest j

/-- Whether the fields of a version are those of a C `int` from 0 up. -/
def versionFits (v : Version) : Bool :=
  [v.adminEpoch, v.epoch, v.numUpdates].all fun x => decide (0 ≤ x ∧ x ≤ Model.Cib.intMax)

/-- The CIB manager between two requests, with what the model has no part for: the order in which
the elements of each section stand in the document, as far as it is known from the order in which
they were created. -/
structure Replica where
  node : Node
  order : List Key

/-- The order after a request that leads to `content`: created elements go last. `changes` are
those that the request makes, in order. -/
def reorder (order : List Key) (changes : List (Key × Option Val)) : List Key :=
  changes.foldl (fun o (k, v) => match v with
    | some _ => if o.contains k then o else o ++ [k]
    | none => o.filter (· != k)) order

/-- Whether elements that are in both orders stand in another order in one than in the other, in
some section. Only the keys that `element` picks stand for elements. -/
def moves (element : Key → Bool) (a b : List Key) : Bool :=
  [(false, false), (true, false), (true, true)].any fun (status, root) =>
    let here := List.filter fun (k : Key) => k.status == status && k.root == root
    ((here a).filter b.contains).filter element != ((here b).filter a.contains).filter element

/-- Whether every version that a transaction of requests `subs` counts on the way fits. -/
def commitFits (c : Cib) (subs : List (List (Key × Option Val))) : Bool :=
  (subs.foldl (fun (w, ok) ch => let w := (applyPatch w ch).1; (w, ok && versionFits w.version))
    (c, true)).2

/-- Process one request as a node does that receives it (`processRequest`), and say what came of
it: the result, whether the request counts as a change of the configuration (`null` for a
replacement, of which the model does not say it), and the CIB. -/
def step (element : Key → Bool) (r : Replica) (q : Request) : Handler (Json × Replica) := do
  let c := r.node.cib
  let order := match q with
    | .modify k v => reorder r.order [(k, some v)]
    | .patch changes needs _ =>
      if needs.all fun (k, v) => lookup c.content k == some v then reorder r.order changes
      else r.order
    | .transaction subs => subs.foldl reorder r.order
    | .replace input => input.content.map (·.1)
  let out := processRequest r.node 0 q
  let new := out.node.cib
  let refused := out.notes.any (· matches .notApplied ..)
  match q with
  | .transaction subs =>
    if r.node.refused then
      throw (.unsupported "a transaction after a refused replacement may count moves (F-0014)")
    if moves element r.order order then
      throw (.unsupported "a transaction that moves elements: the model has no order")
    unless commitFits c subs do
      throw (.unsupported "the version overflows a C int")
  | .replace input =>
    unless versionFits input.version do
      throw (.unsupported "a version beyond a C int from 0 up")
    if !refused && r.node.refused then
      throw (.unsupported "a replacement after a refused one may count moves (F-0014)")
    if !refused && moves element r.order order then
      throw (.unsupported "a replacement that moves elements: the model has no order")
  | _ => pure ()
  unless versionFits new.version do
    throw (.unsupported "the version overflows a C int")
  let config := match q with
    | .modify k v => Json.bool (applyModify c k v).2
    | .patch changes _ _ => Json.bool (new != c && (applyPatch c changes).2)
    | .transaction subs => Json.bool (applyTransaction c subs).2
    | .replace _ => Json.null
  let rc := if refused then "old_data"
    else if out.notes.any (· matches .failed ..) then "enxio" else "ok"
  -- The same condition as in `PcmkVerif.Model.Cib.gen` (`.deliver`): change both together.
  let marked := refused || (r.node.refused && new == c &&
    !out.notes.any (· matches .replaced ..) && !q matches .transaction _)
  pure (Json.mkObj [("rc", Json.str rc), ("config", config),
      ("version", CibExplore.versionJson new.version),
      ("content", Json.arr (new.content.map fun (k, v) =>
        Json.mkObj [("key", CibExplore.keyJson k), ("value", Lean.toJson v)]).toArray)],
    { node := { out.node with refused := marked }, order := if refused then r.order else order })

/-- Process requests one after another, starting with a CIB. For `cib_attributes`, a key with an odd
number outside `cib` is an attribute of an element, which has no place among the elements. -/
def cibRequests (op : String) (input : Json) : Handler Json := do
  let element (k : Key) : Bool := op != "cib_attributes" || k.root || k.id % 2 == 0
  let read {α : Type} (x : Except String α) : Handler α := x.mapError .error
  let c ← read (cibArg input "cib")
  let qs ← read do (← CibTrace.field (α := List Json) input "requests").mapM requestArg
  unless versionFits c.version do
    throw (.unsupported "a version beyond a C int from 0 up")
  let mut r : Replica := { node := { cib := c, disk := c }, order := c.content.map (·.1) }
  let mut out := #[]
  for q in qs do
    let (answer, r') ← step element r q
    out := out.push answer
    r := r'
  pure (Json.arr out)

/-- Run one operation of the CIB on its input. -/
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
  | "cib_elements" | "cib_attributes" => cibRequests op input
  | _ => throw (.unsupported s!"unknown operation: {op}")

end PcmkVerif.Cli
