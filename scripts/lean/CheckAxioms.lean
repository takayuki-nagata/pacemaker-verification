-- SPDX-License-Identifier: GPL-2.0-or-later
import Lean

/-!
Checks that every declaration of the project depends only on the standard axioms.

Run with `lake env lean --run scripts/lean/CheckAxioms.lean` after `lake build`.
It imports the modules below, collects the axioms of every constant defined in a module
whose name starts with `PcmkVerif`, and fails if any of them uses an axiom outside
`allowed`. `sorryAx` (from `sorry`), `Lean.ofReduceBool` and `Lean.trustCompiler` (from
`native_decide` and `implemented_by`) and any `axiom` declared in the project are reported.
-/

open Lean

def roots : Array Name := #[`PcmkVerif, `PcmkVerif.Cli.Main]

def allowed : NameSet :=
  [``propext, ``Classical.choice, ``Quot.sound].foldl (·.insert ·) {}

def isProjectModule (m : Name) : Bool := (`PcmkVerif).isPrefixOf m

def main : IO UInt32 := do
  initSearchPath (← findSysroot)
  let env ← importModules (roots.map ({ module := · })) {} (trustLevel := 0)
  let mods := env.header.moduleNames
  let mut names : Array Name := #[]
  for (n, _) in env.constants.map₁.toList do
    if let some idx := env.getModuleIdxFor? n then
      if isProjectModule mods[idx.toNat]! then names := names.push n
  names := names.qsort Name.lt
  let ctx : Core.Context := { fileName := "<check-axioms>", fileMap := default }
  let (bad, _) ← (do
      let mut bad : Array (Name × Array Name) := #[]
      for n in names do
        let axs ← collectAxioms n
        let extra := axs.filter (!allowed.contains ·)
        unless extra.isEmpty do bad := bad.push (n, extra)
      return bad : CoreM _).toIO ctx { env }
  if bad.isEmpty then
    IO.println s!"check-axioms: OK ({names.size} declarations, only propext/Classical.choice/Quot.sound)"
    return 0
  for (n, extra) in bad do
    IO.eprintln s!"check-axioms: {n} depends on {extra.toList}"
  IO.eprintln s!"check-axioms: FAILED ({bad.size} declarations)"
  return 1
