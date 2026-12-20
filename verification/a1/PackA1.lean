/-
Copyright (c) 2026 MINGZE GAO. Released under the Apache 2.0 license.

A small index for the 14 independent proof parts and the compiled application.
Only the module container is written here. The sole declaration in it comes
unchanged from the elaborated entry point. No proof or type is constructed.
-/
import Lean

open Lean System
set_option autoImplicit false

def main (args : List String) : IO Unit := do
  let entry :: dest :: parts := args |
    throw <| IO.userError "expected ResidueA1.olean A1Proof.olean and the proof parts"
  let target := FilePath.mk dest
  if ← target.pathExists then throw <| IO.userError "destination already exists"
  unless target.fileName == some "A1Proof.olean" && parts.length == 14 do
    throw <| IO.userError "wrong destination or number of parts"
  let (input, _) ← Lean.readModuleData (FilePath.mk entry)
  let name := `EffectiveBSD.congruent_of_mod8
  let some proof := input.constants.find? (·.name == name) |
    throw <| IO.userError "final theorem missing"
  unless proof.isTheorem && !proof.isUnsafe && !proof.isPartial do
    throw <| IO.userError "expected a safe theorem"
  let mut imports : Array Import := #[]
  for p in parts do
    let path := FilePath.mk p
    let some simple := path.fileStem | throw <| IO.userError "file without a module name"
    unless simple.startsWith "A1Part" && (← path.pathExists) do
      throw <| IO.userError s!"missing or invalid part {p}"
    imports := imports.push { module := simple.toName }
  unless (imports.map (·.module)).toList.eraseDups.length == 14 do
    throw <| IO.userError "repeated part"
  Lean.saveModuleData target `A1Proof
    {isModule := false, imports, constNames := #[name],
     constants := #[proof], extraConstNames := #[], entries := #[]}
  let (pack, _) ← Lean.readModuleData target
  unless pack.constNames == #[name] && pack.constants.size == 1 &&
      pack.imports.map (·.module) == imports.map (·.module) && pack.entries.isEmpty do
    throw <| IO.userError "unexpected index contents"
  let some (ConstantInfo.thmInfo t) := pack.constants[0]? | throw <| IO.userError "theorem missing in index"
  let .thmInfo original := proof | throw <| IO.userError "expected a theorem"
  unless t == original do throw <| IO.userError "application changed"
  IO.println s!"Copied {name} with its original type and proof term. Linked {imports.size} parts."
