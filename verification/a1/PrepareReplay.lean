/-
Copyright (c) 2026 MINGZE GAO. Released under the Apache 2.0 license.

Prepare a separate copy for the native checker. The kernel uses reducibility
hints to choose the order of unfolding. This program changes only that
metadata on the two named projections. Neither type nor body is edited.
The input must be an import-free proof part. Read the output back and compare
every declaration before accepting it.
-/
import Lean
open Lean System
set_option autoImplicit false

-- The standard BEq Expr uses alpha equivalence. It does not require equal binder names.
deriving instance BEq for Lean.QuotKind

def same (a b : ConstantInfo) : Bool := Id.run do
  match a, b with
  | .axiomInfo x, .axiomInfo y => return x == y
  | .defnInfo x, .defnInfo y => return x == y
  | .thmInfo x, .thmInfo y => return x == y
  | .opaqueInfo x, .opaqueInfo y => return x == y
  | .quotInfo x, .quotInfo y => return x.toConstantVal == y.toConstantVal && x.kind == y.kind
  | .inductInfo x, .inductInfo y =>
    return x.toConstantVal == y.toConstantVal && x.all == y.all &&
      x.numParams == y.numParams && x.numIndices == y.numIndices &&
      x.ctors == y.ctors && x.numNested == y.numNested && x.isRec == y.isRec &&
      x.isUnsafe == y.isUnsafe && x.isReflexive == y.isReflexive
  | .ctorInfo x, .ctorInfo y => return x == y
  | .recInfo x, .recInfo y => return x == y
  | _, _ => return false


def targets : List Name :=
  [`NormedField.toMetricSpace, `MetricSpace.toPseudoMetricSpace]

def main (args : List String) : IO Unit := do
  let [src, dest] := args | throw <| IO.userError "expected input and new output"
  let a := FilePath.mk src
  let b := FilePath.mk dest
  let some stem := a.fileStem | throw <| IO.userError "invalid module"
  if a.fileName != b.fileName || (← b.pathExists) then
    throw <| IO.userError "use the same file name in a new directory"
  let (raw, _) ← readModuleData a
  unless !raw.isModule && raw.imports.isEmpty && raw.entries.isEmpty &&
      raw.extraConstNames.isEmpty && raw.constNames == raw.constants.map (·.name) do
    throw <| IO.userError "expected an import-free proof part"
  let mut todo := targets
  let mut cs := #[]
  for c in raw.constants do
    if targets.contains c.name then
      let .defnInfo d := c | throw <| IO.userError "expected a definition"
      unless todo.contains d.name && d.hints == .abbrev && d.safety == .safe do
        throw <| IO.userError s!"unexpected projection {d.name}"
      todo := todo.erase d.name
      cs := cs.push (.defnInfo { d with hints := .regular 1 } : ConstantInfo)
      IO.println s!"{d.name}    abbrev -> regular 1"
    else
      cs := cs.push c
  unless todo.isEmpty do throw <| IO.userError s!"missing projections {todo}"
  saveModuleData b stem.toName { raw with constants := cs }
  let (out, _) ← readModuleData b
  unless !out.isModule && out.imports.isEmpty && out.entries.isEmpty &&
      out.extraConstNames.isEmpty && out.constNames == raw.constNames &&
      out.constants.size == raw.constants.size do
    throw <| IO.userError "module header changed"
  for x in raw.constants, y in out.constants do
    let restored ← if targets.contains x.name then do
      let .defnInfo d := y | throw <| IO.userError "missing output definition"
      unless d.hints == .regular 1 do throw <| IO.userError "wrong output hint"
      pure (.defnInfo { d with hints := .abbrev } : ConstantInfo)
    else pure y
    unless same x restored && x.type == y.type && x.value? true == y.value? true do
      throw <| IO.userError s!"unexpected change in {x.name}"
  IO.println s!"Compared {raw.constants.size} declarations. Only the two listed hints differ."
