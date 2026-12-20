import Lean.Environment

/-!
Count constants in an import-free proof file and the corresponding
addDecl calls in lean4lean 0048ed7. Constructors and recursors are
compared against generated declarations. Each inductive group is
submitted in one declaration.
-/

open Lean

def main (args : List String) : IO Unit := do
  for arg in args do
    let (d,_) ← readModuleData ⟨arg⟩
    unless d.imports.isEmpty do throw <| IO.userError "Expected an import-free export"
    let mut ctors := 0
    let mut recs := 0
    let mut mutualExtra := 0
    let mut quotients := 0
    let mut thms := 0
    let mut inductives := 0
    for ci in d.constants do
      if ci.isUnsafe || ci.isPartial then throw <| IO.userError s!"Skipped constant {ci.name}"
      match ci with
      | .ctorInfo _ => ctors := ctors + 1
      | .recInfo _ => recs := recs + 1
      | .quotInfo _ => quotients := quotients + 1
      | .thmInfo _ => thms := thms + 1
      | .inductInfo iv =>
        inductives := inductives + 1
        if iv.all.head? != some iv.name then mutualExtra := mutualExtra + 1
      | _ => pure ()
    let expected := d.constants.size - ctors - recs - mutualExtra
    IO.println s!"{arg}: {d.constants.size} constants, {thms} theorems, {inductives} inductives, {quotients} quotient constants"
    IO.println s!"Constructors {ctors}, recursors {recs}, extra members of mutual blocks {mutualExtra}"
    IO.println s!"Expected lean4lean addDecl calls {expected}"
