import Lean.Elab.ParseImportsFast

def main (args : List String) : IO Unit := do
  let [input] := args | throw (IO.userError "usage: parse <file listing modules>")
  let lines ← IO.FS.lines input
  for file in lines do
    let h ← Lean.parseImports' (← IO.FS.readFile file) file
    IO.println (toString (Lean.toJson h).compress)
