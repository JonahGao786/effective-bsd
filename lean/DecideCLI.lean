/-
Copyright (c) 2026 MINGZE GAO. Released under the Apache 2.0 license.
-/
/-
Run with lean --run after compiling the imports.
A result from solve carries the mathematical guarantee in Executable.Decide.
-/
import Executable.Decide

open EffectiveBSD.Executable

private def usage : IO UInt32 := do
  IO.eprintln "Usage: solve n ... | stage n i | disk d n s"
  pure 2

def main (args : List String) : IO UInt32 := do
  match args with
  | "solve" :: x :: xs =>
    for t in x :: xs do
      let some n := t.toNat? | return ← usage
      match solve n with
      | some b => IO.println s!"{n} {b}"
      | none => return 1
    return 0
  | ["stage",a,b] =>
    let some n := a.toNat? | return ← usage
    let some i := b.toNat? | return ← usage
    IO.println (repr (stage n i))
    return 0
  | ["disk",a,b,c] =>
    let some d := a.toNat? | return ← usage
    let some n := b.toNat? | return ← usage
    let some s := c.toNat? | return ← usage
    let e := enclosure d n s
    IO.println s!"{e.1.1} {e.1.2} {e.2} {excludes e}"
    return 0
  | _ => usage
