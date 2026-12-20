/-
Copyright (c) 2026 MINGZE GAO. Released under the Apache 2.0 license.
-/
/-
The executable evaluator uses Lean's checked least-fixed-point construction
for Option. The finite hitting theorem supplies a termination argument that
does not require any user-provided proof in the executable interface.
-/

namespace EffectiveBSD.Executable

def loop (f : Nat → Option Bool) (i : Nat) : Option Bool :=
  match f i with
  | some b => some b
  | none => loop f (i+1)
partial_fixpoint

/-- The evaluator returns a genuine hit after at most t+1 inspected stages. -/
theorem loop_hit (f : Nat → Option Bool) (i t : Nat) (hit : (f (i+t)).isSome = true) :
    ∃ j b, i ≤ j ∧ j ≤ i+t ∧ f j = some b ∧ loop f i = some b := by
  induction t generalizing i with
  | zero =>
    rw [loop]
    cases h : f i with
    | some b => exact ⟨i,b,Nat.le_refl _,Nat.le_refl _,h,rfl⟩
    | none => simp [h] at hit
  | succ t ih =>
    rw [loop]
    cases h : f i with
    | some b => exact ⟨i,b,Nat.le_refl _,Nat.le_add_right _ _,h,rfl⟩
    | none =>
      rw [show i+t.succ = i+1+t by omega] at hit
      obtain ⟨j,b,hj,hj',hf,hb⟩ := ih (i+1) hit
      exact ⟨j,b,by omega,by omega,hf,hb⟩

end EffectiveBSD.Executable
