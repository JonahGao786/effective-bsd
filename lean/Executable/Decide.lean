/-
Copyright (c) 2026 MINGZE GAO. Released under the Apache 2.0 license.
-/
/-
A dovetailed search with no external numerical oracle. Both the triangle
check and the Gaussian exclusion are concrete Lean programs.
-/
import Executable.Detect
import Executable.Triangle
import Executable.Loop
import Family386.Semidecision

namespace EffectiveBSD.Executable

open OAI.NumberTheory

theorem test_spec : CentralExclusion test :=
  fun _ _ hd _ _ hF => test_iff hd hF

def stage (n i : ℕ) : Option Bool :=
  if n = 0 then some false
  else if positive (squarefreePart n) i then some true
  else if analyticNegative test n i then some false else none

theorem stage_correct (bsd : BSD.MainStatement) {n i : ℕ} {b : Bool}
    (hit : stage n i = some b) : b = true ↔ CongruentNumber n := by
  unfold stage at hit
  split at hit
  next hn =>
    subst n
    simp [← Option.some.inj hit, not_congruent_zero]
  next hn =>
    split at hit
    next hp =>
      have h := (positive_iff (squarefreePart_pos (Nat.pos_of_ne_zero hn))).mp ⟨i,hp⟩
      rw [congruent_iff_squarefreePart]
      simp [← Option.some.inj hit, h]
    next =>
      split at hit
      next hneg =>
        have h := (analyticNegative_spec bsd test_spec).sound n i hneg
        simp [← Option.some.inj hit, h]
      next => contradiction

theorem stage_terminates (bsd : BSD.MainStatement) (n : ℕ) :
    ∃ i, (stage n i).isSome = true := by
  by_cases hn : n = 0
  · exact ⟨0, by simp [stage, hn]⟩
  by_cases h : CongruentNumber n
  · rw [congruent_iff_squarefreePart] at h
    obtain ⟨i,hi⟩ := (positive_iff (squarefreePart_pos (Nat.pos_of_ne_zero hn))).mpr h
    exact ⟨i,by simp [stage, hn, hi]⟩
  · obtain ⟨i,hi⟩ := (analyticNegative_spec bsd test_spec).complete n h
    exact ⟨i,by simp [stage, hn, hi]; split <;> rfl⟩

/-- Proof-erased total version parameterized by the precise input conjecture. -/
def checked (bsd : BSD.MainStatement) (n : ℕ) : Bool :=
  first (stage n) (stage_terminates bsd n)

theorem checked_iff (bsd : BSD.MainStatement) (n : ℕ) :
    checked bsd n = true ↔ CongruentNumber n :=
  stage_correct bsd (first_spec _ (stage_terminates bsd n))

/-- Runnable from the interpreter without supplying a proof of BSD. -/
def solve (n : ℕ) : Option Bool := loop (stage n) 0

/-- Under BSD the runnable loop really returns, with the verified result. -/
theorem solve_eq (bsd : BSD.MainStatement) (n : ℕ) :
    solve n = some (checked bsd n) := by
  obtain ⟨i,hi⟩ := stage_terminates bsd n
  obtain ⟨j,b,_,_,hj,hb⟩ := loop_hit (stage n) 0 i (by simpa using hi)
  have he : b = checked bsd n :=
    Bool.eq_iff_iff.mpr ((stage_correct bsd hj).trans (checked_iff bsd n).symm)
  exact hb.trans (congrArg some he)

theorem solve_iff (bsd : BSD.MainStatement) (n : ℕ) :
    solve n = some true ↔ CongruentNumber n := by
  rw [solve_eq bsd, Option.some.injEq, checked_iff bsd]

theorem solve_false_iff (bsd : BSD.MainStatement) (n : ℕ) :
    solve n = some false ↔ ¬CongruentNumber n := by
  rw [solve_eq bsd, Option.some.injEq, ← checked_iff bsd]
  simp

end EffectiveBSD.Executable
