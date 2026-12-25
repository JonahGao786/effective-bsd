/-
Copyright (c) 2026 MINGZE GAO. Released under the Apache 2.0 license.
-/

import OAI.NumberTheory.RankCircuits.XL.Classic.Notes
import Mathlib.Analysis.Complex.Basic

/-!
# Transport of all Fourier coefficients from the first

The argument is an induction on the prime Hecke recurrence. Translating
by n²x at index n avoids division modulo the auxiliary modulus.
-/

noncomputable section

namespace EffectiveBSD.Level
open OAI.NumberTheory.RankCircuits.XL.Classic

theorem transport (A : Atlas) (b : ℕ → ℕ → ℂ)
    (h : ∀ (q : Nat.Primes) (n x : ℕ),
      b (q.val^2*x) (q.val*n) = A.trace q * b (q.val*x) n -
        if q.val ∣ n then A.det q * b x (n/q.val) else 0)
    {n : ℕ} (hn : 0 < n) (x : ℕ) :
    b (n^2*x) n = A.coeff n * b (n*x) 1 := by
  refine rough_rec (P := fun n => ∀ y : ℕ, b (n^2*y) n = A.coeff n * b (n*y) 1)
    (by simp) ?_ hn (rough_all n) x
  intro q _ n _ _ ih ih' y
  rw [mul_pow, mul_assoc, h, show q.val * (n ^ 2 * y) = n^2 * (q.val*y) by ring,
    ih, show n * (q.val * y) = q.val * n * y by ring, A.coeff_rec]
  by_cases hd : q.val ∣ n
  · have e : n^2*y = (n/q.val)^2 * (q.val^2*y) := by
      rw [← mul_assoc, ← mul_pow, Nat.div_mul_cancel hd]
    have e' : n/q.val * (q.val^2*y) = q.val*n*y := by
      rw [sq, ← mul_assoc, ← mul_assoc, Nat.div_mul_cancel hd, mul_comm n]
    rw [ite_eq_left hd, ite_eq_left hd, e, ih' hd, e']
    push_cast
    ring
  · rw [ite_eq_right hd, ite_eq_right hd]
    push_cast
    ring

end EffectiveBSD.Level
