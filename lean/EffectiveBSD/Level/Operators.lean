/-
Copyright (c) 2026 MINGZE GAO. Released under the Apache 2.0 license.
-/

import EffectiveBSD.Level.Matrices

/-!
# Moving the two parts of a prime Hecke operator

If B = [[1,b],[0,q]], translating B by the lower parameter qx
gives the lower parameter q²x followed by B, up to Γ₀(N). The
diagonal term instead gives the lower parameter x. These identities
hold at every prime, including the primes dividing N.
-/

noncomputable section

namespace EffectiveBSD.Level

open CongruenceSubgroup UpperHalfPlane
open OAI.NumberTheory.Transcendence.MixedTate.Modular
open OAI.NumberTheory.RankCircuits.XL.Classic
open scoped MatrixGroups ModularForm

open Matrix

variable {N T q : ℕ} {f : ℍ → ℂ}

private theorem B_split (hq : 0 < q) (b : ℕ) :
    Bmat 1 b q = Umat (b/q) * Bmat 1 0 q := by
  have h : 0 < 1 * (q : ℚ) := by positivity
  have hn : (q : ℚ) ≠ 0 := by positivity
  apply Units.ext
  rw [val_B h, Units.val_mul, val_U, val_B h, mul_fin_two]
  simp [hn]

private theorem B_lower (hq : 0 < q) (u : ℤ) :
    Bmat 1 0 q * lower u = lower (q*u) * Bmat 1 0 q := by
  apply Units.ext
  rw [Units.val_mul, Units.val_mul, val_lower, val_lower,
    val_B (by positivity : 0 < 1 * (q : ℚ)), mul_fin_two, mul_fin_two]
  simp

theorem move_B (hf : InvAt 2 (Gamma0 N) f) (hd : N ∣ T^2) (hq : 0 < q) (x b : ℕ) :
    move T (f ∣[(2 : ℤ)] Bmat 1 b q) (q*x) =
      move T f (q^2*x) ∣[(2 : ℤ)] Bmat 1 b q := by
  have ht : (N : ℤ) ∣ (q : ℤ)^3 * ((T : ℤ)*x)^2 := by
    rw [mul_pow]
    exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_left (by exact_mod_cast hd) _) _
  have h := upper_lower hf hq ((T : ℤ)*x) b ht
  rw [Int.cast_natCast] at h
  rw [move, move, B_split hq, SlashAction.slash_mul, ← SlashAction.slash_mul,
    B_lower hq, SlashAction.slash_mul,
    show (q : ℤ) * (T * ((q*x : ℕ) : ℤ)) = (q : ℤ)^2 * (T * (x:ℤ)) by push_cast; ring,
    h, SlashAction.slash_mul,
    show (T : ℤ) * ((q^2*x : ℕ) : ℤ) = (q : ℤ)^2 * (T * (x:ℤ)) by push_cast; ring]

theorem move_V (hq : 0 < q) (T x : ℕ) (f : ℍ → ℂ) :
    move T (f ∣[(2 : ℤ)] Vmat q) (q*x) =
      move T f x ∣[(2 : ℤ)] Vmat q := by
  rw [move, move, ← SlashAction.slash_mul, ← SlashAction.slash_mul]
  congr 1
  apply Units.ext
  rw [Units.val_mul, Units.val_mul, val_V hq, val_lower, val_lower, mul_fin_two, mul_fin_two]
  push_cast
  apply congr_two <;> ring

def firstPart (q : ℕ) (f : ℍ → ℂ) : ℍ → ℂ :=
  ∑ b ∈ Finset.range q, f ∣[(2 : ℤ)] Bmat 1 b q

def secondPart (q : ℕ) (c : ℂ) (f : ℍ → ℂ) : ℍ → ℂ :=
  (c/q) • f ∣[(2 : ℤ)] Vmat q

theorem move_operator (hf : InvAt 2 (Gamma0 N) f) (hd : N ∣ T^2) (hq : 0 < q)
    {c a : ℂ} (he : firstPart q f + secondPart q c f = a • f) (x : ℕ) :
    firstPart q (move T f (q^2*x)) + secondPart q c (move T f x) =
      a • move T f (q*x) := by
  have hu : move T (firstPart q f) (q*x) = firstPart q (move T f (q^2*x)) := by
    rw [move, firstPart, SlashAction.sum_slash, firstPart]
    exact Finset.sum_congr rfl (fun b _ => move_B hf hd hq x b)
  have hv : move T (secondPart q c f) (q*x) = secondPart q c (move T f x) := by
    rw [move, secondPart, rat_smul_slash (pos_lower _), secondPart]
    exact congrArg (fun g : ℍ → ℂ => (c/(q:ℂ)) • g) (move_V hq T x f)
  rw [← hu, ← hv, move, move, ← SlashAction.add_slash, he, rat_smul_slash (pos_lower _)]
  rfl

end EffectiveBSD.Level
