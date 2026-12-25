/-
Copyright (c) 2026 MINGZE GAO. Released under the Apache 2.0 license.
-/

import EffectiveBSD.Level.SharpIntegral
import EffectiveBSD.Level.Assembly

/-!
# Linear Fricke-level bounds in the absolute raw discriminant

A deep level prime divides c₄ as well as Δ. The explicit congruences
for this case convert the local bounds to one linear global bound.
-/

namespace EffectiveBSD.Level

open RationalPoints GoodEuler
open OAI.NumberTheory.RankCircuits
open XL.Classic

variable {m : Model} {N : ℕ} {A : Atlas}

theorem deep_large (W : WeierstrassCurve ℤ) {p : ℕ} (hp : p.Prime)
    (h₂ : p ≠ 2) (h₃ : p ≠ 3) (hc : (p:ℤ) ∣ W.c₄) (hd : (p:ℤ) ∣ W.Δ) :
    p^2 ∣ W.Δ.natAbs := by
  have h : p.Coprime 1728 := by
    apply hp.coprime_iff_not_dvd.mpr
    rw [show (1728:ℕ) = 2^6 * 3^3 by decide]
    intro e
    rcases hp.dvd_mul.mp e with a|b
    · exact h₂ ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp (hp.dvd_of_dvd_pow a))
    · exact h₃ ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_three).mp (hp.dvd_of_dvd_pow b))
  apply (h.pow_left 2).dvd_of_dvd_mul_left
  have hd' := Int.natAbs_dvd_natAbs.mpr (deep_prime W hp hc hd)
  rw [Int.natAbs_pow, Int.natAbs_mul, Int.natAbs_natCast] at hd'
  exact hd'

theorem linear_dvd [(curve m).IsElliptic] (h : LevelProfile m N)
    {K C : ℕ} (hpos : 0 < C) (h₂ : 2^K ∣ C) (h₃ : 9 ∣ C)
    (hb : ∀ p : Nat.Primes, N.factorization p.val ≤ localCap p.val)
    (htwo : N.factorization 2 ≤ K + 4) : N ∣ C * rawSize m := by
  have hne := (mul_pos hpos (rawSize_pos m)).ne'
  apply (Nat.factorization_prime_le_iff_dvd h.pos.ne' hne).mp
  intro p hp
  apply (hp.pow_dvd_iff_le_factorization hne).mp
  by_cases h0 : p ∣ N
  · have hd := h.dvd_rawSize ⟨p,hp⟩ h0
    by_cases h1 : N.factorization p ≤ 1
    · exact (pow_dvd_pow p h1).trans (by rw [pow_one]; exact dvd_mul_of_dvd_right hd _)
    let W := integerCurve (integralize m)
    have hc : (p:ℤ) ∣ W.c₄ := h.dvd_c₄ ⟨p,hp⟩ (lt_of_not_ge h1)
    have hv : N.factorization p ≤ localCap p := hb ⟨p,hp⟩
    rw [rawSize_eq] at hd ⊢
    have hd' : (p:ℤ) ∣ W.Δ := Int.natAbs_dvd_natAbs.mp (by simpa using hd)
    by_cases he₂ : p = 2
    · subst p
      refine (pow_dvd_pow 2 htwo).trans ?_
      rw [pow_add]
      exact mul_dvd_mul h₂ (Int.natAbs_dvd_natAbs.mpr (deep_two W hc hd'))
    by_cases he₃ : p = 3
    · subst p
      have ht : N.factorization 3 ≤ 5 := hv
      refine (pow_dvd_pow 3 ht).trans ?_
      rw [show (3:ℕ)^5 = 9*27 by decide]
      exact mul_dvd_mul h₃ (Int.natAbs_dvd_natAbs.mpr (deep_three W hc hd'))
    have ht : N.factorization p ≤ 2 := by simpa [localCap,he₂,he₃] using hv
    exact (pow_dvd_pow p ht).trans (dvd_mul_of_dvd_right (deep_large W hp he₂ he₃ hc hd') _)
  · rw [Nat.factorization_eq_zero_of_not_dvd h0, pow_zero]
    exact one_dvd _

def linearCap (m : Model) : ℕ := 1152 * rawSize m

theorem prim_linearCap : Primrec linearCap :=
  Primrec.nat_mul.comp (.const 1152) prim_rawSize

theorem level_dvd_linear [(curve m).IsElliptic] (hA : A.StrongAt N)
    (hp : ∀ p : Nat.Primes, primePolynomial (curve m) p = A.poly p) :
    N ∣ linearCap m :=
  linear_dvd (K := 7) (C := 1152) (profile_of_strongAt hA hp)
    (by decide) (by decide) (by decide) (exponent_bound hA)
    (exponent_bound hA ⟨2, Nat.prime_two⟩)

theorem boundedModularityLinear (hmod : XL.Modularity) (he : (curve m).IsElliptic) :
    ∃ A : Atlas, ∃ N : ℕ, A.StrongAt N ∧ N ≤ linearCap m ∧
      ∀ p : Nat.Primes, primePolynomial (curve m) p = A.poly p := by
  obtain ⟨A, ⟨N, hN⟩, hp⟩ := hmod (curve m) he
  let _ := he
  have ht : 0 < linearCap m := mul_pos (by decide) (rawSize_pos m)
  exact ⟨A, N, hN, Nat.le_of_dvd ht (level_dvd_linear (m := m) hN hp), hp⟩

end EffectiveBSD.Level
