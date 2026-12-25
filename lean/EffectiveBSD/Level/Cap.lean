/-
Copyright (c) 2026 MINGZE GAO. Released under the Apache 2.0 license.
-/

import EffectiveBSD.GoodEuler.AtlasProfile

/-!
# From local exponents to a primitive recursive bound

Let D be the absolute value of the discriminant of the integral equation
computed from the input. If each level prime divides D, the bounds 11, 5
and 2 give N dividing both D^11 and 2^9 3^3 D².
-/

namespace EffectiveBSD.Level

open RationalPoints GoodEuler

def localCap (p : ℕ) : ℕ :=
  if p = 2 then 11 else if p = 3 then 5 else 2

def levelCap (m : Model) : ℕ := 13824 * (rawSize m)^2

theorem prim_levelCap : Primrec levelCap :=
  Primrec.nat_mul.comp (.const 13824) (prim_nat_pow.comp prim_rawSize (.const 2))

theorem levelCap_pos (m : Model) [(curve m).IsElliptic] : 0 < levelCap m :=
  mul_pos (by decide) (pow_pos (rawSize_pos m) _)

theorem extra_exponent (p : ℕ) (hp : p.Prime) :
    localCap p ≤ Nat.factorization 13824 p + 2 := by
  unfold localCap
  by_cases h2 : p = 2
  · have h : 9 ≤ Nat.factorization 13824 p :=
      (hp.pow_dvd_iff_le_factorization (by decide : 13824 ≠ 0)).mp (by rw [h2]; decide)
    rw [ite_eq_left h2]
    omega
  rw [ite_eq_right h2]
  by_cases h3 : p = 3
  · have h : 3 ≤ Nat.factorization 13824 p :=
      (hp.pow_dvd_iff_le_factorization (by decide : 13824 ≠ 0)).mp (by rw [h3]; decide)
    rw [ite_eq_left h3]
    omega
  rw [ite_eq_right h3]
  omega

theorem divides_levelCap {m : Model} [(curve m).IsElliptic] {N : ℕ}
    (h : LevelProfile m N) (hb : ∀ q : Nat.Primes, N.factorization q.val ≤ localCap q.val) :
    N ∣ levelCap m := by
  apply (Nat.factorization_prime_le_iff_dvd h.pos.ne' (levelCap_pos m).ne').mp
  intro p hp
  by_cases hd : p ∣ N
  · have hD := h.dvd_rawSize ⟨p,hp⟩ hd
    have hv := (hp.dvd_iff_one_le_factorization (rawSize_pos m).ne').mp hD
    refine ((hb ⟨p,hp⟩).trans (extra_exponent p hp)).trans ?_
    rw [levelCap, Nat.factorization_mul (by decide : 13824 ≠ 0)
      (pow_ne_zero _ (rawSize_pos m).ne'), Finsupp.add_apply,
      Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul]
    omega
  · rw [Nat.factorization_eq_zero_of_not_dvd hd]
    exact Nat.zero_le _

end EffectiveBSD.Level
