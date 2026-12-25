/-
Copyright (c) 2026 MINGZE GAO. Released under the Apache 2.0 license.
-/

import EffectiveBSD.Level.Fricke
import EffectiveBSD.Level.Conjugation
import EffectiveBSD.Level.Cyclotomic
import EffectiveBSD.Level.Cap

/-!
# Explicit exponent bounds for the Fricke level

At a prime p, if m=p^(k+1) and m³ divides N, every unit modulo m has
square one. Taking the unit 2 at odd primes, or 3 at 2, suffices.
-/

noncomputable section

namespace EffectiveBSD.Level

open OAI.NumberTheory.RankCircuits.XL.Classic
open OAI.NumberTheory.Transcendence.MixedTate.Elliptic

variable [QGalois] {N : ℕ} {A : Atlas} (hA : A.StrongAt N)

include hA

theorem cube_obstruction (q : Nat.Primes) (k : ℕ) {r d : ℕ}
    (hr : r.Coprime q.val) (hd : r*r = d+1) (hc : (q.val^(k+1))^3 ∣ N) :
    q.val^(k+1) ∣ d := by
  let m := q.val^(k+1)
  have hm : 1 < m := one_lt_pow₀ q.prop.one_lt (by omega)
  let _ : NeZero N := ⟨hA.pos.ne'⟩
  let _ : NeZero m := ⟨(zero_lt_one.trans hm).ne'⟩
  obtain ⟨a, ha⟩ := hc
  let T := m^2*a
  have hT : N = T*m := by
    change N = m^3*a at ha
    rw [ha]
    unfold T
    ring
  have ht : m^2 ∣ T := dvd_mul_right _ _
  obtain ⟨F,h,he⟩ := hA.cusp
  have hz := lower_primitive hA h he q k hT ht
  exact cyclotomic_obstruction (zero_lt_one.trans hm) hz (square_fixes h hT ht hm)
    (hr.pow_right _) hd

theorem factorization_le (q : Nat.Primes) :
    N.factorization q.val ≤ localCap q.val := by
  unfold localCap
  by_cases h2 : q.val = 2
  · rw [ite_eq_left h2]
    by_contra! h
    have hd := (q.prop.pow_dvd_iff_le_factorization hA.pos.ne').mpr (show
      12 ≤ N.factorization q.val by omega)
    have hr : Nat.Coprime 3 q.val := by rw [h2]; decide
    have h8 := cube_obstruction hA q 3 hr (d := 8) (by decide)
      (by rw [← pow_mul]; exact hd)
    rw [h2] at h8
    exact (by decide : ¬ (2 : ℕ)^(3+1) ∣ 8) h8
  rw [ite_eq_right h2]
  have hr : Nat.Coprime 2 q.val := Nat.prime_two.coprime_iff_not_dvd.mpr (fun h =>
    h2 ((Nat.prime_dvd_prime_iff_eq Nat.prime_two q.prop).mp h).symm)
  by_cases h3 : q.val = 3
  · rw [ite_eq_left h3]
    by_contra! h
    have hd := (q.prop.pow_dvd_iff_le_factorization hA.pos.ne').mpr (show
      6 ≤ N.factorization q.val by omega)
    have h9 := cube_obstruction hA q 1 hr (d := 3) (by decide)
      (by rw [← pow_mul]; exact hd)
    rw [h3] at h9
    exact (by decide : ¬ (3 : ℕ)^(1+1) ∣ 3) h9
  rw [ite_eq_right h3]
  by_contra! h
  have hd := (q.prop.pow_dvd_iff_le_factorization hA.pos.ne').mpr (show
    3 ≤ N.factorization q.val by omega)
  have hq := cube_obstruction hA q 0 hr (d := 3) (by decide)
    (by rw [← pow_mul]; exact hd)
  rw [Nat.zero_add, pow_one] at hq
  exact h3 ((Nat.prime_dvd_prime_iff_eq q.prop Nat.prime_three).mp hq)

theorem factorization_le_eleven (q : Nat.Primes) : N.factorization q.val ≤ 11 := by
  refine (factorization_le hA q).trans ?_
  unfold localCap
  split_ifs <;> decide

end EffectiveBSD.Level
