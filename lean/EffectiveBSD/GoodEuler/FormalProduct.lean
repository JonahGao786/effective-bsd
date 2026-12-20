/-
Copyright (c) 2026 MINGZE GAO. Released under the Apache 2.0 license.
-/
import EffectiveBSD.GoodEuler.GoodSeries

/-!
# The incomplete formal Euler product

The local factors are Mathlib's local power series at retained primes,
and the constant series one at omitted primes.
-/

noncomputable section

namespace EffectiveBSD.GoodEuler

open RationalPoints ArithmeticFunction Filter

theorem localSeries_constant (m : Model) (p : ℕ) :
    (localSeries m p).constantCoeff = 1 := by
  by_cases hp : p.Prime
  · have _ : Fact p.Prime := ⟨hp⟩
    cases he : excluded (integralize m) p with
    | true => rw [localSeries_omitted he, map_one]
    | false =>
      rw [localSeries_kept he, WeierstrassCurve.localPowerSeries,
        PowerSeries.constantCoeff_invOfUnit]
      simp
  · simp [localSeries, hp]

def localArithmetic (m : Model) (p : Nat.Primes) : ArithmeticFunction ℤ :=
  ofPowerSeries p.val (localSeries m p.val)

def incompleteEuler (m : Model) : ArithmeticFunction ℤ := eulerProduct (localArithmetic m)

theorem incompleteEuler_multiplicative (m : Model) : IsMultiplicative (incompleteEuler m) := by
  apply isMultiplicative_eulerProduct
  intro p
  have h : IsPrimePow p.val := ⟨p.val, 1, Nat.prime_iff.mp p.property, by decide, pow_one _⟩
  exact isMultiplicative_ofPowerSeries_of_isPrimePow p.val h _ (localSeries_constant m p.val)

private theorem local_mul_at_prime {q p : Nat.Primes} (hne : q ≠ p)
    (m : Model) (f : ArithmeticFunction ℤ) (k : ℕ) :
    (localArithmetic m q * f) (p.val^k) = f (p.val^k) := by
  rw [ArithmeticFunction.mul_apply, Finset.sum_eq_single (1,p.val^k)]
  · simp [localArithmetic, localSeries_constant]
  · intro v hv hdiff
    have hv' := (Nat.mem_divisorsAntidiagonal.mp hv).1
    have h1 : v.1 ≠ 1 := by
      intro he
      have h2 : v.2 = p.val^k := by simpa [he] using hv'
      exact hdiff (Prod.ext he h2)
    have hn : ¬ ∃ j : ℕ, q.val^j = v.1 := by
      rintro ⟨j,hj⟩
      have hj0 : j ≠ 0 := by
        intro hz
        exact h1 (by rw [← hj, hz, pow_zero])
      have hq : q.val ∣ v.1 := by rw [← hj]; exact dvd_pow_self _ hj0
      have hd : q.val ∣ p.val^k := hq.trans ⟨v.2, hv'.symm⟩
      exact hne (Subtype.ext ((Nat.prime_dvd_prime_iff_eq q.property p.property).mp
        (q.property.dvd_of_dvd_pow hd)))
    rw [localArithmetic, ofPowerSeries_apply q.property.one_lt, Function.extend_apply' _ _ _ hn,
      Pi.zero_apply, zero_mul]
  · intro h
    exact (h (Nat.mem_divisorsAntidiagonal.mpr
      ⟨one_mul _, pow_ne_zero k p.property.ne_zero⟩)).elim

private theorem avoid_prime (m : Model) (f : ArithmeticFunction ℤ) (k : ℕ)
    (p : Nat.Primes) (s : Finset Nat.Primes) (hs : p ∉ s) :
    ((∏ q ∈ s, localArithmetic m q) * f) (p.val^k) = f (p.val^k) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert q s hq ih =>
    have hne : q ≠ p := by rintro rfl; exact hs (Finset.mem_insert_self _ _)
    have ht : p ∉ s := fun h => hs (Finset.mem_insert_of_mem h)
    rw [Finset.prod_insert hq, mul_assoc, local_mul_at_prime hne, ih ht]

theorem incompleteEuler_pow (m : Model) (p : Nat.Primes) (k : ℕ) :
    incompleteEuler m (p.val^k) = PowerSeries.coeff k (localSeries m p.val) := by
  have hN : Northcott (fun p : Nat.Primes => p.val) :=
    ⟨fun b => (Set.finite_Iic b).preimage Subtype.val_injective.injOn⟩
  have h := tendsTo_eulerProduct_ofPowerSeries (fun p : Nat.Primes => p.val)
    (fun p => localSeries m p.val) (fun p => localSeries_constant m p.val) (p.val^k)
  obtain ⟨s,hs,he⟩ := ((eventually_ge_atTop ({p} : Finset Nat.Primes)).and h).exists
  have hp : p ∈ s := hs (Finset.mem_singleton_self _)
  change (∏ q ∈ s, localArithmetic m q) (p.val^k) = incompleteEuler m (p.val^k) at he
  rw [← he, ← Finset.prod_erase_mul _ _ hp, avoid_prime _ _ _ _ _ (Finset.notMem_erase _ _),
    localArithmetic, ofPowerSeries_apply_pow p.property.one_lt]

theorem incompleteCoeff_eq (m : Model) (n : ℕ) :
    incompleteCoeff m n = incompleteEuler m n := by
  by_cases hn : n = 0
  · simp [incompleteCoeff, hn]
  rw [incompleteCoeff, ite_eq_right hn,
    (incompleteEuler_multiplicative m).multiplicative_factorization _ hn, Finsupp.prod,
    Nat.support_factorization]
  exact Finset.prod_congr rfl fun p hp =>
    (incompleteEuler_pow m ⟨p, (Nat.mem_primeFactors.mp hp).1⟩ (n.factorization p)).symm

theorem goodCoeff_eulerProduct (m : Model) (n : ℕ) :
    ZCode.val (goodCoeff m n) = incompleteEuler m n :=
  (goodCoeff_spec m n).trans (incompleteCoeff_eq m n)

end EffectiveBSD.GoodEuler
