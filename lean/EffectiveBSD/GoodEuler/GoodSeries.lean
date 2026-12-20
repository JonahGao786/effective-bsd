/-
Copyright (c) 2026 MINGZE GAO. Released under the Apache 2.0 license.
-/
import EffectiveBSD.GoodEuler.GoodReduction
import EffectiveBSD.GoodEuler.EulerCode

/-!
# Correctness of the local recurrence and incomplete Dirichlet coefficients

At a retained prime the recursive sequence is the actual coefficient
sequence of Mathlib's local power series. At an omitted prime the local
factor is one, so every strictly positive exponent contributes zero.
-/

noncomputable section

namespace EffectiveBSD.GoodEuler

open ZCode RationalPoints PowerSeries

def recurrenceSeries (z : ZCode × ℕ) : PowerSeries ℤ :=
  PowerSeries.mk fun n => val (sequence z n).1

def denominatorSeries (z : ZCode × ℕ) : PowerSeries ℤ :=
  1 - C (val z.1) * X + C (z.2 : ℤ) * X ^ 2

theorem recurrenceSeries_coeff (z : ZCode × ℕ) (k : ℕ) :
    coeff k (recurrenceSeries z) = val (sequence z k).1 := by
  rw [recurrenceSeries, coeff_mk]

theorem recurrenceSeries_prev (z : ZCode × ℕ) (k : ℕ) :
    coeff k (X * recurrenceSeries z) = val (sequence z k).2 := by
  cases k with
  | zero => simp [coeff_zero_eq_constantCoeff_apply, sequence]
  | succ k =>
    rw [coeff_succ_X_mul, recurrenceSeries_coeff]
    rfl

theorem recurrenceSeries_inverse (z : ZCode × ℕ) :
    denominatorSeries z * recurrenceSeries z = 1 := by
  ext k
  cases k with
  | zero =>
    rw [coeff_zero_eq_constantCoeff_apply, map_mul]
    simp [denominatorSeries, ← coeff_zero_eq_constantCoeff_apply (recurrenceSeries z),
      recurrenceSeries_coeff, sequence]
  | succ k =>
    rw [denominatorSeries, add_mul, sub_mul, one_mul, pow_two, mul_assoc,
      mul_assoc, mul_assoc X X, map_add, map_sub, coeff_C_mul, coeff_C_mul,
      coeff_succ_X_mul, coeff_succ_X_mul, recurrenceSeries_prev,
      recurrenceSeries_coeff, recurrenceSeries_coeff, sequence_succ, coeff_one]
    simp

theorem recurrenceSeries_eq (z : ZCode × ℕ) :
    invOfUnit (denominatorSeries z) 1 = recurrenceSeries z := by
  have h : constantCoeff (denominatorSeries z) = (↑(1 : ℤˣ) : ℤ) := by simp [denominatorSeries]
  calc
    _ = invOfUnit (denominatorSeries z) 1 * (denominatorSeries z * recurrenceSeries z) := by
      rw [recurrenceSeries_inverse, mul_one]
    _ = _ := by rw [← mul_assoc, invOfUnit_mul _ _ h, one_mul]

/-- Series at a natural prime. We use the empty Euler data at nonprime arguments. -/
def localSeries (m : Model) (p : ℕ) : PowerSeries ℤ :=
  if hp : p.Prime then
    letI : Fact p.Prime := ⟨hp⟩
    if excluded (integralize m) p then 1
    else ((curve m).baseChange (Padic p)).localPowerSeries (PadicInt p)
  else 1

theorem localSeries_omitted {m : Model} {p : ℕ} (h : excluded (integralize m) p = true) :
    localSeries m p = 1 := by
  simp [localSeries, h]

theorem localSeries_kept {m : Model} {p : ℕ} [hp : Fact p.Prime]
    (h : excluded (integralize m) p = false) :
    localSeries m p = ((curve m).baseChange (Padic p)).localPowerSeries (PadicInt p) := by
  simp [localSeries, hp.out, h]

theorem localSeries_rec {m : Model} {p : ℕ} [Fact p.Prime]
    (h : excluded (integralize m) p = false) :
    localSeries m p = recurrenceSeries (traceCode (integralize m) p, p) := by
  rw [localSeries_kept h, WeierstrassCurve.localPowerSeries, localPolynomial_good h]
  simp only [Polynomial.coe_add, Polynomial.coe_sub, Polynomial.coe_one, Polynomial.coe_mul,
    Polynomial.coe_X, Polynomial.coe_pow, Polynomial.coe_C]
  simpa only [denominatorSeries] using recurrenceSeries_eq (traceCode (integralize m) p, p)

theorem powerCode_eq (m : Model) {p : ℕ} (hp : p.Prime) (k : ℕ) :
    val (powerCode (integralize m,p) k) = coeff k (localSeries m p) := by
  have _ : Fact p.Prime := ⟨hp⟩
  cases h : excluded (integralize m) p with
  | true =>
    rw [localSeries_omitted h, coeff_one]
    by_cases hk : k = 0 <;> simp [powerCode, h, hk]
  | false =>
    rw [localSeries_rec h, recurrenceSeries_coeff]
    simp [powerCode, h]

/-- Multiplicative coefficients of the incomplete Euler product. -/
def incompleteCoeff (m : Model) (n : ℕ) : ℤ :=
  if n = 0 then 0 else ∏ p ∈ n.primeFactors, coeff (n.factorization p) (localSeries m p)

theorem goodCoeff_spec (m : Model) (n : ℕ) :
    val (goodCoeff m n) = incompleteCoeff m n := by
  by_cases h : n = 0
  · simp [goodCoeff, coeffCode, incompleteCoeff, h]
  rw [incompleteCoeff, ite_eq_right h, goodCoeff_eq m h]
  exact Finset.prod_congr rfl fun p hp => powerCode_eq m (Nat.mem_primeFactors.mp hp).1 _

end EffectiveBSD.GoodEuler
