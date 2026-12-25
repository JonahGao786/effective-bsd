/-
Copyright (c) 2026 MINGZE GAO. Released under the Apache 2.0 license.
-/
import EffectiveBSD.GoodEuler.SemistableTest
import EffectiveBSD.GoodEuler.NonAdditive
import EffectiveBSD.GoodEuler.LocalPolynomial

/-!
# Level support and a sufficient condition for effective control

An Euler-polynomial description of a modular level implies that every
level prime divides the raw discriminant. Exponents above one require
both c₄ and the raw discriminant to vanish modulo that prime.
-/

noncomputable section

namespace EffectiveBSD.GoodEuler

open WeierstrassCurve Polynomial RationalPoints

/-- The two local implications used from strong modularity. -/
structure LevelProfile (m : Model) (N : ℕ) : Prop where
  pos : 0 < N
  ramified (p : Nat.Primes) : N.factorization p.val ≠ 0 →
    ∃ a : ℤ, primePolynomial (curve m) p = 1 - C a * X
  deep (p : Nat.Primes) : 1 < N.factorization p.val →
    primePolynomial (curve m) p = 1

private theorem quad_ne_linear (a b : ℤ) (p : ℕ) (hp : 0 < p) :
    1 - C a * X + C (p : ℤ) * X ^ 2 ≠ 1 - C b * X := by
  intro h
  have ha := congrArg (Polynomial.eval (1 : ℤ)) h
  have hb := congrArg (Polynomial.eval (-1 : ℤ)) h
  simp at ha hb
  omega

private theorem quad_ne_one (a : ℤ) (p : ℕ) (hp : 0 < p) :
    1 - C a * X + C (p : ℤ) * X ^ 2 ≠ 1 := by
  simpa using quad_ne_linear a 0 p hp

theorem primePolynomial_ne_one_of_c₄ {m : Model} [(curve m).IsElliptic] (p : Nat.Primes)
    (h : ¬ (p.val : ℤ) ∣ (integerCurve (integralize m)).c₄) :
    primePolynomial (curve m) p ≠ 1 := by
  have _ : Fact p.val.Prime := ⟨p.property⟩
  have hq : Nat.card (IsLocalRing.ResidueField (PadicInt p.val)) = p.val :=
    (Nat.card_congr PadicInt.residueField.toEquiv).trans (Nat.card_zmod _)
  have ha := not_additive_of_c₄ h
  let M := ((curve m).baseChange (Padic p.val)).minimal (PadicInt p.val)
  unfold primePolynomial WeierstrassCurve.localPolynomial
  rw [hq]
  rcases hasGoodReduction_or_hasMultiplicativeReduction_or_hasAdditiveReduction
      (PadicInt p.val) (W := M) with hg|hm|hb
  · rw [ite_eq_left hg]
    exact quad_ne_one _ _ p.property.pos
  · rw [ite_eq_right (hm.not_hasGoodReduction _), ite_eq_left hm]
    split <;> simp [Polynomial.X_ne_zero]
  · exact (ha hb).elim

namespace LevelProfile

variable {m : Model} {N : ℕ}

theorem dvd_rawSize (h : LevelProfile m N) (p : Nat.Primes) (hp : p.val ∣ N) :
    p.val ∣ rawSize m := by
  have _ : Fact p.val.Prime := ⟨p.property⟩
  have he := (p.property.dvd_iff_one_le_factorization h.pos.ne').mp hp
  obtain ⟨b,hb⟩ := h.ramified p (Nat.ne_of_gt he)
  by_contra hn
  have hgood : excluded (integralize m) p.val = false :=
    Bool.eq_false_iff.mpr (mt (excluded_iff_dvd_rawSize m p.val).mp hn)
  exact quad_ne_linear _ b _ p.property.pos ((localPolynomial_good hgood).symm.trans hb)

variable [(curve m).IsElliptic]

theorem dvd_c₄ (h : LevelProfile m N) (p : Nat.Primes) (hp : 1 < N.factorization p.val) :
    (p.val : ℤ) ∣ (integerCurve (integralize m)).c₄ := by
  by_contra hn
  exact primePolynomial_ne_one_of_c₄ p hn (h.deep p hp)

theorem dvd_pow_of_depth (h : LevelProfile m N) {K : ℕ} (hK : 1 ≤ K)
    (hb : ∀ p : Nat.Primes, p.val ∣ rawSize m →
      (p.val : ℤ) ∣ (integerCurve (integralize m)).c₄ → N.factorization p.val ≤ K) :
    N ∣ rawSize m ^ K := by
  apply (Nat.factorization_prime_le_iff_dvd h.pos.ne' (pow_ne_zero _ (rawSize_pos m).ne')).mp
  intro p hp
  by_cases hd : p ∣ N
  · have hpd := h.dvd_rawSize ⟨p,hp⟩ hd
    have h₁ : 1 ≤ (rawSize m).factorization p :=
      (hp.dvd_iff_one_le_factorization (rawSize_pos m).ne').mp hpd
    have h₂ : N.factorization p ≤ K := by
      by_cases hh : N.factorization p ≤ 1
      · exact hh.trans hK
      · exact hb ⟨p,hp⟩ hpd (h.dvd_c₄ ⟨p,hp⟩ (lt_of_not_ge hh))
    rw [Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul]
    exact h₂.trans (Nat.le_mul_of_pos_right _ h₁)
  · rw [Nat.factorization_eq_zero_of_not_dvd hd]
    exact Nat.zero_le _

theorem dvd_pow_of_additive (h : LevelProfile m N) {K : ℕ} (hK : 1 ≤ K)
    (hb : ∀ p : Nat.Primes, primePolynomial (curve m) p = 1 → N.factorization p.val ≤ K) :
    N ∣ rawSize m ^ K := by
  apply h.dvd_pow_of_depth hK
  intro p _ _
  by_cases he : 1 < N.factorization p.val
  · exact hb p (h.deep p he)
  · exact (le_of_not_gt he).trans hK

theorem dvd_of_nontrivial (h : LevelProfile m N)
    (hs : ∀ p : Nat.Primes, primePolynomial (curve m) p ≠ 1) : N ∣ rawSize m := by
  have hh := h.dvd_pow_of_additive (K := 1) le_rfl fun p hp => (hs p hp).elim
  rwa [pow_one] at hh

theorem dvd_of_rawSemistable (h : LevelProfile m N) (hs : rawSemistable m = true) :
    N ∣ rawSize m := by
  have hh := h.dvd_pow_of_depth (K := 1) le_rfl fun p hd hc =>
    ((rawSemistable_iff m).mp hs p.val p.property hd hc).elim
  rwa [pow_one] at hh

theorem le_of_rawSemistable (h : LevelProfile m N) (hs : rawSemistable m = true) :
    N ≤ rawSize m := Nat.le_of_dvd (rawSize_pos m) (h.dvd_of_rawSemistable hs)

end LevelProfile

end EffectiveBSD.GoodEuler
