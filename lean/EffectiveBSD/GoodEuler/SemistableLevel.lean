/-
Copyright (c) 2026 MINGZE GAO. Released under the Apache 2.0 license.
-/
import EffectiveBSD.GoodEuler.AtlasProfile
import EffectiveBSD.GoodEuler.BadAtUnit

/-!
# The exact modular level for raw semistable equations

It is the product of the distinct primes in the raw discriminant,
even when the discriminant itself is not squarefree.
-/

namespace EffectiveBSD.GoodEuler

open RationalPoints Polynomial OAI.NumberTheory.RankCircuits.XL.Classic

def rawRadical (m : Model) : ℕ := (omittedList m).prod

theorem prim_rawRadical : Primrec rawRadical := by
  have hm : Primrec₂ fun (_ : Model) (z : ℕ × ℕ) => z.1 * z.2 :=
    Primrec₂.mk (Primrec.nat_mul.comp (Primrec.fst.comp .snd) (Primrec.snd.comp .snd))
  refine (Primrec.list_foldr prim_omittedList (.const 1) hm).of_eq ?_
  intro m
  unfold rawRadical
  induction omittedList m with
  | nil => rfl
  | cons p l ih => simp [ih]

theorem rawRadical_eq (m : Model) :
    rawRadical m = ∏ p ∈ (rawSize m).primeFactors, p := by
  simpa [rawRadical, omittedList, primeList] using
    (List.prod_toFinset id (omittedList_nodup m)).symm

variable {m : Model} [(curve m).IsElliptic] {N : ℕ} {A : Atlas}

theorem exponent_one_of_rawSemistable (hs : rawSemistable m = true)
    (hA : A.StrongAt N)
    (hpoly : ∀ p : Nat.Primes, primePolynomial (curve m) p = A.poly p)
    (p : Nat.Primes) (hd : p.val ∣ rawSize m) : N.factorization p.val = 1 := by
  have hc := (rawSemistable_iff m).mp hs p.val p.property hd
  obtain ⟨a,ha⟩ := primePolynomial_linear p hd hc
  have hng : ¬ A.good p := by
    intro hg
    have he := hpoly p
    rw [ha, Atlas.poly, Atlas.det, ite_eq_left hg] at he
    have h₁ := congrArg (Polynomial.eval (1 : ℤ)) he
    have h₂ := congrArg (Polynomial.eval (-1 : ℤ)) he
    simp at h₁ h₂
    have hp := p.property.pos
    omega
  have ht : A.trace p ≠ 0 := by
    intro hz
    apply primePolynomial_ne_one_of_c₄ p hc
    simp [hpoly, Atlas.poly, Atlas.det, hng, hz]
  exact (hA.bad p hng).mp ht

theorem level_eq_rawRadical (hs : rawSemistable m = true)
    (hA : A.StrongAt N)
    (hpoly : ∀ p : Nat.Primes, primePolynomial (curve m) p = A.poly p) :
    N = rawRadical m := by
  have h1 := exponent_one_of_rawSemistable hs hA hpoly
  have hp : N.primeFactors = (rawSize m).primeFactors := by
    ext p
    rw [Nat.mem_primeFactors_of_ne_zero hA.pos.ne',
      Nat.mem_primeFactors_of_ne_zero (rawSize_pos m).ne']
    refine and_congr_right fun hprime => ?_
    refine ⟨(profile_of_strongAt hA hpoly).dvd_rawSize ⟨p,hprime⟩, fun hd => ?_⟩
    exact (hprime.dvd_iff_one_le_factorization hA.pos.ne').mpr (h1 ⟨p,hprime⟩ hd).ge
  have he := Nat.prod_factorization_pow_eq_self hA.pos.ne'
  rw [Finsupp.prod, Nat.support_factorization, hp] at he
  rw [rawRadical_eq, ← he]
  refine Finset.prod_congr rfl fun p h => ?_
  obtain ⟨hpp, hd, _⟩ := Nat.mem_primeFactors.mp h
  have he' : N.factorization p = 1 := h1 ⟨p,hpp⟩ hd
  rw [he', pow_one]

end EffectiveBSD.GoodEuler
