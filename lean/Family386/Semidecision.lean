/-
Copyright (c) 2026 MINGZE GAO. Released under the Apache 2.0 license.
-/
import EffectiveBSD.Witness
import Family386.Residue

/-!
# An analytic semidecision sufficient for the full triangle problem

Only the three residue classes with positive sign require an exclusion test.
The index i can encode a truncation bound and a rational precision bound.
-/

namespace EffectiveBSD
open OAI.NumberTheory

def CentralExclusion (test : ℕ → ℕ → Bool) : Prop :=
  ∀ d : ℕ, 0 < d → Squarefree d →
    (d % 8 = 1 ∨ d % 8 = 2 ∨ d % 8 = 3) →
    ∀ L, EllipticRank.IsLFunction (congruentCurve d) L →
      ((∃ i, test d i = true) ↔ L 1 ≠ 0)

def analyticNegative (test : ℕ → ℕ → Bool) (n i : ℕ) : Bool :=
  if n = 0 then true
  else if squarefreePart n % 8 < 4 then test (squarefreePart n) i else false

theorem computable_analyticNegative {test : ℕ → ℕ → Bool} (hc : Computable₂ test) :
    Computable₂ (analyticNegative test) := by
  have hd : Primrec (fun x : ℕ × ℕ => squarefreePart x.1) :=
    primrec_squarefreePart.comp .fst
  have hz : Primrec (fun x : ℕ × ℕ => decide (x.1 = 0)) :=
    (Primrec.eq.comp .fst (.const 0)).decide
  have hg : Primrec (fun x : ℕ × ℕ => decide (squarefreePart x.1 % 8 < 4)) :=
    (Primrec.nat_lt.comp (Primrec.nat_mod.comp hd (.const 8)) (.const 4)).decide
  refine (Computable.cond hz.to_comp (.const true) (Computable.cond hg.to_comp
    (hc.comp hd.to_comp .snd) (.const false))).of_eq ?_
  intro x
  simp [analyticNegative]

theorem analyticNegative_iff (bsd : BSD.MainStatement) {test : ℕ → ℕ → Bool}
    (ht : CentralExclusion test) (n : ℕ) :
    (∃ i, analyticNegative test n i = true) ↔ ¬ CongruentNumber n := by
  by_cases hn : n = 0
  · subst n
    simp [analyticNegative, not_congruent_zero]
  have h := Nat.pos_of_ne_zero hn
  have hd := squarefreePart_pos h
  have hsq := squarefree_squarefreePart h
  have h4 : ¬4 ∣ squarefreePart n := by
    intro h'
    have hu := Nat.isUnit_iff.mp (hsq 2 h')
    omega
  rw [congruent_iff_squarefreePart]
  by_cases hg : squarefreePart n % 8 < 4
  · obtain ⟨L, hL, _⟩ := (bsd _ (congruentCurve_isElliptic hd)).1
    rw [congruent_iff_central bsd hd hL]
    simp only [analyticNegative, hn, hg, ↓reduceIte]
    exact ht _ hd hsq (by omega) L hL
  · have hy : CongruentNumber (squarefreePart n) := congruent_of_mod8_of_bsd bsd (by omega)
    simp [analyticNegative, hn, hg, hy]

theorem analyticNegative_spec (bsd : BSD.MainStatement) {test : ℕ → ℕ → Bool}
    (ht : CentralExclusion test) : ExcludesTriangle (analyticNegative test) :=
  ⟨fun n i h => (analyticNegative_iff bsd ht n).mp ⟨i, h⟩,
   fun n => (analyticNegative_iff bsd ht n).mpr⟩

theorem computable_congruent_of_centralExclusion (bsd : BSD.MainStatement)
    {test : ℕ → ℕ → Bool} (hc : Computable₂ test) (ht : CentralExclusion test) :
    ComputablePred CongruentNumber :=
  computable_congruent_of_negative (analyticNegative_spec bsd ht)
    (computable_analyticNegative hc)

end EffectiveBSD
