/-
Copyright (c) 2026 MINGZE GAO. Released under the Apache 2.0 license.
-/
import EffectiveBSD.Kummer.AnalyticSearch
import Mathlib.Tactic.Linarith

/-!
# Certifying nonvanishing from rational approximations

The code at index i is one nonnegative integer. Dividing by i + 1
gives an approximation of the norm with absolute error at most 1/(i+1).
The acceptance test uses only a comparison with one.
-/

namespace EffectiveBSD.Kummer

open OAI.NumberTheory

def NormEstimates (z : ℂ) (v : ℕ → ℕ) : Prop :=
  ∀ i : ℕ, |((i : ℝ) + 1) * ‖z‖ - v i| ≤ 1

def detects (m : ℕ) : Bool := decide (1 < m)

theorem primrec_detects : Primrec detects :=
  (Primrec.nat_lt.comp (.const 1) .id).decide

/-- The search for a positive lower bound halts exactly away from zero.
There is no algorithmic equality test on complex numbers in the statement. -/
theorem detects_iff {z : ℂ} {v : ℕ → ℕ} (hv : NormEstimates z v) :
    (∃ i, detects (v i) = true) ↔ z ≠ 0 := by
  simp only [detects, decide_eq_true_eq]
  constructor
  · rintro ⟨i, hi⟩ rfl
    have h : (v i : ℝ) ≤ 1 := by
      simpa only [norm_zero, mul_zero, zero_sub, abs_neg, Nat.abs_cast] using hv i
    exact (not_le.mpr hi) (by exact_mod_cast h)
  · intro hz
    obtain ⟨i, hi⟩ := exists_nat_gt (2 / ‖z‖)
    have h := (div_lt_iff₀ (norm_pos_iff.mpr hz)).mp hi
    have bound := (abs_le.mp (hv i)).2
    have h' : (1 : ℝ) < v i := by linarith [norm_nonneg z]
    exact ⟨i, by exact_mod_cast h'⟩

/-- An analytic reduction with a numerical error contract. The actual
algorithm still has to supply uniform estimates for all derivatives. -/
theorem computable_affine_rank_of_estimates {α : Type} [Primcodable α]
    (bsd : BSD.MainStatement) (E : α → WeierstrassCurve ℚ)
    (hE : ∀ x, (E x).IsElliptic) [∀ x, Module.Finite ℤ (E x).toAffine.Point]
    (points : ∀ x, ℕ → (E x).toAffine.Point) (hpoints : ∀ x, Function.Surjective (points x))
    (ht : Computable fun x => Nat.card (killed (E x).toAffine.Point 2))
    (D : α → ℕ × ℕ → Bool) (hD : Computable₂ D)
    (hd : ∀ x i j, D x (i,j) = true ↔
      ∃ y : (E x).toAffine.Point, (2 : ℕ) • y = points x i - points x j)
    (V : α → ℕ × ℕ → ℕ) (hV : Computable₂ V)
    (hv : ∀ x L, EllipticRank.IsLFunction (E x) L → ∀ a,
      NormEstimates (iteratedDeriv a L 1) (fun i => V x (a,i))) :
    Computable fun x => Module.finrank ℤ (E x).toAffine.Point := by
  choose L hL using fun x => (bsd _ (hE x)).1.exists
  exact computable_affine_rank_of_tests bsd E hE L hL points hpoints ht D hD hd
    (fun x ai => detects (V x ai)) (primrec_detects.to_comp.comp hV)
    (fun x a => detects_iff (hv x (L x) (hL x) a))

end EffectiveBSD.Kummer
