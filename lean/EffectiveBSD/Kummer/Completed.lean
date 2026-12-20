/-
Copyright (c) 2026 MINGZE GAO. Released under the Apache 2.0 license.
-/
import EffectiveBSD.Kummer.AnalyticSearch
import EffectiveBSD.Kummer.AffineGeneration
import EffectiveBSD.Kummer.DyadicInterval
import Mathlib.Analysis.SpecialFunctions.Gamma.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Completed derivatives and rational interval certificates

Multiplication by a factor analytic and nonzero at one preserves the
first nonzero derivative order. Individual higher derivatives can change.
-/

namespace EffectiveBSD.Kummer

open OAI.NumberTheory

noncomputable def completionFactor (c : ℂ) (s : ℂ) : ℂ := c ^ (-s) * Complex.Gamma s

noncomputable def completed (c : ℂ) (L : ℂ → ℂ) : ℂ → ℂ := completionFactor c * L

theorem completionFactor_at_one {c : ℂ} (hc : c ≠ 0) :
    AnalyticAt ℂ (completionFactor c) 1 ∧ completionFactor c 1 ≠ 0 := by
  have hp : Differentiable ℂ (fun s : ℂ => c ^ (-s)) := by
    intro s
    exact differentiableAt_id.neg.const_cpow (Or.inl hc)
  have hg : AnalyticAt ℂ Complex.Gamma 1 := by
    have ho : IsOpen {s : ℂ | 0 < s.re} := isOpen_lt continuous_const Complex.continuous_re
    refine DifferentiableOn.analyticAt (s := {s : ℂ | 0 < s.re}) ?_ (ho.mem_nhds (by simp))
    intro s hs
    refine (Complex.differentiableAt_Gamma s ?_).differentiableWithinAt
    rintro n rfl
    change 0 < (-(n : ℂ)).re at hs
    rw [Complex.neg_re, Complex.natCast_re] at hs
    exact not_lt_of_ge (neg_nonpos.mpr (Nat.cast_nonneg n)) hs
  refine ⟨(hp.analyticAt 1).mul hg, ?_⟩
  simp [completionFactor, Complex.cpow_def_of_ne_zero hc, Complex.Gamma_one, Complex.exp_ne_zero]

theorem rank_isLeast_completed_derivative (bsd : BSD.MainStatement)
    (E : WeierstrassCurve ℚ) (hE : E.IsElliptic)
    (L : ℂ → ℂ) (hL : EllipticRank.IsLFunction E L) {c : ℂ} (hc : c ≠ 0) :
    IsLeast {a : ℕ | iteratedDeriv a (completed c L) 1 ≠ 0}
      (Module.finrank ℤ E.toAffine.Point) := by
  obtain ⟨hf, hf1⟩ := completionFactor_at_one hc
  have ha := hL.1.analyticAt 1
  have ho : analyticOrderAt (completed c L) 1 = (Module.finrank ℤ E.toAffine.Point : ℕ∞) := by
    rw [completed, analyticOrderAt_mul hf ha, hf.analyticOrderAt_eq_zero.mpr hf1, zero_add,
      order_eq_affine_rank bsd E hE L hL]
  have h := (analyticOrderAt_eq_nat_iff_iteratedDeriv_eq_zero (hf.mul ha)).mp ho
  exact ⟨h.2, fun a he => Nat.le_of_not_lt (fun hlt => he (h.1 a hlt))⟩

/-- The argument needs certified numerical intervals for some nonzero
completion scale. Only existence of the scale is required.
The usual scale is 2π divided by the square root of
the conductor. -/
theorem computable_affine_rank_of_windows {α : Type} [Primcodable α]
    (bsd : BSD.MainStatement) (E : α → WeierstrassCurve ℚ) (hE : ∀ x, (E x).IsElliptic)
    (points : ∀ x, ℕ → (E x).toAffine.Point) (hpoints : ∀ x, Function.Surjective (points x))
    (ht : Computable fun x => Nat.card (killed (E x).toAffine.Point 2))
    (D : α → ℕ × ℕ → Bool) (hD : Computable₂ D)
    (hd : ∀ x i j, D x (i,j) = true ↔
      ∃ y : (E x).toAffine.Point, (2 : ℕ) • y = points x i - points x j)
    (v : α → ℕ × ℕ → Window) (hv : Computable₂ v)
    (h : ∀ x L, EllipticRank.IsLFunction (E x) L → ∃ c : ℂ, c ≠ 0 ∧ ∀ a : ℕ,
      Encloses (iteratedDeriv a (completed c L) 1) (fun i => v x (a,i))) :
    Computable fun x => Module.finrank ℤ (E x).toAffine.Point := by
  let _ : ∀ x, Module.Finite ℤ (E x).toAffine.Point :=
    fun x => affine_fg_of_bsd bsd (E x) (hE x)
  apply computable_affine_rank_of_isLeast E points hpoints ht D hD hd
    (fun x ai => excludes (v x ai)) (primrec_excludes.to_comp.comp hv)
  intro x
  obtain ⟨L, hL, _⟩ := (bsd _ (hE x)).1
  obtain ⟨c, hc, h'⟩ := h x L hL
  have hmin := rank_isLeast_completed_derivative bsd (E x) (hE x) L hL hc
  exact ⟨(excludes_eventually_iff (h' _)).mpr hmin.1, fun a ha =>
    hmin.2 ((excludes_eventually_iff (h' a)).mp ha)⟩

end EffectiveBSD.Kummer
