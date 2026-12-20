/-
Copyright (c) 2026 MINGZE GAO. Released under the Apache 2.0 license.
-/
import EffectiveBSD.RationalPoints.FiberSearch
import EffectiveBSD.RationalPoints.TwoCard

import EffectiveBSD.Kummer.Completed
import EffectiveBSD.Kummer.Connect
import EffectiveBSD.Kummer.Enclosure

/-!
# The two rank computations on rational Weierstrass codes

The analytic result takes a certified derivative interval algorithm and
the pinned BSD proposition. The alternative algebraic result takes the
scheme comparison, Selmer counts and two geometric propositions.
-/

namespace EffectiveBSD.Kummer

open OAI.NumberTheory RationalPoints

/-- Total extension to every code. Only singular input codes are repaired. -/
noncomputable def codeRank (c : Model) : ℕ := Module.finrank ℤ (Points (repair c))

theorem codeRank_of_valid (c : Model) (hc : (curve c).IsElliptic) :
    codeRank c = Module.finrank ℤ (curve c).toAffine.Point := by
  rw [codeRank, repair_of_valid hc]

theorem codeRank_ofCurve (E : WeierstrassCurve ℚ) (hE : E.IsElliptic) :
    codeRank (ofCurve E) = Module.finrank ℤ E.toAffine.Point := by
  rw [codeRank_of_valid _ (by simpa only [curve_ofCurve] using hE), curve_ofCurve]

theorem computable_code_classes :
    Computable₂ fun c j => initialClasses (Points c) (points c) 2 j :=
  computable_initialClasses (G := Points) points 2 computable_D D_iff

private theorem computable_repaired_D :
    Computable₂ fun c => D (repair c) :=
  computable_D.comp (prim_repair.to_comp.comp .fst) .snd

/-- Conditional reduction using uncompleted derivatives. -/
theorem computable_code_rank_of_estimates (bsd : BSD.MainStatement)
    (v : Model → ℕ × ℕ → ℕ) (hv : Computable₂ v)
    (h : ∀ c L, EllipticRank.IsLFunction (curve (repair c)) L → ∀ a,
      NormEstimates (iteratedDeriv a L 1) (fun i => v c (a,i))) :
    Computable codeRank := by
  let _ : ∀ c, Module.Finite ℤ (Points (repair c)) :=
    fun c => affine_fg_of_bsd bsd _ (repair_isElliptic c)
  exact computable_affine_rank_of_estimates bsd (fun c => curve (repair c)) repair_isElliptic
    (fun c => points (repair c)) (fun c => points_surjective (repair c))
    (computable_twoCard.comp prim_repair.to_comp) _ computable_repaired_D
    (fun c => D_iff (repair c)) v hv h

/-- The interval input is for the completed L-function at a scale fixed
for the curve. No other analytic, point or torsion routine is assumed. -/
theorem computable_code_rank_of_windows (bsd : BSD.MainStatement)
    (v : Model → ℕ × ℕ → Window) (hv : Computable₂ v)
    (h : ∀ c L, EllipticRank.IsLFunction (curve (repair c)) L →
       ∃ d : ℂ, d ≠ 0 ∧ ∀ a : ℕ,
         Encloses (iteratedDeriv a (completed d L) 1) (fun i => v c (a,i))) :
    Computable codeRank :=
  computable_affine_rank_of_windows bsd (fun c => curve (repair c)) repair_isElliptic
    (fun c => points (repair c)) (fun c => points_surjective (repair c))
    (computable_twoCard.comp prim_repair.to_comp) _ computable_repaired_D
    (fun c => D_iff (repair c)) v hv h

/-- The geometric comparison is purely mathematical. The only additional
computability assumption concerns the Selmer orders. -/
theorem computable_code_rank_of_selmer (F : Model → SAV.AbVar ℚ)
    (comparison : ∀ c, Nonempty (Points (repair c) ≃+ (F c).Point ℚ))
    (mw : SAV.MW) (sha : SAV.ShaFinite)
    (hs : Computable₂ fun c j => Nat.card ((F c).Sel ℚ (2 ^ j))) :
    Computable codeRank :=
  computable_affine_rank_of_selmer ℚ (fun c => curve (repair c)) F comparison mw sha
    (fun c => points (repair c)) (fun c => points_surjective (repair c))
    (computable_twoCard.comp prim_repair.to_comp) _ computable_repaired_D
    (fun c => D_iff (repair c)) hs

end EffectiveBSD.Kummer
