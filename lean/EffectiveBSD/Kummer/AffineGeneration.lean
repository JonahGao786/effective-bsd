/-
Copyright (c) 2026 MINGZE GAO. Released under the Apache 2.0 license.
-/
module

public import EffectiveBSD.Kummer.RankBound
public import OAI.NumberTheory.BSD.Statement
public import Mathlib.NumberTheory.Height.EllipticCurve
public import Mathlib.NumberTheory.Height.NumberField

/-!
# Finite generation from the cardinal rank in the upstream statement

The finite-rank bound gives the weak Mordell–Weil input by the finite
list argument. Height descent is then available directly in Mathlib.
No identification with the scheme-theoretic point group is required.
-/

@[expose] public section

namespace EffectiveBSD.Kummer

open OAI.NumberTheory

theorem affine_fg_of_rank_le {K : Type} [Field K] [NumberField K] [DecidableEq K]
    (E : WeierstrassCurve K) (hE : E.IsElliptic) {r : ℕ}
    (hr : Module.rank ℤ E.toAffine.Point ≤ (r : Cardinal)) :
    Module.Finite ℤ E.toAffine.Point := by
  let _ : E.toAffine.IsElliptic := hE
  let _ := WeierstrassCurve.Affine.finite_torsion (W := E.toAffine)
  let f : killed E.toAffine.Point 2 → AddCommGroup.torsion E.toAffine.Point :=
    fun x => ⟨x.val, isOfFinAddOrder_iff_nsmul_eq_zero.mpr ⟨2, Nat.two_pos, x.property⟩⟩
  let _ : Finite (killed E.toAffine.Point 2) :=
    Finite.of_injective f (fun _ _ h => Subtype.ext
      (congrArg (fun z : AddCommGroup.torsion E.toAffine.Point => z.val) h))
  have hi : (multiples E.toAffine.Point 2).FiniteIndex :=
    AddSubgroup.finiteIndex_iff_finite_quotient.mpr
      (finite_quotient_of_rank_le E.toAffine.Point hr Nat.two_pos)
  obtain ⟨C, hC⟩ := WeierstrassCurve.Affine.approx_parallelogram_law E.toAffine
  apply Module.Finite.iff_addGroup_fg.mpr
  exact AddCommGroup.fg_of_descent' (h := WeierstrassCurve.Affine.Point.naiveHeight)
    hi (fun P => by rw [P.naiveHeight_eq_logHeight]; exact Height.logHeight_nonneg P.xRep) hC

/-- Only the upper half of the elliptic rank theorem is needed here. -/
theorem affine_fg_of_upper (upper : EllipticRank.Upper) (E : WeierstrassCurve ℚ)
    (hE : E.IsElliptic) : Module.Finite ℤ E.toAffine.Point := by
  obtain ⟨L, hL, _⟩ := (upper E hE).1
  obtain ⟨_, _, hr⟩ := ((upper E hE).2 L hL).2
  exact affine_fg_of_rank_le E hE hr

/-- The direct BSD interface for the analytic certificate search. -/
theorem affine_fg_of_bsd (bsd : BSD.MainStatement) (E : WeierstrassCurve ℚ)
    (hE : E.IsElliptic) : Module.Finite ℤ E.toAffine.Point := by
  obtain ⟨L, hL, _⟩ := (bsd E hE).1
  obtain ⟨_, _, hr⟩ := (bsd E hE).2 L hL
  exact affine_fg_of_rank_le E hE hr.le

end EffectiveBSD.Kummer
