/-
Copyright (c) 2026 MINGZE GAO. Released under the Apache 2.0 license.
-/
import EffectiveBSD.Small.Modular
import OAI.NumberTheory.RankCircuits.XL.Modularity
import EffectiveBSD.Kummer.RationalRank
import EffectiveBSD.Mellin.GoodEuler
import EffectiveBSD.GoodEuler.GrowthCost
import EffectiveBSD.B3.Search

/-!
# A rank algorithm using incomplete moments

A single level bound suffices for a whole family. This file passes the
computed coefficients through the Fourier bound, Mellin identity and
logarithmic quadrature, then combines nonvanishing with finite point tests.
-/

namespace EffectiveBSD.Small
open OAI.NumberTheory OAI.NumberTheory.RankCircuits
open XL.Classic RationalPoints GoodEuler Kummer
open scoped XL

/-- Modularity with a bound on the level. Only the bound needs to be computed. -/
def ModularAtMost (m : Model) (u : ℕ) : Prop :=
  ∃ A : Atlas, ∃ N : ℕ, A.StrongAt N ∧ N ≤ u ∧
    ∀ q : Nat.Primes,
      ((curve m).baseChange (Padic q.val)).localPolynomial (PadicInt q.val) = A.poly q

theorem incomplete_estimate {m : Model} [(curve m).IsElliptic] {u : ℕ}
    (hm : ModularAtMost m u) (t : ℝ) (ht : 0 < t) (ht' : t ≤ 1) :
    ‖Mellin.series (complexCoeff m) t‖ ≤ (growthCost m u : ℝ) * t := by
  obtain ⟨A, N, hA, hu, hp⟩ := hm
  have ha : A.Strong := ⟨N, hA⟩
  obtain ⟨L, Λ, hL⟩ := ha.complete _ hp
  exact incomplete_small m hL.1 hu A.tune_zero
    (fun _ hs => tune_hasSum A hp hL.1 hs)
    (fun _ ht => summable (quadratic_tune A) ht)
    (small_tune hA) t ht ht'

variable {α : Type} [Primcodable α] {F : α → Model} {U : α → ℕ}

theorem approx_coeff (hf : Computable F) :
    A3.Approx (fun x : α × ℕ => complexCoeff (F x.1) x.2) := by
  have hc : Computable₂ fun x => goodCoeff (F x) := computable_goodCoeff.comp (hf.comp .fst) .snd
  refine (B3.approx_signed hc).of_eq ?_
  intro x
  change (ZCode.val (goodCoeff (F x.1) x.2) : ℂ) = _
  rw [goodCoeff_spec, complexCoeff]

theorem approx_incomplete_moments
    (hf : Computable F) (he : ∀ x, (curve (F x)).IsElliptic) (hu : Computable U)
    (hm : ∀ x, ModularAtMost (F x) (U x)) :
    A3.Approx (fun z : α × ℕ => Mellin.moment (complexCoeff (F z.1)) z.2) := by
  have hC : Computable (fun x => growthCost (F x) (U x)) :=
    prim_growthCost.to_comp.comp hf hu
  let _ : ∀ x, (curve (F x)).IsElliptic := he
  exact B3.approx_moments (a := fun x => complexCoeff (F x)) (C := 2)
    (approx_coeff hf) (fun x => complexCoeff_zero _) (fun x => complexCoeff_bound _)
    hC (fun x => incomplete_estimate (hm x))

theorem computable_rank_family (bsd : BSD.MainStatement)
    (hf : Computable F) (he : ∀ x, (curve (F x)).IsElliptic) (hu : Computable U)
    (hm : ∀ x, ModularAtMost (F x) (U x)) :
    Computable fun x => Module.finrank ℤ (curve (F x)).toAffine.Point := by
  obtain ⟨V, hV, hv⟩ := B3.order_test (F := fun x => Mellin.moment (complexCoeff (F x)))
    (approx_incomplete_moments hf he hu hm)
  let _ : ∀ x, (curve (F x)).IsElliptic := he
  let _ : ∀ x, Module.Finite ℤ (Points (F x)) := fun x => affine_fg_of_bsd bsd _ (he x)
  have hd : Computable₂ fun x => D (F x) := computable_D.comp (hf.comp .fst) .snd
  refine computable_affine_rank_of_isLeast (fun x => curve (F x))
    (fun x => points (F x)) (fun x => points_surjective (F x))
    (computable_twoCard.comp hf) _ hd (fun x => D_iff (F x)) V hV ?_
  intro x
  rw [hv x]
  exact Mellin.rank_isLeast_good_moment (F x) (incomplete_estimate (hm x)) bsd

/-- The only inputs are the rank theorem and the existence of modular
data at a level no greater than the absolute integral discriminant. -/
theorem computable_code_rank_of_bounded_modularity (bsd : BSD.MainStatement)
    (hm : ∀ m, (curve m).IsElliptic → ModularAtMost m (rawSize m)) :
    Computable codeRank :=
  computable_rank_family bsd prim_repair.to_comp repair_isElliptic
    (prim_rawSize.to_comp.comp prim_repair.to_comp) (fun m => hm _ (repair_isElliptic m))

end EffectiveBSD.Small
