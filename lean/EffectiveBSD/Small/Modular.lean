/-
Copyright (c) 2026 MINGZE GAO. Released under the Apache 2.0 license.
-/
import EffectiveBSD.Small.Decay
import OAI.NumberTheory.RankCircuits.XL.Classic.Cadence
import OAI.NumberTheory.RankCircuits.Arithmetic
import OAI.NumberTheory.RankCircuits.XL.North.Prime

/-!
# Fourier estimates for a curve with modular data

The transform on the imaginary axis and all-prime Euler factors of the atlas
are the ones in Family 386. The estimate is allowed to depend on an upper
bound for its level. Neither the level nor the sign is used in the sum.
-/

namespace EffectiveBSD.Small
open OAI.NumberTheory.RankCircuits
open XL.Classic XL.Classic.Cadence
open CongruenceSubgroup UpperHalfPlane
open OAI.NumberTheory.Transcendence.MixedTate.Modular (fricke)
open scoped Real XL

noncomputable section

theorem quadratic_tune (A : Atlas) : Quadratic A.tune := by
  intro n
  rw [Atlas.tune, Complex.norm_intCast]
  exact_mod_cast A.coeff_growth n

theorem tune_hasSum (A : Atlas) {E : WeierstrassCurve ℚ}
    (hpoly : ∀ q : Nat.Primes,
      (E.baseChange (Padic q.val)).localPolynomial (PadicInt q.val) = A.poly q)
    {L : ℂ → ℂ} (hL : HW.IsLFunction E L) {s : ℂ} (hs : 3/2 < s.re) :
    LSeriesHasSum A.tune s (L s) := by
  have h := hL.2 s hs
  unfold HW.localFactor at h
  simp_rw [hpoly] at h
  rw [h.unique (A.euler hs)]
  exact (A.tune_summable hs).hasSum

private theorem score_eq {g : ℍ → ℂ} {a : ℕ → ℂ} (hg : Score g a)
    {d x : ℝ} (hd : 0 < d) (hx : 0 < x) :
    series a (x/d) = g (ray d x) := by
  have h := score_ray hg (show 0 < 2 * π * (x / d) by positivity)
  have hr : ray (2 * π) (2 * π * (x/d)) = ray d x := by
    unfold ray
    rw [mul_div_cancel_left₀ _ (show 2 * π ≠ 0 by positivity)]
  rw [hr] at h
  unfold series
  suffices h' : HasSum (term a (x / d)) (g (ray d x)) from h'.tsum_eq
  refine h.congr_fun (fun n => ?_)
  unfold term
  rw [show -(n : ℝ) * (2 * π * (x / d)) = -(2 * π * n) * (x / d) by ring]

theorem small_tune {N : ℕ} {A : Atlas} (hA : A.StrongAt N) :
    SmallAtZero A.tune (144 * (N : ℝ)^3) := by
  let : NeZero N := ⟨hA.pos.ne'⟩
  have hn := hA.pos
  have hd : 0 < √N := by positivity
  obtain ⟨f, hs, he⟩ := hA.cusp
  change Score f A.tune at hs
  obtain ⟨w, hw, he'⟩ : ∃ w : ℂ, ‖w‖ = 1 ∧ fricke N f = -w • (f : ℍ → ℂ) := by
    rcases he with he | he
    · exact ⟨-1, by simp, by simpa using he⟩
    · exact ⟨1, by simp, by simpa using he⟩
  apply small_of_transform (quadratic_tune A) hn
  intro t ht
  have hx : 0 < √N * t := by positivity
  have hy := ray_invert he' _ hx
  have hx2 : (√N * t) ^ 2 = N * t ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (by positivity)]
  have hx3 : 1 / (√N * t) / √N = 1 / (N * t) := by
    have hdt : √N * t * √N = N * t := by
      calc
        _ = (√N)^2 * t := by ring
        _ = _ := by rw [Real.sq_sqrt (by positivity)]
    rw [← hdt]
    field_simp
  rw [← score_eq hs hd (one_div_pos.mpr hx), ← score_eq hs hd hx, hx3,
    mul_div_cancel_left₀ _ hd.ne', Real.rpow_two, hx2] at hy
  rw [hy, smul_eq_mul, norm_mul, norm_mul, hw, one_mul, Complex.norm_real,
    Real.norm_eq_abs, abs_of_nonneg (by positivity)]

theorem small_tune_le {N U : ℕ} {A : Atlas} (hA : A.StrongAt N) (hu : N ≤ U) :
    SmallAtZero A.tune (144 * (U : ℝ)^3) := by
  intro t ht
  exact (small_tune hA t ht).trans (by gcongr)

end

end EffectiveBSD.Small
