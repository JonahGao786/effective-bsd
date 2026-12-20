/-
Adapted for Lean 4.34.1 from Deicyde/diophantine-z-q at
498e451f0c602c018d511593813d702197048412, Apache-2.0, see LICENSE.
ZInQKernel sources: Contrib/HeckeFE/Basic.
Modified imports and scope. Only declarations for the CM L-series are included.
-/
import A1.Theta

open Complex Real Set Filter Asymptotics HurwitzZeta

namespace ZInQ.Contrib.HeckeFE
/-! ### The dual kernel as a lattice sum, and its Mellin transform -/

theorem norm_cexp_two_pi_I (x : ℝ) : ‖cexp (2 * π * I * x)‖ = 1 := by
  rw [Complex.norm_exp]; simp

/-- `e(a ν₁ + b ν₂)`. -/
noncomputable def ech (a b : ℝ) (p : ℤ × ℤ) : ℂ := cexp (2 * π * I * (a * p.1 + b * p.2))

theorem norm_ech (a b : ℝ) (p : ℤ × ℤ) : ‖ech a b p‖ = 1 := by
  have := norm_cexp_two_pi_I (a * p.1 + b * p.2)
  simpa [ech] using this

theorem hasSum_gaussThetaDual (a b : ℝ) {t : ℝ} (ht : 0 < t) :
    HasSum (fun p : ℤ × ℤ => -I * gz 0 0 p * ech a b p * rexp (-π * gq 0 0 p * t))
      (gaussThetaDual a b t) := by
  set fs : ℝ → ℤ → ℂ := fun c n => -I * n * cexp (2 * π * I * c * n) * rexp (-π * n ^ 2 * t)
  set fc : ℝ → ℤ → ℂ := fun c n => cexp (2 * π * I * c * n) * rexp (-π * n ^ 2 * t)
  have hs : ∀ c : ℝ, HasSum (fs c) (sinKernel c t) := fun c => hasSum_int_sinKernel c ht
  have hc : ∀ c : ℝ, HasSum (fc c) (cosKernel c t) := fun c => hasSum_int_cosKernel c ht
  have hsn : ∀ c : ℝ, Summable fun n => ‖fs c n‖ := fun c => by
    have h0 := (hasSum_int_oddKernel 0 ht).summable
    refine (summable_abs_iff.mpr h0).congr fun n => ?_
    have h1 := norm_cexp_two_pi_I (c * n)
    simp only [fs, norm_mul, norm_neg, norm_I, one_mul, Complex.norm_intCast, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos (exp_pos _), add_zero]
    rw [show (2 * π * I * c * n : ℂ) = 2 * π * I * ((c * n : ℝ) : ℂ) by push_cast; ring, h1,
      mul_one, abs_mul, abs_of_pos (exp_pos _)]
  have hcn : ∀ c : ℝ, Summable fun n => ‖fc c n‖ := fun c => by
    have h0 := (hasSum_int_evenKernel 0 ht).summable
    refine (summable_abs_iff.mpr h0).congr fun n => ?_
    have h1 := norm_cexp_two_pi_I (c * n)
    simp only [fc, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (exp_pos _), add_zero]
    rw [show (2 * π * I * c * n : ℂ) = 2 * π * I * ((c * n : ℝ) : ℂ) by push_cast; ring, h1,
      one_mul]
  have P1 : HasSum (fun p : ℤ × ℤ => fs a p.1 * fc b p.2) (sinKernel a t * cosKernel b t) := by
    have := (hs a).mul (hc b) (summable_mul_of_summable_norm (hsn a) (hcn b))
    exact_mod_cast this
  have P2 : HasSum (fun p : ℤ × ℤ => fc a p.1 * fs b p.2) (cosKernel a t * sinKernel b t) := by
    have := (hc a).mul (hs b) (summable_mul_of_summable_norm (hcn a) (hsn b))
    exact_mod_cast this
  have P := P1.add (P2.mul_left I)
  have hval : gaussThetaDual a b t = (sinKernel a t * cosKernel b t : ℂ) +
      I * (cosKernel a t * sinKernel b t : ℂ) := rfl
  rw [hval]
  convert P using 1
  funext p
  have h1 : rexp (-π * gq 0 0 p * t) =
      rexp (-π * (p.1 : ℝ) ^ 2 * t) * rexp (-π * (p.2 : ℝ) ^ 2 * t) := by
    rw [← Real.exp_add]; simp only [gq, add_zero]; ring_nf
  have h2 : ech a b p = cexp (2 * π * I * a * p.1) * cexp (2 * π * I * b * p.2) := by
    rw [ech, ← Complex.exp_add]; ring_nf
  simp only [gz, fs, fc, h1, h2]
  push_cast
  ring

/-- **Mellin transform of the dual kernel** as a lattice Dirichlet series, `Re s > 3/2`. -/
theorem hasSum_gaussLambdaDual (a b : ℝ) {s : ℂ} (hs : 3 / 2 < s.re) :
    HasSum (fun p : ℤ × ℤ => π ^ (-s) * Gamma s * (-I * gz 0 0 p * ech a b p) /
      (gq 0 0 p : ℂ) ^ s) (gaussLambdaDual a b s) := by
  refine hasSum_mellin_pi_mul (fun p => ?_) (by linarith)
    (fun t ht => hasSum_gaussThetaDual a b ht) ?_
  · by_cases h : gz 0 0 p = 0
    · left; rw [h]; ring
    · right; rw [gq_eq_norm_sq]; positivity
  · refine (summable_norm_gz_rpow 0 0 (r := 1 - 2 * s.re) (by linarith)).congr fun p => ?_
    rw [gq_eq_norm_sq, norm_mul, norm_mul, norm_neg, norm_I, one_mul, norm_ech, mul_one]
    rcases eq_or_ne ‖gz 0 0 p‖ 0 with h | h
    · rw [h, Real.zero_rpow (by linarith), zero_div]
    · rw [← Real.rpow_natCast, ← Real.rpow_mul (norm_nonneg _), div_eq_mul_inv,
        ← Real.rpow_neg (norm_nonneg _), ← Real.rpow_one_add' (norm_nonneg _)]
      · push_cast; ring_nf
      · push_cast; linarith

/-! ### The functional equation of periodic twists, given a Fourier relation -/

/-- The finite Fourier transform `ĉ(ν) = Σ_{j ∈ (ℤ/M)²} c(j) e((j₁ν₁ + j₂ν₂)/M)`. -/
noncomputable def fourierHat (M : ℕ) (c : ZMod M × ZMod M → ℂ) (p : ℤ × ℤ) : ℂ :=
  ∑ j : Fin M × Fin M, c (((j.1 : ℤ) : ZMod M), ((j.2 : ℤ) : ZMod M)) *
    ech (((j.1 : ℕ) : ℝ) / (M : ℝ)) (((j.2 : ℕ) : ℝ) / (M : ℝ)) p

/-- The completed twisted L-function `Λ_c = Σ_j c(j) Λ_{j/M}` (entire). -/
noncomputable def lambdaC (M : ℕ) (c : ZMod M × ZMod M → ℂ) (s : ℂ) : ℂ :=
  ∑ j : Fin M × Fin M, c (((j.1 : ℤ) : ZMod M), ((j.2 : ℤ) : ZMod M)) *
    gaussLambda (((j.1 : ℕ) : ℝ) / (M : ℝ)) (((j.2 : ℕ) : ℝ) / (M : ℝ)) s

theorem differentiable_lambdaC (M : ℕ) (c : ZMod M × ZMod M → ℂ) :
    Differentiable ℂ (lambdaC M c) :=
  Differentiable.fun_sum fun _ _ => (differentiable_gaussLambda _ _).const_mul _

/-- `Λ_c(s) = M^{2s−1} π^{−s} Γ(s) T_c(s)`, in the form `π^{−s}Γ(s)T_c(s) = M (M²)^{−s} Λ_c(s)`. -/
theorem lambdaC_eq (M : ℕ) [NeZero M] (c : ZMod M × ZMod M → ℂ) {s : ℂ} (hs : 3 / 2 < s.re) :
    π ^ (-s) * Gamma s * twistedL M c s =
      (M : ℂ) * (((M : ℝ) ^ 2 : ℝ) : ℂ) ^ (-s) * lambdaC M c s := by
  rw [twistedL_eq M c hs, lambdaC, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← (hasSum_gaussLambda _ _ hs).tsum_eq, gaussL]
  simp_rw [mul_div_assoc]
  rw [tsum_mul_left]
  simp only [cpow_neg]
  ring

/-- The dual side as a Dirichlet series with the Fourier transform. -/
theorem dual_eq (M : ℕ) [NeZero M] (c : ZMod M × ZMod M → ℂ) {s : ℂ} (hs : 3 / 2 < s.re) :
    ∑ j : Fin M × Fin M, c (((j.1 : ℤ) : ZMod M), ((j.2 : ℤ) : ZMod M)) *
      gaussLambdaDual (((j.1 : ℕ) : ℝ) / (M : ℝ)) (((j.2 : ℕ) : ℝ) / (M : ℝ)) s =
    π ^ (-s) * Gamma s * (-I) *
      ∑' p : ℤ × ℤ, fourierHat M c p * gz 0 0 p / (gq 0 0 p : ℂ) ^ s := by
  have h := hasSum_sum (s := Finset.univ) fun (j : Fin M × Fin M) _ =>
    (hasSum_gaussLambdaDual (((j.1 : ℕ) : ℝ) / (M : ℝ)) (((j.2 : ℕ) : ℝ) / (M : ℝ)) hs).mul_left
      (c (((j.1 : ℤ) : ZMod M), ((j.2 : ℤ) : ZMod M)))
  rw [← h.tsum_eq, ← tsum_mul_left]
  refine tsum_congr fun p => ?_
  rw [fourierHat, Finset.sum_mul, Finset.sum_div, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  ring

/-- The Fourier relation: `ĉ` vanishes off `(1+i)ℤ[i]` and `ĉ((1+i)μ) = κ c(μ)`. -/
def FourierRel (M : ℕ) (c : ZMod M × ZMod M → ℂ) (κ : ℂ) : Prop :=
  (∀ μ : ℤ × ℤ, fourierHat M c (μ.1 - μ.2, μ.1 + μ.2) = κ * c ((μ.1 : ZMod M), (μ.2 : ZMod M))) ∧
  (∀ ν : ℤ × ℤ, Odd (ν.1 + ν.2) → fourierHat M c ν = 0)

theorem fourierRel_const_mul {M : ℕ} {c : ZMod M × ZMod M → ℂ} {κ : ℂ} (h : FourierRel M c κ)
    (r : ℂ) : FourierRel M (fun x => r * c x) κ := by
  have hh : ∀ p, fourierHat M (fun x => r * c x) p = r * fourierHat M c p := fun p => by
    rw [fourierHat, fourierHat, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by ring
  refine ⟨fun μ => ?_, fun ν hν => ?_⟩
  · rw [hh, h.1 μ]; ring
  · rw [hh, h.2 ν hν, mul_zero]

/-- `μ ↦ (1 + i) μ` on `ℤ²`. -/
def mulOneAddI (μ : ℤ × ℤ) : ℤ × ℤ := (μ.1 - μ.2, μ.1 + μ.2)

theorem mulOneAddI_injective : Function.Injective mulOneAddI := by
  intro x y h
  simp only [mulOneAddI, Prod.mk.injEq] at h
  ext <;> omega

theorem fourier_tsum_eq (M : ℕ) [NeZero M] (c : ZMod M × ZMod M → ℂ) {κ : ℂ}
    (hF : FourierRel M c κ) (s : ℂ) :
    ∑' p : ℤ × ℤ, fourierHat M c p * gz 0 0 p / (gq 0 0 p : ℂ) ^ s =
      κ * (1 + I) * (2 : ℂ) ^ (-s) * twistedL M c s := by
  set f := fun p : ℤ × ℤ => fourierHat M c p * gz 0 0 p / (gq 0 0 p : ℂ) ^ s
  have hsupp : Function.support f ⊆ Set.range mulOneAddI := by
    intro ν hν
    by_cases hpar : Odd (ν.1 + ν.2)
    · exact absurd (by simp [f, hF.2 ν hpar]) hν
    · rw [Int.not_odd_iff_even] at hpar
      obtain ⟨k, hk⟩ := hpar
      refine ⟨(k, k - ν.1), ?_⟩
      simp only [mulOneAddI]
      ext <;> simp; omega
  rw [← mulOneAddI_injective.tsum_eq hsupp, twistedL, ← tsum_mul_left]
  refine tsum_congr fun μ => ?_
  simp only [f, mulOneAddI]
  rw [hF.1 μ]
  have hz : gz 0 0 (μ.1 - μ.2, μ.1 + μ.2) = (1 + I) * gz 0 0 μ := by
    simp only [gz]; push_cast; ring_nf; rw [I_sq]; ring
  have hq : gq 0 0 (μ.1 - μ.2, μ.1 + μ.2) = 2 * gq 0 0 μ := by
    simp only [gq]; push_cast; ring
  rw [hz, hq, ofReal_mul, mul_cpow_ofReal_nonneg (by norm_num) (gq_nonneg _ _ _), cpow_neg]
  push_cast
  field_simp

/-- **Functional equation of `Λ_c`** under the Fourier relation:
`Λ_c(2 − s) = −iκ(1+i) · 2^{−s} · M · (M²)^{−s} · Λ_c(s)` for all `s`. -/
theorem lambdaC_two_sub (M : ℕ) [NeZero M] (c : ZMod M × ZMod M → ℂ) {κ : ℂ}
    (hF : FourierRel M c κ) (s : ℂ) :
    lambdaC M c (2 - s) = -I * κ * (1 + I) * (2 : ℂ) ^ (-s) * (M : ℂ) *
      (((M : ℝ) ^ 2 : ℝ) : ℂ) ^ (-s) * lambdaC M c s := by
  have hM2 : (((M : ℝ) ^ 2 : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast pow_ne_zero 2 (Nat.cast_ne_zero.mpr (NeZero.ne M))
  have : NeZero (((M : ℝ) ^ 2 : ℝ) : ℂ) := ⟨hM2⟩
  have hdiff1 : Differentiable ℂ (fun s => lambdaC M c (2 - s)) :=
    (differentiable_lambdaC M c).comp ((differentiable_const _).sub differentiable_id)
  have hdiff2 : Differentiable ℂ (fun s => -I * κ * (1 + I) * (2 : ℂ) ^ (-s) * (M : ℂ) *
      (((M : ℝ) ^ 2 : ℝ) : ℂ) ^ (-s) * lambdaC M c s) := by
    refine (((Differentiable.const_mul ?_ _).mul_const _).mul ?_).mul (differentiable_lambdaC M c)
    · exact (differentiable_const_cpow_of_neZero (2 : ℂ)).comp differentiable_id.neg
    · exact (differentiable_const_cpow_of_neZero _).comp differentiable_id.neg
  -- agreement on `Re s > 3/2`
  have hU : {s : ℂ | 3 / 2 < s.re} ∈ nhds (2 : ℂ) :=
    (isOpen_lt continuous_const Complex.continuous_re).mem_nhds (by norm_num)
  have hev : (fun s => lambdaC M c (2 - s)) =ᶠ[nhds (2 : ℂ)] (fun s => -I * κ * (1 + I) *
      (2 : ℂ) ^ (-s) * (M : ℂ) * (((M : ℝ) ^ 2 : ℝ) : ℂ) ^ (-s) * lambdaC M c s) := by
    refine Filter.mem_of_superset hU fun s hs' => ?_
    have hs : 3 / 2 < s.re := hs'
    have h1 : lambdaC M c (2 - s) = ∑ j : Fin M × Fin M,
        c (((j.1 : ℤ) : ZMod M), ((j.2 : ℤ) : ZMod M)) *
          gaussLambdaDual (((j.1 : ℕ) : ℝ) / (M : ℝ)) (((j.2 : ℕ) : ℝ) / (M : ℝ)) s := by
      rw [lambdaC]
      exact Finset.sum_congr rfl fun j _ => by rw [gaussLambda_two_sub]
    show lambdaC M c (2 - s) = _
    rw [h1, dual_eq M c hs, fourier_tsum_eq M c hF s]
    have h2 := lambdaC_eq M c hs
    linear_combination (-I * κ * (1 + I) * (2 : ℂ) ^ (-s)) * h2
  have hfa := Complex.analyticOnNhd_univ_iff_differentiable.mpr hdiff1
  have hga := Complex.analyticOnNhd_univ_iff_differentiable.mpr hdiff2
  exact hfa.eqOn_of_preconnected_of_eventuallyEq hga isPreconnected_univ (Set.mem_univ 2) hev
    (Set.mem_univ s)

/-! ### `FunctionalEquation5` from Deuring's identity and the Fourier identity -/

/-- **The finite Fourier identity for `C_d`** (quadratic Gauss sums; §2.4 of the report):
`ĉ_d((1+i)μ) = 4d(1+i)(2/d) c_d(μ)` and `ĉ_d = 0` off `(1+i)ℤ[i]`.
Numerically VERIFIED (`fourier_check.py`) on its 2-part and odd part. -/
def CdFourier (d : ℕ) : Prop :=
  FourierRel (4 * d) (cdChar d) (4 * d * (1 + I) * (jacobiSym 2 d : ℂ))

theorem jacobiSym_two_of_mod_eight {d : ℕ} (hd : d % 8 = 5) : jacobiSym 2 d = -1 := by
  rw [jacobiSym.at_two (Nat.odd_iff.mpr (by omega)), ZMod.χ₈_nat_eq_if_mod_eight]
  have h2 : d % 2 ≠ 0 := by omega
  simp [h2, hd]

theorem cpow_of_pos {r : ℝ} (hr : 0 < r) (z : ℂ) : (r : ℂ) ^ z = cexp (Real.log r * z) := by
  rw [cpow_def_of_ne_zero (ofReal_ne_zero.mpr hr.ne'), ofReal_log hr.le]

/-- The bookkeeping of constants: conductor `N = 32d² = 2M²`, `M = 4d`. -/
theorem const_identity {d : ℕ} (hd : 0 < d) (s : ℂ) :
    ((32 * d ^ 2 : ℕ) : ℂ) ^ ((2 - s) / 2) * (2 : ℂ) ^ (-(2 - s)) * ((4 * d : ℕ) : ℂ) *
        ((((4 * d : ℕ) : ℝ) ^ 2 : ℝ) : ℂ) ^ (-(2 - s)) * (-8 * d) * (2 : ℂ) ^ (-s) *
        ((4 * d : ℕ) : ℂ) * ((((4 * d : ℕ) : ℝ) ^ 2 : ℝ) : ℂ) ^ (-s) =
      -(((32 * d ^ 2 : ℕ) : ℂ) ^ (s / 2) * (2 : ℂ) ^ (-s) * ((4 * d : ℕ) : ℂ) *
        ((((4 * d : ℕ) : ℝ) ^ 2 : ℝ) : ℂ) ^ (-s)) := by
  set m : ℝ := ((4 * d : ℕ) : ℝ) with hm
  have hm0 : 0 < m := by rw [hm]; positivity
  have hN : ((32 * d ^ 2 : ℕ) : ℂ) = ((2 * m ^ 2 : ℝ) : ℂ) := by
    rw [hm]; push_cast; ring
  have h2 : (2 : ℂ) = ((2 : ℝ) : ℂ) := by norm_num
  have hM : ((4 * d : ℕ) : ℂ) = cexp (Real.log m) := by
    rw [← ofReal_exp, Real.exp_log hm0, hm]; push_cast; ring
  have h8 : (-8 * d : ℂ) = -cexp (Real.log 2 + Real.log m) := by
    rw [← ofReal_add, ← ofReal_exp, Real.exp_add, Real.exp_log two_pos, Real.exp_log hm0, hm]
    push_cast; ring
  have hlogN : Real.log (2 * m ^ 2) = Real.log 2 + 2 * Real.log m := by
    rw [Real.log_mul two_ne_zero (by positivity), Real.log_pow]; push_cast; ring
  have hlogM2 : Real.log (m ^ 2) = 2 * Real.log m := by rw [Real.log_pow]; push_cast; ring
  rw [hN, h8, hM, h2]
  simp only [cpow_of_pos (show (0 : ℝ) < 2 * m ^ 2 by positivity),
    cpow_of_pos (show (0 : ℝ) < m ^ 2 by positivity), cpow_of_pos (show (0 : ℝ) < 2 by norm_num),
    hlogN, hlogM2]
  simp only [neg_mul, mul_neg, ← Complex.exp_add]
  congr 2
  push_cast
  ring

/-- **`FunctionalEquation5` for one `d`, from `DeuringCd d` and `CdFourier d`.** -/
theorem functionalEquation5_of_deuring_fourier {d : ℕ} (h5 : d % 8 = 5) (hsq : Squarefree d)
    (hD : DeuringCd d) (hFo : CdFourier d) (F : ℂ → ℂ)
    (hF : ZInQ.Literature.IsLContinuation (ZInQ.shortCurve (-(d : ℚ) ^ 2)) F) (s : ℂ)
    (hs0 : 0 < s.re) (hs2 : s.re < 2) :
    ZInQ.Literature.completedL (32 * d ^ 2) F (2 - s) =
      -ZInQ.Literature.completedL (32 * d ^ 2) F s := by
  have hodd : Odd d := Nat.odd_iff.mpr (by omega)
  have hd0 : 0 < d := by omega
  have : NeZero d := ⟨by omega⟩
  have : NeZero (4 * d) := ⟨by omega⟩
  set M := 4 * d with hMdef
  set c : ZMod M × ZMod M → ℂ := fun x => (1 / 4) * cdChar d x
  set κ : ℂ := 4 * d * (1 + I) * (jacobiSym 2 d : ℂ)
  have hFc : FourierRel M c κ := fourierRel_const_mul hFo (1 / 4)
  have hκ : -I * κ * (1 + I) = -8 * d := by
    simp only [κ, jacobiSym_two_of_mod_eight h5]
    push_cast; linear_combination (4 * (d : ℂ) * I + 8 * d) * I_sq
  -- Step 1: `F = T_c` on `Re s > 3/2`.
  have step1 : ∀ s : ℂ, 3 / 2 < s.re → F s = twistedL M c s := by
    intro s hs
    rw [hF.2 s hs, ZInQ.Literature.LSeries_cd_eq hodd hsq s]
    refine LSeries_eq_twistedL M c _ (fun n hn => ?_) hs
    rw [hD n hn, heckeCoeff, Finset.mul_sum]
    refine Finset.sum_congr rfl fun p _ => ?_
    simp only [c, M, cdChar_intCast]
    ring
  -- Step 2: `π^{−s} Γ(s) F(s) = M (M²)^{−s} Λ_c(s)` on `Re s > 0`.
  have hM2 : (((M : ℝ) ^ 2 : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast pow_ne_zero 2 (Nat.cast_ne_zero.mpr (NeZero.ne M))
  have : NeZero (((M : ℝ) ^ 2 : ℝ) : ℂ) := ⟨hM2⟩
  have hpi : (π : ℂ) ≠ 0 := ofReal_ne_zero.mpr pi_ne_zero
  have : NeZero (π : ℂ) := ⟨hpi⟩
  set U : Set ℂ := {s : ℂ | 0 < s.re}
  have hUo : IsOpen U := isOpen_lt continuous_const Complex.continuous_re
  have hGam : ∀ s ∈ U, DifferentiableAt ℂ Complex.Gamma s := fun s hs =>
    Complex.differentiableAt_Gamma s fun m hm => by
      have : s.re = -(m : ℝ) := by rw [hm]; simp
      have h0 : (0 : ℝ) < s.re := hs
      have : (0 : ℝ) ≤ m := Nat.cast_nonneg m
      linarith
  have step2 : ∀ s ∈ U, (π : ℂ) ^ (-s) * Complex.Gamma s * F s =
      (M : ℂ) * (((M : ℝ) ^ 2 : ℝ) : ℂ) ^ (-s) * lambdaC M c s := by
    have hf : AnalyticOnNhd ℂ (fun s => (π : ℂ) ^ (-s) * Complex.Gamma s * F s) U := by
      refine DifferentiableOn.analyticOnNhd (fun s hs => ?_) hUo
      exact ((((differentiable_const_cpow_of_neZero (π : ℂ)).comp differentiable_id.neg) s).mul
        (hGam s hs) |>.mul (hF.1 s)).differentiableWithinAt
    have hg : AnalyticOnNhd ℂ (fun s => (M : ℂ) * (((M : ℝ) ^ 2 : ℝ) : ℂ) ^ (-s) *
        lambdaC M c s) U := by
      refine DifferentiableOn.analyticOnNhd (fun s _ => ?_) hUo
      exact (((((differentiable_const_cpow_of_neZero _).comp differentiable_id.neg).const_mul
        _).mul (differentiable_lambdaC M c)) s).differentiableWithinAt
    have hU2 : {s : ℂ | 3 / 2 < s.re} ∈ nhds (2 : ℂ) :=
      (isOpen_lt continuous_const Complex.continuous_re).mem_nhds (by norm_num)
    have hev : (fun s => (π : ℂ) ^ (-s) * Complex.Gamma s * F s) =ᶠ[nhds (2 : ℂ)]
        (fun s => (M : ℂ) * (((M : ℝ) ^ 2 : ℝ) : ℂ) ^ (-s) * lambdaC M c s) := by
      refine Filter.mem_of_superset hU2 fun s hs' => ?_
      have hs : 3 / 2 < s.re := hs'
      show (π : ℂ) ^ (-s) * Complex.Gamma s * F s = _
      rw [step1 s hs, lambdaC_eq M c hs]
    exact hf.eqOn_of_preconnected_of_eventuallyEq hg (convex_halfSpace_re_gt 0).isPreconnected
      (show (2 : ℂ) ∈ U by simp [U]) hev
  -- Step 3: the constants.
  have hsU : s ∈ U := hs0
  have hsU' : 2 - s ∈ U := show 0 < (2 - s).re by rw [sub_re]; norm_num; linarith
  have hsplit : ∀ z : ℂ, (2 * Real.pi : ℂ) ^ (-z) = (2 : ℂ) ^ (-z) * (π : ℂ) ^ (-z) := fun z => by
    have := mul_cpow_ofReal_nonneg (by norm_num : (0 : ℝ) ≤ 2) pi_pos.le (-z)
    push_cast at this; exact this
  have hL : ∀ z ∈ U, ZInQ.Literature.completedL (32 * d ^ 2) F z =
      ((32 * d ^ 2 : ℕ) : ℂ) ^ (z / 2) * (2 : ℂ) ^ (-z) * ((M : ℂ) *
        (((M : ℝ) ^ 2 : ℝ) : ℂ) ^ (-z) * lambdaC M c z) := fun z hz => by
    rw [ZInQ.Literature.completedL, hsplit, ← step2 z hz]; ring
  rw [hL _ hsU', hL _ hsU, lambdaC_two_sub M c hFc s, hκ]
  have hc := const_identity hd0 s
  simp only [M] at *
  linear_combination lambdaC (4 * d) c s * hc

/-- **`FunctionalEquation5` from Deuring's identity and the Fourier identity.** -/
theorem functionalEquation5_of_deuring_fourier'
    (hD : ∀ d : ℕ, d % 8 = 5 → Squarefree d → DeuringCd d)
    (hFo : ∀ d : ℕ, d % 8 = 5 → Squarefree d → CdFourier d) :
    ZInQ.Literature.FunctionalEquation5 :=
  fun d h5 hsq F hF s hs0 hs2 =>
    functionalEquation5_of_deuring_fourier h5 hsq (hD d h5 hsq) (hFo d h5 hsq) F hF s hs0 hs2

end ZInQ.Contrib.HeckeFE
