/-
Copyright (c) 2026 MINGZE GAO. Released under the Apache 2.0 license.
-/
import EffectiveBSD.Mellin.Series
import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
import Mathlib.Analysis.Complex.CauchyIntegral

/-!
# Logarithmic moments of the Mellin transform

Each derivative consumes an arbitrarily small power at zero and
infinity. Mathematical existence of the integrals is explicit.
-/

noncomputable section

open Filter Set Asymptotics MeasureTheory
open scoped Topology

namespace EffectiveBSD.Mellin

def logs (f : ℝ → ℂ) (k : ℕ) (t : ℝ) : ℂ := Real.log t ^ k • f t

theorem logs_zero (f : ℝ → ℂ) : logs f 0 = f := by
  funext t
  simp [logs]

theorem logs_succ (f : ℝ → ℂ) (k : ℕ) :
    logs f (k + 1) = fun t => Real.log t • logs f k t := by
  funext t
  rw [logs, pow_succ', mul_smul, logs]

theorem logs_eq (f : ℝ → ℂ) (k : ℕ) (t : ℝ) :
    logs f k t = f t * (Real.log t : ℂ) ^ k := by
  rw [logs, Complex.real_smul, Complex.ofReal_pow, mul_comm]

variable {f : ℝ → ℂ} {H : ℝ}

theorem continuousOn_logs (hf : ContinuousOn f (Ioi 0)) (k : ℕ) :
    ContinuousOn (logs f k) (Ioi 0) := fun t ht =>
  ((Real.continuousAt_log (ne_of_gt (show 0 < t from ht))).continuousWithinAt.pow k).smul (hf t ht)

theorem logs_atTop (ht : f =O[atTop] fun t : ℝ => Real.exp (-Real.pi * t))
    (k : ℕ) (b : ℝ) : logs f k =O[atTop] (· ^ (-b)) := by
  induction k generalizing b with
  | zero =>
    rw [logs_zero]
    exact ht.trans (isLittleO_exp_neg_mul_rpow_atTop Real.pi_pos _).isBigO
  | succ k ih =>
    rw [logs_succ]
    exact isBigO_rpow_top_log_smul (lt_add_one b) (ih (b + 1))

theorem logs_atZero (hz : ∀ t : ℝ, 0 < t → t ≤ 1 → ‖f t‖ ≤ H * t)
    (k : ℕ) {b : ℝ} (hb : 0 < b) : logs f k =O[𝓝[>] 0] (· ^ (-b)) := by
  induction k generalizing b with
  | zero =>
    rw [logs_zero]
    have hH : 0 ≤ H := by
      simpa only [mul_one] using (norm_nonneg _).trans (hz 1 zero_lt_one le_rfl)
    refine isBigO_iff.mpr ⟨H, ?_⟩
    have h1 : Iio (1 : ℝ) ∈ 𝓝[>] (0 : ℝ) := nhdsWithin_le_nhds (Iio_mem_nhds zero_lt_one)
    filter_upwards [self_mem_nhdsWithin, h1] with t ht ht'
    have ht0 : 0 < t := ht
    have ht1 : t ≤ 1 := (show t < 1 from ht').le
    rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg ht0.le _)]
    exact (hz t ht0 ht1).trans (mul_le_mul_of_nonneg_left
      (ht1.trans (Real.one_le_rpow_of_pos_of_le_one_of_nonpos ht0 ht1 (neg_nonpos.mpr hb.le))) hH)
  | succ k ih =>
    rw [logs_succ]
    exact isBigO_rpow_zero_log_smul (half_lt_self hb) (ih (half_pos hb))

variable (hf : ContinuousOn f (Ioi 0))
  (ht : f =O[atTop] fun t : ℝ => Real.exp (-Real.pi * t))
  (hz : ∀ t : ℝ, 0 < t → t ≤ 1 → ‖f t‖ ≤ H * t)

include hf ht hz

theorem logs_convergent (k : ℕ) {s : ℂ} (hs : 0 < s.re) :
    MellinConvergent (logs f k) s :=
  mellinConvergent_of_isBigO_rpow
    ((continuousOn_logs hf k).locallyIntegrableOn measurableSet_Ioi)
    (logs_atTop ht k (s.re + 1)) (lt_add_one _) (logs_atZero hz k (half_pos hs)) (half_lt_self hs)

theorem logs_hasDerivAt (k : ℕ) {s : ℂ} (hs : 0 < s.re) :
    HasDerivAt (mellin (logs f k)) (mellin (logs f (k + 1)) s) s := by
  rw [logs_succ]
  exact (mellin_hasDerivAt_of_isBigO_rpow
    ((continuousOn_logs hf k).locallyIntegrableOn measurableSet_Ioi)
    (logs_atTop ht k (s.re + 1)) (lt_add_one _) (logs_atZero hz k (half_pos hs))
    (half_lt_self hs)).2

theorem iteratedDeriv_eq_mellin_logs (k : ℕ) {s : ℂ} (hs : 0 < s.re) :
    iteratedDeriv k (mellin f) s = mellin (logs f k) s := by
  induction k generalizing s with
  | zero => rw [iteratedDeriv_zero, logs_zero]
  | succ k ih =>
    rw [iteratedDeriv_succ]
    refine ((logs_hasDerivAt hf ht hz k hs).congr_of_eventuallyEq ?_).deriv
    have hU : {z : ℂ | 0 < z.re} ∈ 𝓝 s :=
      (isOpen_lt continuous_const Complex.continuous_re).mem_nhds hs
    filter_upwards [hU] with z hz'
    exact ih hz'

theorem analyticOnNhd_mellin :
    AnalyticOnNhd ℂ (mellin f) {s : ℂ | 0 < s.re} := by
  refine DifferentiableOn.analyticOnNhd (fun s hs => ?_)
    (isOpen_lt continuous_const Complex.continuous_re)
  have h := logs_hasDerivAt hf ht hz 0 (show 0 < s.re from hs)
  rw [logs_zero] at h
  exact h.differentiableAt.differentiableWithinAt

theorem integrableOn_log_moment (k : ℕ) :
    IntegrableOn (fun t : ℝ => f t * (Real.log t : ℂ) ^ k) (Ioi 0) := by
  simpa only [MellinConvergent, sub_self, Complex.cpow_zero, one_smul, logs_eq] using
    logs_convergent hf ht hz k (s := 1) (by simp)

theorem iteratedDeriv_mellin_one (k : ℕ) :
    iteratedDeriv k (mellin f) 1 =
      ∫ t in Ioi (0 : ℝ), f t * (Real.log t : ℂ) ^ k := by
  rw [iteratedDeriv_eq_mellin_logs hf ht hz k (s := 1) (by simp)]
  simp only [mellin, sub_self, Complex.cpow_zero, one_smul, logs_eq]

end EffectiveBSD.Mellin
