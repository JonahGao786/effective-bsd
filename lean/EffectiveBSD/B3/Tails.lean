/-
Copyright (c) 2026 MINGZE GAO. Released under the Apache 2.0 license.
-/
/-
Absolute integrability and an explicit two-sided cutoff for the log moments.
-/
import EffectiveBSD.B3.Lift
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

open Real Set MeasureTheory

namespace EffectiveBSD.B3

theorem exp_neg_nat (R : ℕ) : Real.exp (-(R : ℝ)) ≤ 1 / (2 : ℝ)^R := by
  rw [Real.exp_neg, ← one_div]
  refine one_div_le_one_div_of_le (by positivity) ?_
  rw [← mul_one (R : ℝ), Real.exp_nat_mul]
  exact pow_le_pow_left₀ (by norm_num) Real.exp_one_gt_two.le _

theorem exponential_tails {f : ℝ → ℂ} {L P : ℝ} (hL : 0 ≤ L) (hP : 0 ≤ P)
    (hf : Continuous f) (hl : ∀ x, x ≤ 0 → ‖f x‖ ≤ L * Real.exp x)
    (hp : ∀ x, 0 ≤ x → ‖f x‖ ≤ P * Real.exp (-x)) (R : ℕ) :
    ‖(∫ x : ℝ, f x) - ∫ x in -(R : ℝ)..R, f x‖ ≤ (L+P) / 2^R := by
  have il : ∀ c : ℝ, Integrable (fun x => L * Real.exp x) (volume.restrict (Iic c)) :=
    fun c => (integrableOn_exp_Iic c).const_mul L
  have ip : ∀ c : ℝ, Integrable (fun x => P * Real.exp (-x)) (volume.restrict (Ioi c)) :=
    fun c => (integrableOn_exp_neg_Ioi c).const_mul P
  have al : ∀ c : ℝ, c ≤ 0 → ∀ᵐ x ∂volume.restrict (Iic c), ‖f x‖ ≤ L * Real.exp x := by
    intro c hc
    filter_upwards [ae_restrict_mem measurableSet_Iic] with x hx
    exact hl x ((mem_Iic.mp hx).trans hc)
  have ap : ∀ c : ℝ, 0 ≤ c → ∀ᵐ x ∂volume.restrict (Ioi c), ‖f x‖ ≤ P * Real.exp (-x) := by
    intro c hc
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    exact hp x (hc.trans (mem_Ioi.mp hx).le)
  have hf' : Integrable f := by
    have h1 : IntegrableOn f (Iic 0) :=
      (il 0).mono' hf.aestronglyMeasurable (al 0 le_rfl)
    have h2 : IntegrableOn f (Ioi 0) :=
      (ip 0).mono' hf.aestronglyMeasurable (ap 0 le_rfl)
    simpa only [Iic_union_Ioi, integrableOn_univ] using h1.union h2
  have bl : ‖∫ x in Iic (-(R : ℝ)), f x‖ ≤ L * Real.exp (-(R : ℝ)) := by
    refine (norm_integral_le_of_norm_le (il _) (al _ (by simp))).trans ?_
    rw [integral_const_mul, integral_exp_Iic]
  have bp : ‖∫ x in Ioi (R : ℝ), f x‖ ≤ P * Real.exp (-(R : ℝ)) := by
    refine (norm_integral_le_of_norm_le (ip _) (ap _ (by positivity))).trans ?_
    rw [integral_const_mul, integral_exp_neg_Ioi]
  have he : (∫ x : ℝ, f x) - (∫ x in -(R : ℝ)..R, f x) =
      (∫ x in Iic (-(R : ℝ)), f x) + ∫ x in Ioi (R : ℝ), f x := by
    rw [← intervalIntegral.integral_Iic_add_Ioi
        (hf'.integrableOn (s := Iic (-(R : ℝ)))) hf'.integrableOn,
      ← intervalIntegral.integral_interval_add_Ioi (b := (R : ℝ)) hf'.integrableOn hf'.integrableOn]
    ring
  rw [he]
  refine (norm_add_le _ _).trans ((add_le_add bl bp).trans ?_)
  rw [← add_mul, div_eq_mul_one_div]
  exact mul_le_mul_of_nonneg_left (exp_neg_nat R) (add_nonneg hL hP)

def budget (C H k : ℕ) : ℕ := (H + 2 * (C+4).factorial) * k.factorial

theorem moment_tail {a : ℕ → ℂ} {C H : ℕ}
    (h0 : a 0 = 0) (ha : ∀ n, ‖a n‖ ≤ (n : ℝ)^C)
    (hs : ∀ t, 0 < t → t ≤ 1 → ‖series a t‖ ≤ (H : ℝ) * t) (k R : ℕ) :
    ‖moment a k - ∫ x in -(R : ℝ)..R, lift a k x‖ ≤ (budget C H k : ℝ) / 2^R := by
  rw [moment_eq_integral]
  refine (exponential_tails (L := (H : ℝ) * k.factorial)
    (P := 2 * ((C+4).factorial : ℝ) * k.factorial) (by positivity) (by positivity)
    (continuous_lift h0 ha k) (fun _ h => norm_lift_neg hs k h)
    (fun _ h => norm_lift_pos h0 ha k h) R).trans ?_
  unfold budget
  push_cast
  rw [add_mul]

end EffectiveBSD.B3
