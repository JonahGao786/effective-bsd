/-
Copyright (c) 2026 MINGZE GAO. Released under the Apache 2.0 license.
-/
/-
An optional conversion of a Fricke-type bound into the linear bound
near zero used by the moment algorithm.
-/
import EffectiveBSD.B3.Moments

open Real
open EffectiveBSD.A3

namespace EffectiveBSD.B3

noncomputable def envelope (C : ℕ) (u : ℝ) : ℝ :=
  ∑' n : ℕ, ((n : ℝ)+1)^C * Real.exp (-(((n : ℝ)+1) * u))

theorem envelope_majorant (C n : ℕ) {u : ℝ} (hu : 0 < u) :
    ((n : ℝ)+1)^C * Real.exp (-(((n : ℝ)+1) * u)) ≤
      2 * ((C+3).factorial : ℝ) / u^(C+3) * weight n := by
  have hb := exp_factorial (C+3) (show 0 ≤ ((n : ℝ)+1)*u by positivity)
  rw [mul_pow, pow_add ((n : ℝ)+1) C] at hb
  calc
    _ ≤ ((C+3).factorial : ℝ) / u^(C+3) * (1 / ((n : ℝ)+1)^3) := by
      rw [div_mul_div_comm, mul_one, le_div_iff₀ (by positivity)]
      exact le_trans (le_of_eq (by ring)) hb
    _ ≤ _ := by
      refine (mul_le_mul_of_nonneg_left (weight_inv n) (by positivity)).trans ?_
      exact le_of_eq (by ring)

theorem envelope_summable (C : ℕ) {u : ℝ} (hu : 0 < u) :
    Summable (fun n : ℕ => ((n : ℝ)+1)^C * Real.exp (-(((n : ℝ)+1) * u))) :=
  Summable.of_nonneg_of_le (fun _ => by positivity)
    (fun n => envelope_majorant C n hu) (sum_weight.summable.mul_left _)

theorem envelope_le (C : ℕ) {u : ℝ} (hu : 0 < u) :
    envelope C u ≤ 2 * ((C+3).factorial : ℝ) / u^(C+3) := by
  refine ((envelope_summable C hu).tsum_le_tsum (fun n => envelope_majorant C n hu)
    (sum_weight.summable.mul_left _)).trans ?_
  rw [tsum_mul_left, sum_weight.tsum_eq, mul_one]

def smallConstant (C H D : ℕ) : ℕ := H * 2 * (C+3).factorial * D^(C+3)

theorem comp_smallConstant {α : Type} [Primcodable α] (C : ℕ)
    {H D : α → ℕ} (hH : Computable H) (hD : Computable D) :
    Computable (fun x => smallConstant C (H x) (D x)) :=
  nmul (nmul (nmul hH (.const 2)) (.const (C+3).factorial)) (npow hD (.const (C+3)))

theorem small_of_envelope {z : ℂ} {C H D : ℕ} {t : ℝ} (hD : 0 < D)
    (ht : 0 < t) (ht' : t ≤ 1)
    (hz : ‖z‖ ≤ (H : ℝ) / t^2 * envelope C (1 / ((D : ℝ)*t))) :
    ‖z‖ ≤ (smallConstant C H D : ℝ) * t := by
  refine (hz.trans (mul_le_mul_of_nonneg_left (envelope_le C (by positivity))
    (by positivity))).trans ?_
  calc
    _ = (smallConstant C H D : ℝ) * t^(C+1) := by
      unfold smallConstant
      push_cast
      rw [one_div, inv_pow, div_inv_eq_mul, mul_pow, pow_add t C, pow_add t C]
      field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (by simpa only [pow_one] using pow_le_pow_of_le_one ht.le ht' (Nat.le_add_left 1 C))
      (by positivity)

theorem series_bound {a : ℕ → ℂ} {C : ℕ}
    (h0 : a 0 = 0) (ha : ∀ n, ‖a n‖ ≤ (n : ℝ)^C) {t : ℝ} (ht : 0 < t) :
    ‖series a t‖ ≤ 2 * ((C+4).factorial : ℝ) / t^(C+3) := by
  simpa only [scale, Real.exp_log ht] using norm_series_exp h0 ha (Real.log t)

theorem approx_moments_of_envelope {α : Type} [Primcodable α]
    {a : α → ℕ → ℂ} {H D : α → ℕ} {C : ℕ}
    (hA : Approx (fun x : α × ℕ => a x.1 x.2))
    (h0 : ∀ m, a m 0 = 0)
    (ha : ∀ m n, ‖a m n‖ ≤ (n : ℝ)^C)
    (hH : Computable H) (hD : Computable D) (hd : ∀ m, 0 < D m)
    (hs : ∀ m t, 0 < t → t ≤ 1 → ‖series (a m) t‖ ≤
      (H m : ℝ) / t^2 * envelope C (1 / ((D m : ℝ)*t))) :
    Approx (fun x : α × ℕ => moment (a x.1) x.2) :=
  approx_moments hA h0 ha (comp_smallConstant C hH hD)
    (fun m t ht ht' => small_of_envelope (hd m) ht ht' (hs m t ht ht'))

end EffectiveBSD.B3
