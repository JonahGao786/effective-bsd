/-
Copyright (c) 2026 MINGZE GAO. Released under the Apache 2.0 license.
-/
/-
Executable exp(πz) on the closed left half-plane, using a Taylor enclosure
at a rescaled argument and finitely many rounded squarings.
-/
import Executable.Taylor
import Executable.Machin

open Filter Topology

namespace EffectiveBSD.Executable

theorem exp_unit (z : G) (hz : z.1 ≤ 0) {p : ℝ} (hp : 0 ≤ p) :
    ‖Complex.exp ((p : ℂ) * val z)‖ ≤ 1 := by
  rw [Complex.norm_exp, Real.exp_le_one_iff]
  simpa [val] using mul_nonpos_of_nonneg_of_nonpos hp
    (show (z.1 : ℝ) ≤ 0 by exact_mod_cast hz)

theorem exp_perturb (z : G) (hz : z.1 ≤ 0) (h : ‖val z‖ ≤ 1/4) (s : ℕ) :
    ‖Complex.exp ((Real.pi : ℂ) * val z) -
      Complex.exp (((piApprox s : ℝ) : ℂ) * val z)‖ ≤ 11 * (step s : ℝ) := by
  let x := (Real.pi : ℂ) * val z
  let y := ((piApprox s : ℝ) : ℂ) * val z
  have hy : ‖Complex.exp y‖ ≤ 1 := exp_unit z hz (piApprox_bounds s).1
  have hu : ‖x-y‖ ≤ |Real.pi - (piApprox s : ℝ)| * (1/4) := by
    unfold x y
    rw [← sub_mul, norm_mul, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left h (abs_nonneg _)
  have hb : |Real.pi - (piApprox s : ℝ)| ≤ 4 := by
    rw [abs_le]
    constructor <;> linarith [Real.pi_pos, Real.pi_lt_four, (piApprox_bounds s).1,
      (piApprox_bounds s).2]
  have he : Complex.exp x - Complex.exp y =
      Complex.exp y * (Complex.exp (x-y) - 1) := by
    rw [mul_sub, ← Complex.exp_add, show y + (x-y) = x by ring, mul_one]
  rw [he, norm_mul]
  refine (mul_le_of_le_one_left (norm_nonneg _) hy).trans
    ((Complex.norm_exp_sub_one_le (show ‖x-y‖ ≤ 1 by linarith)).trans ?_)
  linarith [piApprox_err s, show 0 < (step s : ℝ) by exact_mod_cast step_pos s]

def smallDisk (z : G) (p : ℚ) (s : ℕ) : Disk :=
  (trim (taylor (mul (p,0) z) s).1 s, 13 * step s + taylorError s)

theorem smallDisk_rep (z : G) (hz : z.1 ≤ 0) (h : ‖val z‖ ≤ 1/4) :
    Represents (Complex.exp ((Real.pi : ℂ) * val z)) (fun s => smallDisk z (piApprox s) s) := by
  constructor
  · intro s
    let w : G := mul (piApprox s, 0) z
    have hw : val w = ((piApprox s : ℝ) : ℂ) * val z := by
      simp [w, val_mk]
    have hu : ‖val w‖ ≤ 1 := by
      rw [hw, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (piApprox_bounds s).1]
      exact (mul_le_mul (piApprox_bounds s).2 h (norm_nonneg _) (by norm_num)).trans (by norm_num)
    have hp := exp_perturb z hz h s
    rw [← hw] at hp
    refine (norm_sub_le_norm_sub_add_norm_sub _ (Complex.exp (val w)) _).trans
      ((add_le_add hp ((norm_sub_le_norm_sub_add_norm_sub _ (val (taylor w s).1) _).trans
      (add_le_add (taylor_bound w s hu) (trim_err _ _)))).trans ?_)
    simp only [smallDisk, Rat.cast_add, Rat.cast_mul, Rat.cast_ofNat]
    exact le_of_eq (by ring)
  · simpa [smallDisk] using (step_lim.const_mul 13).add taylorError_lim

def depth (z : G) : ℕ := Nat.log2 ⌊4 * size z⌋₊ + 1

theorem depth_bound (z : G) : ‖val (div z ((2:ℚ)^depth z))‖ ≤ 1 / 4 := by
  have h : ⌊4 * size z⌋₊ < 2 ^ depth z := Nat.lt_log2_self
  have h' : 4 * size z ≤ (2:ℚ)^depth z :=
    (Nat.lt_floor_add_one _).le.trans (by exact_mod_cast Nat.succ_le_of_lt h)
  have h'' : 4 * (size z : ℝ) ≤ (2:ℝ)^depth z := by exact_mod_cast h'
  rw [val_div, Rat.cast_pow, Rat.cast_ofNat, norm_div, norm_pow, Complex.norm_ofNat,
    div_le_div_iff₀ (by positivity) (by positivity)]
  linarith [norm_val z]

def expPi (z : G) (p : ℚ) (s : ℕ) : Disk :=
  let k := depth z
  squares (smallDisk (div z ((2:ℚ)^k)) p s) s k

theorem expPi_rep (z : G) (hz : z.1 ≤ 0) :
    Represents (Complex.exp ((Real.pi : ℂ) * val z)) (fun s => expPi z (piApprox s) s) := by
  let w := div z ((2:ℚ)^depth z)
  have hw : w.1 ≤ 0 := div_nonpos_of_nonpos_of_nonneg hz (by positivity)
  have hs := smallDisk_rep w hw (depth_bound z)
  refine (hs.squares (exp_unit w hw Real.pi_pos.le) (depth z)).of_eq ?_
  unfold w
  rw [← Complex.exp_nat_mul, val_div]
  push_cast
  congr 1
  field_simp

end EffectiveBSD.Executable
