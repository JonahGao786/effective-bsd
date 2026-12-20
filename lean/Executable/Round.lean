/-
Copyright (c) 2026 MINGZE GAO. Released under the Apache 2.0 license.
-/
/-
Fixed-point rounding and certified repeated squaring. A coarse approximation
may always be discarded when the true value lies in the closed unit disk.
-/
import Executable.Ball
import Mathlib.Data.Rat.Floor

open Filter Topology

namespace EffectiveBSD.Executable

def step (s : ℕ) : ℚ := (1 / 4 : ℚ) ^ s

def snap (r : ℚ) (s : ℕ) : ℚ := (⌊r / step s⌋ : ℚ) * step s

def trim (z : G) (s : ℕ) : G := (snap z.1 s, snap z.2 s)

theorem step_pos (s : ℕ) : 0 < step s := by unfold step; positivity

theorem step_lim : Tendsto (fun s => (step s : ℝ)) atTop (𝓝 0) := by
  simpa [step] using tendsto_pow_atTop_nhds_zero_of_lt_one
    (by norm_num : (0:ℝ) ≤ 1/4) (by norm_num)

theorem snap_err (r : ℚ) (s : ℕ) : |r - snap r s| ≤ step s := by
  have hl := (le_div_iff₀ (step_pos s)).mp (Int.floor_le (r / step s))
  have hu := (div_lt_iff₀ (step_pos s)).mp (Int.lt_floor_add_one (r / step s))
  rw [snap, abs_of_nonneg (sub_nonneg.mpr hl)]
  linarith

theorem trim_err (z : G) (s : ℕ) :
    ‖val z - val (trim z s)‖ ≤ 2 * (step s : ℝ) := by
  refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
  simp only [val, trim, Complex.sub_re, Complex.sub_im]
  rw [two_mul]
  exact_mod_cast add_le_add (snap_err z.1 s) (snap_err z.2 s)

def sqr (b : Disk) (s : ℕ) : Disk :=
  if b.2 ≤ 1 then (trim (mul b.1 b.1) s, 3 * b.2 + 2 * step s) else (0,1)

theorem Represents.sqr {z : ℂ} {b : ℕ → Disk} (hb : Represents z b) (hz : ‖z‖ ≤ 1) :
    Represents (z^2) (fun s => Executable.sqr (b s) s) := by
  constructor
  · intro s
    unfold Executable.sqr
    split
    next hs =>
      have he : ((b s).2 : ℝ) ≤ 1 := by exact_mod_cast hs
      have h : ‖val (b s).1‖ ≤ 2 := by
        have hu := norm_le_norm_sub_add (val (b s).1) z
        rw [norm_sub_rev] at hu
        linarith [hb.err s]
      have hh : ‖z + val (b s).1‖ ≤ 3 := (norm_add_le _ _).trans (by linarith)
      refine (norm_sub_le_norm_sub_add_norm_sub _ (val (mul (b s).1 (b s).1)) _).trans ?_
      simp only [Rat.cast_add, Rat.cast_mul, Rat.cast_ofNat]
      refine add_le_add ?_ (trim_err _ _)
      rw [val_mul, ← sq, sq_sub_sq, norm_mul]
      exact mul_le_mul hh (hb.err s) (norm_nonneg _) (by norm_num)
    next =>
      simp only [val_zero, sub_zero, Rat.cast_one, norm_pow]
      simpa using pow_le_pow_left₀ (norm_nonneg z) hz 2
  · have ht := (hb.lim.const_mul 3).add (step_lim.const_mul 2)
    simp only [mul_zero, add_zero] at ht
    refine ht.congr' ?_
    filter_upwards [hb.lim.eventually (gt_mem_nhds zero_lt_one)] with s hs
    have h : (b s).2 ≤ 1 := by
      exact_mod_cast (show ((b s).2 : ℝ) < 1 from hs).le
    simp [Executable.sqr, h]

def squares (b : Disk) (s : ℕ) : ℕ → Disk
  | 0 => b
  | k+1 => sqr (squares b s k) s

theorem Represents.squares {z : ℂ} {b : ℕ → Disk} (hb : Represents z b) (hz : ‖z‖ ≤ 1)
    (k : ℕ) : Represents (z ^ (2^k)) (fun s => Executable.squares (b s) s k) := by
  induction k with
  | zero => simpa [Executable.squares] using hb
  | succ k ih =>
    rw [pow_succ, pow_mul]
    apply ih.sqr
    rw [norm_pow]
    simpa using pow_le_pow_left₀ (norm_nonneg z) hz (2^k)

end EffectiveBSD.Executable
