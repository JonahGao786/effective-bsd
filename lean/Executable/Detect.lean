/-
Copyright (c) 2026 MINGZE GAO. Released under the Apache 2.0 license.
-/
/-
A certified, executable central-value exclusion. Geometric truncation and
rational rounding use independent indices, so the convergence proof never
assumes a uniform rate for the growing finite sums.
-/
import Executable.Finite

open Filter Topology

namespace EffectiveBSD.Executable

open A3 ZInQ OAI.NumberTheory.EllipticRank

def tail (d n : ℕ) : ℚ :=
  36 * (modulus d : ℚ) * ((modulus d : ℚ) + 1) / 2 ^ (2*n^2)

def enclosure (d n s : ℕ) : Disk :=
  let b := finiteDisk d n s
  (b.1, tail d n + b.2)

def excludes (b : Disk) : Bool := decide (b.2 < |b.1.1| ∨ b.2 < |b.1.2|)

theorem tail_lim (d : ℕ) : Tendsto (fun n => (tail d n : ℝ)) atTop (𝓝 0) := by
  have hn : Tendsto (fun n : ℕ => 2*n^2) atTop atTop := by
    refine tendsto_atTop_mono (f := fun n : ℕ => n) ?_ tendsto_id
    intro n
    nlinarith [Nat.le_mul_self n]
  have ht := ((tendsto_pow_atTop_nhds_zero_of_lt_one
    (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)).comp hn).const_mul
    (36 * (modulus d : ℝ) * ((modulus d : ℝ) + 1))
  simpa [tail, Function.comp_apply, div_pow, div_eq_mul_inv] using ht

theorem enclosure_err {d : ℕ} (hsq : Squarefree d) {F : ℂ → ℂ}
    (hF : IsLFunction (shortCurve (-(d : ℚ) ^ 2)) F) (n s : ℕ) :
    ‖F 1 - val (enclosure d n s).1‖ ≤ ((enclosure d n s).2 : ℝ) := by
  refine (norm_sub_le_norm_sub_add_norm_sub _ (finiteValue d n) _).trans ?_
  simp only [enclosure, Rat.cast_add]
  refine add_le_add ?_ ((finiteDisk_rep d n).err s)
  simpa [tail] using central_truncation hsq hF n

theorem excludes_sound {z : ℂ} {b : Disk} (hb : ‖z - val b.1‖ ≤ (b.2 : ℝ))
    (h : excludes b = true) : z ≠ 0 := by
  rintro rfl
  rw [zero_sub, norm_neg] at hb
  have hr : |b.1.1| ≤ b.2 := by
    exact_mod_cast (show |(b.1.1 : ℝ)| ≤ (b.2 : ℝ) from
      (Complex.abs_re_le_norm (val b.1)).trans hb)
  have hi : |b.1.2| ≤ b.2 := by
    exact_mod_cast (show |(b.1.2 : ℝ)| ≤ (b.2 : ℝ) from
      (Complex.abs_im_le_norm (val b.1)).trans hb)
  simp [excludes, not_lt.mpr hr, not_lt.mpr hi] at h

theorem excludes_small {z : ℂ} {b : Disk} (hb : ‖z - val b.1‖ ≤ (b.2 : ℝ))
    (h : 3 * (b.2 : ℝ) < ‖z‖) : excludes b = true := by
  by_contra hh
  have hr : |b.1.1| ≤ b.2 ∧ |b.1.2| ≤ b.2 := by
    simpa [excludes] using hh
  have ht : ‖val b.1‖ ≤ (b.2 : ℝ) + (b.2 : ℝ) :=
    (norm_val b.1).trans (by unfold size; exact_mod_cast add_le_add hr.1 hr.2)
  linarith [norm_le_norm_sub_add z (val b.1)]

/-- Start with a useful first pass but visit every pair in the quadrant. -/
def test (d i : ℕ) : Bool :=
  excludes (enclosure d (i.unpair.1 + 3) (i.unpair.2 + 16))

theorem test_iff {d : ℕ} (hsq : Squarefree d) {F : ℂ → ℂ}
    (hF : IsLFunction (shortCurve (-(d : ℚ) ^ 2)) F) :
    (∃ i, test d i = true) ↔ F 1 ≠ 0 := by
  constructor
  · rintro ⟨i,h⟩
    exact excludes_sound (enclosure_err hsq hF (i.unpair.1 + 3) (i.unpair.2 + 16)) h
  · intro h
    have hz : 0 < ‖F 1‖ / 6 := div_pos (norm_pos_iff.mpr h) (by norm_num)
    obtain ⟨n,hn⟩ := ((tail_lim d).comp (tendsto_add_atTop_nat 3)).eventually
      (gt_mem_nhds hz) |>.exists
    obtain ⟨s,hs⟩ := ((finiteDisk_rep d (n+3)).lim.comp (tendsto_add_atTop_nat 16)).eventually
      (gt_mem_nhds hz) |>.exists
    refine ⟨Nat.pair n s, ?_⟩
    simp only [test, Nat.unpair_pair]
    apply excludes_small (enclosure_err hsq hF _ _)
    change (tail d (n+3) : ℝ) < ‖F 1‖ / 6 at hn
    change ((finiteDisk d (n+3) (s+16)).2 : ℝ) < ‖F 1‖ / 6 at hs
    simp only [enclosure, Rat.cast_add]
    linarith

end EffectiveBSD.Executable
