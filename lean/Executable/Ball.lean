/-
Copyright (c) 2026 MINGZE GAO. Released under the Apache 2.0 license.
-/
/-
Executable disks in the complex plane.  The implementation uses normalized
rationals. All uses of ℝ and ℂ are in erased specifications or proofs.
-/
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

open Filter Topology

namespace EffectiveBSD.Executable

abbrev G := ℚ × ℚ
abbrev Disk := G × ℚ

noncomputable def val (z : G) : ℂ := ⟨z.1, z.2⟩
def size (z : G) : ℚ := |z.1| + |z.2|
def mul (x y : G) : G := (x.1*y.1 - x.2*y.2, x.1*y.2 + x.2*y.1)
def div (x : G) (r : ℚ) : G := (x.1 / r, x.2 / r)

@[simp] theorem val_zero : val 0 = 0 := by apply Complex.ext <;> simp [val]

@[simp] theorem val_add (x y : G) : val (x+y) = val x + val y := by
  apply Complex.ext <;> simp [val]

@[simp] theorem val_mul (x y : G) : val (mul x y) = val x * val y := by
  apply Complex.ext <;> simp [val, mul]

@[simp] theorem val_div (x : G) (r : ℚ) : val (div x r) = val x / (r : ℂ) := by
  rw [div_eq_mul_inv, ← Rat.cast_inv]
  apply Complex.ext <;> simp only [val, div, Complex.mul_re, Complex.mul_im,
    Complex.ratCast_re, Complex.ratCast_im, mul_zero, sub_zero, zero_add,
    Rat.cast_div] <;> simp [div_eq_mul_inv]

theorem val_mk (a b : ℚ) : val (a,b) = (a : ℂ) + (b : ℂ) * Complex.I := by
  apply Complex.ext <;> simp [val]

theorem norm_val (z : G) : ‖val z‖ ≤ (size z : ℝ) := by
  simpa [val, size] using Complex.norm_le_abs_re_add_abs_im (val z)

def scale (c : G) (b : Disk) : Disk :=
  if c = 0 then 0 else (mul c b.1, size c * b.2)

/-- A stream encloses the target at every stage, with radii tending to zero. -/
structure Represents (z : ℂ) (b : ℕ → Disk) : Prop where
  err : ∀ s, ‖z - val (b s).1‖ ≤ ((b s).2 : ℝ)
  lim : Tendsto (fun s => ((b s).2 : ℝ)) atTop (𝓝 0)

namespace Represents

variable {z w : ℂ} {b d : ℕ → Disk}

theorem zero : Represents 0 (fun _ => 0) :=
  ⟨fun _ => by simp, by simp⟩

theorem of_eq (hb : Represents z b) (h : z = w) : Represents w b := h ▸ hb

theorem add (hb : Represents z b) (hd : Represents w d) :
    Represents (z+w) (fun s => b s + d s) := by
  constructor
  · intro s
    simp only [Prod.fst_add, Prod.snd_add, val_add, add_sub_add_comm, Rat.cast_add]
    exact (norm_add_le _ _).trans (add_le_add (hb.err s) (hd.err s))
  · simpa using hb.lim.add hd.lim

theorem scale (hb : Represents z b) (c : G) :
    Represents (val c * z) (fun s => Executable.scale c (b s)) := by
  by_cases hc : c = 0
  · simpa [hc, Executable.scale] using zero
  simp only [Executable.scale, hc, ↓reduceIte]
  constructor
  · intro s
    rw [val_mul, ← mul_sub, norm_mul, Rat.cast_mul]
    exact mul_le_mul (norm_val c) (hb.err s) (norm_nonneg _) ((norm_nonneg _).trans (norm_val c))
  · simpa using hb.lim.const_mul (size c : ℝ)

theorem sum {α : Type} (I : Finset α) {f : α → ℂ} {g : α → ℕ → Disk}
    (h : ∀ i, Represents (f i) (g i)) :
    Represents (∑ i ∈ I, f i) (fun s => ∑ i ∈ I, g i s) := by
  classical
  induction I using Finset.induction_on with
  | empty => simpa using zero
  | @insert a I ha ih =>
    simp only [Finset.sum_insert ha]
    exact (h a).add ih

end Represents

end EffectiveBSD.Executable
