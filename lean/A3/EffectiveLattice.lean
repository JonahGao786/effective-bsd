/-
Copyright (c) 2026 MINGZE GAO. Released under the Apache 2.0 license.
-/
/-
The lattice sums are computably approximable. The finite cutoff explicitly
encodes the two signed coordinates by shifts of bounded natural numbers.
-/
import A3.Elementary
import A3.Integral

open ZInQ.Contrib.HeckeFE

namespace EffectiveBSD.A3

abbrev Window (α : Type) := ((α × ℕ) × ℕ) × ℕ

variable {α : Type} [Primcodable α]

def point (w : Window α) : Lattice :=
  ((w.1.2 : ℤ) - w.1.1.2, (w.2 : ℤ) - w.1.1.2)

def base (w : Window α) : α := w.1.1.1

theorem comp_base : Computable (base : Window α → α) :=
  Computable.fst.comp (Computable.fst.comp .fst)

theorem Approx.lattice {F : α → Lattice → ℂ}
    (hF : Approx (fun w : Window α => F (base w) (point w)))
    {B : α → ℕ} (hB : Computable B)
    (hb : ∀ x p, ‖F x p‖ ≤ (B x : ℝ) * weight p ^ 2) :
    Approx (fun x => ∑' p, F x p) := by
  have hwidth : Computable (fun x : α × ℕ => 2*x.2+1) :=
    nadd (nmul (.const 2) .snd) (.const 1)
  have hsum : Approx (fun x : α × ℕ => ∑ p ∈ square x.2, F x.1 p) := by
    refine (Approx.sum_range (Approx.sum_range hF (hwidth.comp .fst)) hwidth).of_eq ?_
    intro x
    exact sum_square x.2 (F x.1)
  have ha : Computable (fun x : α × ℕ => 9 * B x.1) := nmul (.const 9) (hB.comp .fst)
  have hden : Computable (fun x : α × ℕ => (2 : ℕ) ^ x.2) := npow (.const 2) .snd
  refine Approx.of_limit hsum ha hden (fun _ => by positivity) (fun x n => ?_) (fun x m => ?_)
  · push_cast
    exact lattice_tail (Nat.cast_nonneg _) (hb x) n
  · exact ⟨9 * B x * (m+1), Nat.lt_two_pow_self.le⟩

theorem approx_coord_one :
    Approx (fun w : Window α => ((point w).1 : ℂ)) := by
  have h1 : Computable (fun w : Window α => w.1.2) := Computable.snd.comp .fst
  have hn : Computable (fun w : Window α => w.1.1.2) :=
    Computable.snd.comp (Computable.fst.comp .fst)
  simpa [point] using (Approx.ofNat h1).sub (Approx.ofNat hn)

theorem approx_coord_two :
    Approx (fun w : Window α => ((point w).2 : ℂ)) := by
  have h2 : Computable (fun w : Window α => w.2) := .snd
  have hn : Computable (fun w : Window α => w.1.1.2) :=
    Computable.snd.comp (Computable.fst.comp .fst)
  simpa [point] using (Approx.ofNat h2).sub (Approx.ofNat hn)

theorem approx_shift {m i : α → ℕ} (hm : Computable m) (hi : Computable i) :
    Approx (fun x => (shift (m x) (i x) : ℂ)) := by
  have hn := nadd hm (.const 1)
  refine ((Approx.ofNat (nmod hi hn)).divNat hn).of_eq ?_
  intro x
  simp [shift]

def absDiff (a b : ℕ) : ℕ := (a-b) + (b-a)

theorem natAbs_sub (a b : ℕ) : ((a : ℤ) - b).natAbs = absDiff a b := by
  unfold absDiff
  omega

theorem scaled_abs (m i n k : ℕ) :
    (scaled m i ((n : ℤ) - k)).natAbs =
      absDiff ((m + 1) * n + i % (m + 1)) ((m + 1) * k) := by
  rw [← natAbs_sub]
  unfold scaled
  congr 1
  push_cast
  ring

theorem comp_scaled_abs {m i n k : α → ℕ} (hm : Computable m) (hi : Computable i)
    (hn : Computable n) (hk : Computable k) :
    Computable (fun x => (scaled (m x) (i x) ((n x : ℤ) - k x)).natAbs) := by
  have hM := nadd hm (.const 1)
  have ha := nadd (nmul hM hn) (nmod hi hM)
  have hb := nmul hM hk
  exact (nadd (nsub ha hb) (nsub hb ha)).of_eq (fun x => (scaled_abs _ _ _ _).symm)

theorem comp_latticeNorm {m i j : Window α → ℕ} (hm : Computable m) (hi : Computable i)
    (hj : Computable j) :
    Computable (fun w => latticeNorm (m w) (i w) (j w) (point w)) := by
  have hn : Computable (fun w : Window α => w.1.1.2) :=
    Computable.snd.comp (Computable.fst.comp .fst)
  exact nadd (npow (comp_scaled_abs hm hi (Computable.snd.comp .fst) hn) (.const 2))
    (npow (comp_scaled_abs hm hj .snd hn) (.const 2))

/-- Eliminate division by the shifted norm using its exact integral numerator.
This identity also holds at the zero lattice vector. -/
theorem radial_explicit (m i j : ℕ) (p : Lattice) :
    radial (shift m i) (shift m j) p =
      (gz (shift m i) (shift m j) p * ((m : ℂ) + 1) ^ 2 /
        (latticeNorm m i j p : ℂ)) *
        Complex.exp (-(Real.pi : ℂ) * (gq (shift m i) (shift m j) p : ℂ)) := by
  have hN := congrArg (fun x : ℝ => (x : ℂ)) (latticeNorm_cast m i j p)
  simp only [Complex.ofReal_natCast, Complex.ofReal_mul, Complex.ofReal_pow, Complex.ofReal_add,
    Complex.ofReal_one] at hN
  have hm : ((m : ℂ) + 1) ^ 2 ≠ 0 := pow_ne_zero _ (by exact_mod_cast Nat.succ_ne_zero m)
  rw [radial, Complex.ofReal_exp, Complex.ofReal_mul, Complex.ofReal_neg, hN,
    mul_comm (((m : ℂ) + 1) ^ 2), mul_div_mul_right _ _ hm]

theorem approx_radial {m i j : Window α → ℕ} (hm : Computable m) (hi : Computable i)
    (hj : Computable j) :
    Approx (fun w => radial (shift (m w) (i w)) (shift (m w) (j w)) (point w)) := by
  have hx := approx_coord_one.add (approx_shift hm hi)
  have hy := approx_coord_two.add (approx_shift hm hj)
  have hz := hx.add (hy.mul Approx.imag)
  have hq : Approx (fun w => (gq (shift (m w) (i w)) (shift (m w) (j w)) (point w) : ℂ)) := by
    refine ((hx.pow (.const 2)).add (hy.pow (.const 2))).of_eq ?_
    intro w
    simp [gq]
  have hM := ((Approx.ofNat hm).add Approx.one).pow (.const 2)
  have hn := comp_latticeNorm hm hi hj
  refine (((hz.mul hM).divNat hn).mul (Approx.pi.neg.mul hq).exp).of_eq ?_
  intro w
  exact (radial_explicit _ _ _ _).symm

theorem approx_dual {m i j : Window α → ℕ} (hm : Computable m) (hi : Computable i)
    (hj : Computable j) :
    Approx (fun w => dualTerm (shift (m w) (i w)) (shift (m w) (j w)) (point w)) := by
  have hphase : Approx (fun w => ech (shift (m w) (i w)) (shift (m w) (j w)) (point w)) := by
    have ha := (approx_shift hm hi).mul approx_coord_one
    have hb := (approx_shift hm hj).mul approx_coord_two
    refine ((((Approx.constNat 2).mul Approx.pi).mul Approx.imag).mul (ha.add hb)).exp.of_eq ?_
    intro w
    simp [ech]
  have hR : Approx (fun w : Window α => radial 0 0 (point w)) := by
    simpa only [shift_zero] using approx_radial (α := α)
      (Computable.const 0) (Computable.const 0) (Computable.const 0)
  exact (Approx.imag.neg.mul hphase).mul hR

theorem approx_block {m i j : α → ℕ} (hm : Computable m) (hi : Computable i) (hj : Computable j) :
    Approx (fun x => (Real.pi : ℂ) *
      gaussLambda (shift (m x) (i x)) (shift (m x) (j x)) 1) := by
  have hr : Approx (fun x => ∑' p, radial (shift (m x) (i x)) (shift (m x) (j x)) p) := by
    refine Approx.lattice (F := fun x => radial (shift (m x) (i x)) (shift (m x) (j x)))
      (approx_radial (hm.comp comp_base) (hi.comp comp_base) (hj.comp comp_base))
      (nmul (.const 256) (nadd hm (.const 1))) ?_
    intro x p
    push_cast
    exact radial_decay _ _ _ _
  have hd : Approx (fun x => ∑' p, dualTerm (shift (m x) (i x)) (shift (m x) (j x)) p) := by
    refine Approx.lattice (F := fun x => dualTerm (shift (m x) (i x)) (shift (m x) (j x)))
      (approx_dual (hm.comp comp_base) (hi.comp comp_base) (hj.comp comp_base))
      (.const 256) ?_
    intro x p
    push_cast
    exact dualTerm_decay _ _ _
  exact (hr.add hd).of_eq fun x => (gaussLambda_central _ _ _).symm

end EffectiveBSD.A3
