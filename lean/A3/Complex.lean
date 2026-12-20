/-
Copyright (c) 2026 MINGZE GAO. Released under the Apache 2.0 license.
-/
/-
Gaussian rationals and finite iteration in the computability API.
-/
import A3.Rational

namespace EffectiveBSD.A3

abbrev CQ := RC × RC

namespace CQ

noncomputable def val (z : CQ) : ℂ := ⟨RC.val z.1, RC.val z.2⟩

def ofNat (a : ℕ) : CQ := (RC.ofNat a, RC.ofNat 0)

def invNat (a : ℕ) : CQ := (RC.invNat a, RC.ofNat 0)

def imag : CQ := (RC.ofNat 0, RC.ofNat 1)

def neg (z : CQ) : CQ := (RC.neg z.1, RC.neg z.2)

def add (z w : CQ) : CQ := (RC.add z.1 w.1, RC.add z.2 w.2)

def mul (z w : CQ) : CQ :=
  (RC.add (RC.mul z.1 w.1) (RC.neg (RC.mul z.2 w.2)),
    RC.add (RC.mul z.1 w.2) (RC.mul z.2 w.1))

def size (z : CQ) : ℕ := RC.size z.1 + RC.size z.2

@[simp] theorem val_ofNat (a : ℕ) : val (ofNat a) = a := by
  apply Complex.ext <;> simp [val, ofNat]

@[simp] theorem val_invNat (a : ℕ) : val (invNat a) = (a : ℂ)⁻¹ := by
  rw [← Complex.ofReal_natCast, ← Complex.ofReal_inv]
  apply Complex.ext <;> simp [val, invNat]

@[simp] theorem val_imag : val imag = Complex.I := by apply Complex.ext <;> simp [val, imag]

@[simp] theorem val_neg (z : CQ) : val (neg z) = -val z := by apply Complex.ext <;> simp [val, neg]

@[simp] theorem val_add (z w : CQ) : val (add z w) = val z + val w := by
  apply Complex.ext <;> simp [val, add]

@[simp] theorem val_mul (z w : CQ) : val (mul z w) = val z * val w := by
  apply Complex.ext <;> simp [val, mul, Complex.mul_re, Complex.mul_im, sub_eq_add_neg]

theorem val_le_size (z : CQ) : ‖val z‖ ≤ (size z : ℝ) := by
  rw [size, Nat.cast_add]
  exact (Complex.norm_le_abs_re_add_abs_im _).trans
    (add_le_add (RC.val_le_size _) (RC.val_le_size _))

theorem comp_ofNat : Computable ofNat := RC.comp_ofNat.pair (.const _)

theorem comp_invNat : Computable invNat := RC.comp_invNat.pair (.const _)

theorem comp_neg : Computable neg :=
  (RC.comp_neg.comp .fst).pair (RC.comp_neg.comp .snd)

theorem comp_size : Computable size := nadd (RC.comp_size.comp .fst) (RC.comp_size.comp .snd)

theorem comp_add : Computable₂ add :=
  (RC.comp_add.comp (Computable.fst.comp .fst) (Computable.fst.comp .snd)).pair
    (RC.comp_add.comp (Computable.snd.comp .fst) (Computable.snd.comp .snd))

theorem comp_mul : Computable₂ mul := by
  have a : Computable (fun x : CQ × CQ => x.1.1) := Computable.fst.comp .fst
  have b : Computable (fun x : CQ × CQ => x.1.2) := Computable.snd.comp .fst
  have c : Computable (fun x : CQ × CQ => x.2.1) := Computable.fst.comp .snd
  have d : Computable (fun x : CQ × CQ => x.2.2) := Computable.snd.comp .snd
  exact (RC.comp_add.comp (RC.comp_mul.comp a c) (RC.comp_neg.comp (RC.comp_mul.comp b d))).pair
    (RC.comp_add.comp (RC.comp_mul.comp a d) (RC.comp_mul.comp b c))

variable {α : Type} [Primcodable α]

def fold {γ : Type} (op : γ → γ → γ) (init : γ) (f : ℕ → γ) (n : ℕ) : γ :=
  Nat.rec (motive := fun _ => γ) init (fun k z => op z (f k)) n

set_option maxHeartbeats 1200000 in
theorem comp_fold {γ : Type} [Primcodable γ] {op : γ → γ → γ} {init : γ} {f : α × ℕ → γ} {n : α → ℕ}
    (hop : Computable₂ op) (hf : Computable f) (hn : Computable n) :
    Computable (fun x => fold op init (fun k => f (x, k)) (n x)) := by
  have h : Computable₂ (fun (x : α) (q : ℕ × γ) => op q.2 (f (x, q.1))) :=
    hop.comp (Computable.snd.comp .snd) (hf.comp (Computable.fst.pair (Computable.fst.comp .snd)))
  refine (Computable.nat_rec hn (.const init) h).of_eq ?_
  intro x
  rfl

theorem val_sum (f : ℕ → CQ) (n : ℕ) :
    val (fold add (ofNat 0) f n) = ∑ k ∈ Finset.range n, val (f k) := by
  induction n with
  | zero => simp [fold]
  | succ n ih => rw [Finset.sum_range_succ, ← ih, ← val_add]; rfl

theorem val_prod (f : ℕ → CQ) (n : ℕ) :
    val (fold mul (ofNat 1) f n) = ∏ k ∈ Finset.range n, val (f k) := by
  induction n with
  | zero => simp [fold]
  | succ n ih => rw [Finset.prod_range_succ, ← ih, ← val_mul]; rfl

def pow (z : CQ) (n : ℕ) : CQ := fold mul (ofNat 1) (fun _ => z) n

@[simp] theorem val_pow (z : CQ) (n : ℕ) : val (pow z n) = val z ^ n := by
  rw [pow, val_prod]
  simp

theorem comp_pow : Computable₂ pow :=
  comp_fold (init := ofNat 1) (f := fun x : (CQ × ℕ) × ℕ => x.1.1)
    comp_mul (Computable.fst.comp .fst) .snd

end CQ

end EffectiveBSD.A3
