/-
Copyright (c) 2026 MINGZE GAO. Released under the Apache 2.0 license.
-/
module

public import Mathlib.Algebra.Group.Nat.Units
public import Mathlib.Algebra.Squarefree.Basic
public import Mathlib.Computability.Primrec.Basic
public import Mathlib.Data.Nat.Sqrt

/-!
# Squarefree reduction by bounded search

Search downwards from one more than the integer square root. The extra candidate
makes the scale of zero equal to one, so all functions have a total convention.
For positive input, maximality of the extracted square gives squarefreeness
without a factorization procedure.
-/

@[expose] public section

set_option autoImplicit false

namespace EffectiveBSD

/-- The largest positive integer whose square divides a positive input.
The value at zero is one. -/
def squareScale (n : ℕ) : ℕ :=
  Nat.findGreatest (fun k => k ^ 2 ∣ n) (n.sqrt + 1)

/-- Remove the largest square divisor. The value at zero is zero. -/
def squarefreePart (n : ℕ) : ℕ :=
  n / squareScale n ^ 2

theorem squareScale_pos (n : ℕ) : 0 < squareScale n :=
  Nat.le_findGreatest (P := fun k => k ^ 2 ∣ n) (m := 1)
    (Nat.succ_le_succ (Nat.zero_le _)) (by simp)

theorem squareScale_sq_dvd (n : ℕ) : squareScale n ^ 2 ∣ n :=
  Nat.findGreatest_spec (P := fun k => k ^ 2 ∣ n) (m := 1)
    (Nat.succ_le_succ (Nat.zero_le _)) (by simp)

theorem squarefreePart_mul_sq (n : ℕ) :
    squarefreePart n * squareScale n ^ 2 = n :=
  Nat.div_mul_cancel (squareScale_sq_dvd n)

theorem squarefreePart_pos {n : ℕ} (hn : 0 < n) : 0 < squarefreePart n := by
  have h := squarefreePart_mul_sq n
  exact Nat.pos_of_ne_zero fun hz => by
    rw [hz, Nat.zero_mul] at h
    omega

theorem squareScale_le_sqrt {n : ℕ} (hn : 0 < n) : squareScale n ≤ n.sqrt :=
  Nat.le_sqrt'.mpr (Nat.le_of_dvd hn (squareScale_sq_dvd n))

theorem le_squareScale_of_sq_dvd {n k : ℕ} (hn : 0 < n) (hk : k ^ 2 ∣ n) :
    k ≤ squareScale n :=
  Nat.le_findGreatest (P := fun t => t ^ 2 ∣ n)
    (Nat.le_succ_of_le (Nat.le_sqrt'.mpr (Nat.le_of_dvd hn hk))) hk

theorem squarefree_squarefreePart {n : ℕ} (hn : 0 < n) :
    Squarefree (squarefreePart n) := by
  intro k hk
  have hd : (k * squareScale n) ^ 2 ∣ n := by
    rw [mul_pow]
    exact (mul_dvd_mul (show k ^ 2 ∣ squarefreePart n by rwa [Nat.pow_two])
      (dvd_refl (squareScale n ^ 2))).trans (dvd_of_eq (squarefreePart_mul_sq n))
  have hle : k * squareScale n ≤ 1 * squareScale n := by
    rw [Nat.one_mul]
    exact le_squareScale_of_sq_dvd hn hd
  have h1 := Nat.le_of_mul_le_mul_right hle (squareScale_pos n)
  have h0 : k ≠ 0 := by
    intro he
    rw [he, Nat.zero_mul, zero_dvd_iff] at hk
    exact (squarefreePart_pos hn).ne' hk
  exact Nat.isUnit_iff.mpr (by omega)

@[simp] theorem squareScale_of_squarefree {n : ℕ} (hn : Squarefree n) :
    squareScale n = 1 :=
  Nat.isUnit_iff.mp (hn _ (by simpa only [Nat.pow_two] using squareScale_sq_dvd n))

@[simp] theorem squarefreePart_of_squarefree {n : ℕ} (hn : Squarefree n) :
    squarefreePart n = n := by
  simp [squarefreePart, squareScale_of_squarefree hn]

theorem sq_mod8_of_odd {k : ℕ} (hk : k % 2 = 1) : k ^ 2 % 8 = 1 := by
  rw [Nat.pow_two, Nat.mul_mod]
  have h : k % 8 = 1 ∨ k % 8 = 3 ∨ k % 8 = 5 ∨ k % 8 = 7 := by omega
  rcases h with h | h | h | h <;> rw [h]

theorem squarefreePart_mod8_eq {n : ℕ} (hn : ¬ 4 ∣ n) :
    squarefreePart n % 8 = n % 8 := by
  have ho : squareScale n % 2 = 1 := by
    by_contra he
    have hd : 2 ∣ squareScale n := by omega
    exact hn ((show 4 ∣ squareScale n ^ 2 from pow_dvd_pow_of_dvd hd 2).trans
      (squareScale_sq_dvd n))
  calc
    _ = (squarefreePart n * squareScale n ^ 2) % 8 := by
      rw [Nat.mul_mod, sq_mod8_of_odd ho, Nat.mul_one, Nat.mod_mod]
    _ = _ := by rw [squarefreePart_mul_sq]

/-- The fast library square root has a bounded primitive recursive graph. -/
theorem primrec_natSqrt : Primrec Nat.sqrt := by
  refine Primrec.of_graph ⟨_, Primrec.id, Nat.sqrt_le_self⟩ ?_
  have hg : PrimrecRel fun n k : ℕ => k * k ≤ n ∧ n < (k + 1) * (k + 1) :=
    PrimrecPred.and
      (Primrec.nat_le.comp (Primrec.nat_mul.comp .snd .snd) .fst)
      (Primrec.nat_lt.comp .fst
        (Primrec.nat_mul.comp (Primrec.succ.comp .snd) (Primrec.succ.comp .snd)))
  exact hg.of_eq fun _ _ => Nat.eq_sqrt.symm.trans eq_comm

theorem primrec_squareScale : Primrec squareScale := by
  have hd : PrimrecRel fun n k : ℕ => n % (k * k) = 0 :=
    Primrec.eq.comp (Primrec.nat_mod.comp .fst (Primrec.nat_mul.comp .snd .snd))
      (Primrec.const 0)
  exact Primrec.nat_findGreatest (p := fun n k => k ^ 2 ∣ n)
    (Primrec.succ.comp primrec_natSqrt)
    (hd.of_eq fun _ _ => by rw [Nat.pow_two, Nat.dvd_iff_mod_eq_zero])

theorem primrec_squarefreePart : Primrec squarefreePart := by
  refine (Primrec.nat_div.comp .id
    (Primrec.nat_mul.comp primrec_squareScale primrec_squareScale)).of_eq fun n => ?_
  rw [squarefreePart, Nat.pow_two, id_eq]

end EffectiveBSD
