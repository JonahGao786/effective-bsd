/-
Copyright (c) 2026 MINGZE GAO. Released under the Apache 2.0 license.
-/

import EffectiveBSD.Level.Operators
import EffectiveBSD.Level.Square
import OAI.NumberTheory.Transcendence.MixedTate.Modular.Series

/-!
# The prime recurrence for the coefficients of lower translates

Everything follows from the Fourier expansion and Γ₀(N) invariance at the
given level. We use no newform classification or multiplicity-one input.
-/

noncomputable section

namespace EffectiveBSD.Level

open CongruenceSubgroup UpperHalfPlane
open OAI.NumberTheory.Transcendence.MixedTate.Modular
open OAI.NumberTheory.RankCircuits.XL.Classic
open scoped MatrixGroups ModularForm

variable {N T : ℕ} {f : ℍ → ℂ} {c : ℕ → ℂ}

theorem hasQ_firstPart (h : HasQ 1 f c) {q : ℕ} (hq : 0 < q) :
    HasQ 1 (firstPart q f) (fun n => c (q*n)) := by
  simpa [firstPart] using h.sum_B 2 (one_pos (α := ℕ)) hq

theorem hasQ_secondPart (h : HasQ 1 f c) {q : ℕ} (hq : 0 < q) (d : ℂ) :
    HasQ 1 (secondPart q d f) (fun n => if q ∣ n then d * c (n/q) else 0) := by
  have hq' : (q : ℂ) ≠ 0 := by exact_mod_cast hq.ne'
  refine ((h.slash_Vmat 2 hq).smul (d/q)).congr fun n => ?_
  rw [show (2 : ℤ)-1 = 1 by rfl, zpow_one, ← mul_assoc, div_mul_cancel₀ _ hq']
  split <;> simp

variable {A : Atlas}

theorem score_operator (h : Score f (fun n => (A.coeff n : ℂ))) (q : Nat.Primes) :
    firstPart q.val f + secondPart q.val (A.det q : ℂ) f = (A.trace q : ℂ) • f := by
  have hf : HasQ 1 f (fun n => (A.coeff n : ℂ)) := h
  refine ((hasQ_firstPart hf q.prop.pos).add (hasQ_secondPart hf q.prop.pos _)).ext
    (hf.smul _) fun n => ?_
  rw [A.coeff_rec]
  split <;> push_cast <;> ring

def notes (T : ℕ) (f : ℍ → ℂ) (x : ℕ) : ℕ → ℂ := coeff (move T f x)

variable [NeZero N] {F : CuspForm (Gamma0 N) 2}

theorem hasQ_move (F : CuspForm (Gamma0 N) 2) (hd : N ∣ T^2) (x : ℕ) :
    HasQ 1 (move T F x) (notes T F x) := by
  have hg : Global 2 F := of_gamma1 (forgetLevel (Gamma1_in_Gamma0 N) F)
  have hm : Global 2 (move T F x) := hg.slash _
  exact hasQ (hm.bundle (move_inv (invAt F) hd x))

theorem notes_rec (h : Score F (fun n => (A.coeff n : ℂ))) (hd : N ∣ T^2)
    (q : Nat.Primes) (n x : ℕ) :
    notes T F (q.val^2*x) (q.val*n) = A.trace q * notes T F (q.val*x) n -
      if q.val ∣ n then A.det q * notes T F x (n/q.val) else 0 := by
  have hu := hasQ_firstPart (hasQ_move F hd (q.val^2*x)) q.prop.pos
  have hv := hasQ_secondPart (hasQ_move F hd x) q.prop.pos (A.det q : ℂ)
  have hs := hu.add hv
  rw [move_operator (invAt F) hd q.prop.pos (score_operator h q) x] at hs
  exact eq_sub_iff_add_eq.mpr (hs.unique
    ((hasQ_move F hd (q.val*x)).smul (A.trace q : ℂ)) one_pos n)

theorem notes_square (h : Score F (fun n => (A.coeff n : ℂ))) (hd : N ∣ T^2)
    {n : ℕ} (hn : 0 < n) (x : ℕ) :
    notes T F (n^2*x) n = A.coeff n * notes T F (n*x) 1 :=
  transport A (notes T F) (notes_rec h hd) hn x

end EffectiveBSD.Level
