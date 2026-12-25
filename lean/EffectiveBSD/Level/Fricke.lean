/-
Copyright (c) 2026 MINGZE GAO. Released under the Apache 2.0 license.
-/

import EffectiveBSD.Level.Character

/-!
# Exact order of the lower character

At a prime whose square divides the level, every coefficient indexed
by a multiple of the prime vanishes. Fricke transports this vanishing
to the average of lower translates. The resulting first-coefficient
character is primitive when the modulus is a power of the prime.
-/

noncomputable section

namespace EffectiveBSD.Level

open CongruenceSubgroup UpperHalfPlane
open OAI.NumberTheory.Transcendence.MixedTate.Modular
open OAI.NumberTheory.RankCircuits.XL.Classic
open scoped MatrixGroups ModularForm

open Matrix

variable {N T m p s : ℕ} {A : Atlas}

theorem vanishing (hA : A.StrongAt N) (q : Nat.Primes) (hd : q.val^2 ∣ N)
    (n : ℕ) (hn : q.val ∣ n) : A.coeff n = 0 := by
  have he := (q.prop.pow_dvd_iff_le_factorization hA.pos.ne').mp hd
  have hg : ¬ A.good q := by rw [hA.good]; omega
  have ht : A.trace q = 0 := by
    by_contra h
    have := (hA.bad q hg).mp h
    omega
  obtain ⟨k, rfl⟩ := hn
  simp [A.coeff_rec, ht, Atlas.det, hg]

theorem lower_W (hN : N = T*s*p) (h : 0 < N) (hp : 0 < p) (b : ℕ) :
    lower ((T : ℤ) * ((s*b : ℕ) : ℤ)) * W N = W N * Umat (-(b : ℚ)/p) := by
  have hp' : (p : ℚ) ≠ 0 := by positivity
  apply Units.ext
  rw [Units.val_mul, Units.val_mul, val_lower, val_W h, val_U, mul_fin_two, mul_fin_two, hN]
  push_cast
  apply congr_two <;> field_simp <;> ring

theorem sum_move_zero [NeZero p] {f : ℍ → ℂ} {c : ℕ → ℂ}
    (hN : N = T*s*p) (h : 0 < N) (hf : HasQ 1 (f ∣[(2 : ℤ)] W N) c)
    (hc : ∀ n : ℕ, p ∣ n → c n = 0) :
    ∑ b : ZMod p, move T f (s*b.val) = 0 := by
  have he : selectQ 2 (0 : ZMod p) (f ∣[(2 : ℤ)] W N) = 0 := by
    refine (hf.select 2 (0 : ZMod p)).ext (HasQ.zero _) fun n => ?_
    split
    · exact hc n ((ZMod.natCast_eq_zero_iff ..).mp ‹_›)
    · rfl
  simp only [selectQ, zero_mul, neg_zero, AddChar.map_zero_eq_one, one_smul] at he
  have hs := (smul_eq_zero.mp he).resolve_left (inv_ne_zero (NeZero.ne (p:ℂ)))
  apply (SlashAction.slash_eq_zero_iff (2 : ℤ) (W N) _).mp
  rw [SlashAction.sum_slash]
  let g (b : ZMod p) := (f ∣[(2 : ℤ)] W N) ∣[(2 : ℤ)] Umat (b.val/p)
  refine (Finset.sum_congr rfl (g := fun b => g (-b)) ?_).trans
    ((Equiv.sum_comp (Equiv.neg (ZMod p)) g).trans hs)
  intro b _
  rw [move, ← SlashAction.slash_mul, lower_W hN h (NeZero.pos p), SlashAction.slash_mul]
  have ha := hf.translate (d := p) 2 (-(b.val : ℤ))
  simp only [Int.cast_neg, Int.cast_natCast, ZMod.natCast_zmod_val] at ha
  exact ha.ext (hf.shift 2 (-b)) fun _ => rfl

theorem sum_move_zero_of_fricke [NeZero p] {f : ℍ → ℂ}
    (hN : N = T*s*p) (h : 0 < N)
    (hf : Score f (fun n => (A.coeff n : ℂ)))
    (he : fricke N f = f ∨ fricke N f = -f)
    (hc : ∀ n : ℕ, p ∣ n → A.coeff n = 0) :
    ∑ b : ZMod p, move T f (s*b.val) = 0 := by
  have hF : HasQ 1 f (fun n => (A.coeff n : ℂ)) := hf
  obtain ⟨z, hz⟩ : ∃ z : ℂ, f ∣[(2 : ℤ)] W N = z • f := by
    rcases he with he|he
    · exact ⟨1, (show f ∣[(2 : ℤ)] W N = f from he).trans (one_smul ℂ f).symm⟩
    · exact ⟨-1, (show f ∣[(2 : ℤ)] W N = -f from he).trans (neg_one_smul ℂ f).symm⟩
  refine sum_move_zero (c := fun n => z * (A.coeff n : ℂ)) hN h ?_ ?_
  · rw [hz]
    exact hF.smul z
  · intro n hn
    rw [hc n hn, Int.cast_zero, mul_zero]

theorem primitive_of_prime_power {ζ : ℂ} {k : ℕ} (hp : p.Prime)
    (hz : ζ^(p^(k+1)) = 1) (hne : ζ^(p^k) ≠ 1) :
    IsPrimitiveRoot ζ (p^(k+1)) := by
  apply IsPrimitiveRoot.iff_orderOf.mpr
  obtain ⟨r, hr, he⟩ := (Nat.dvd_prime_pow hp).mp (orderOf_dvd_of_pow_eq_one hz)
  rw [he]
  by_cases h : r ≤ k
  · have hd : orderOf ζ ∣ p^k := he.symm ▸ pow_dvd_pow p h
    exact (hne (orderOf_dvd_iff_pow_eq_one.mp hd)).elim
  · rw [show r = k+1 by omega]

theorem lower_primitive [NeZero N] (hA : A.StrongAt N)
    {F : CuspForm (Gamma0 N) 2} (h : Score F (fun n => (A.coeff n : ℂ)))
    (he : fricke N F = F ∨ fricke N F = -(F : ℍ → ℂ))
    (q : Nat.Primes) (k : ℕ) (hT : N = T*q.val^(k+1)) (ht : (q.val^(k+1))^2 ∣ T) :
    IsPrimitiveRoot (notes T F 1 1) (q.val^(k+1)) := by
  have hm : 1 < q.val^(k+1) := one_lt_pow₀ q.prop.one_lt (by omega)
  let _ : NeZero q.val := ⟨q.prop.ne_zero⟩
  let _ : NeZero (q.val^(k+1)) := ⟨(zero_lt_one.trans hm).ne'⟩
  refine primitive_of_prime_power q.prop (notes_period h hT ht hm) ?_
  intro h1
  have hN : N = T*q.val^k*q.val := by rw [hT, pow_succ, mul_assoc]
  have hsq : q.val^2 ∣ N := by
    rw [hT]
    exact dvd_mul_of_dvd_left ((pow_dvd_pow_of_dvd
      (dvd_pow_self q.val (by omega : k+1 ≠ 0)) 2).trans ht) _
  have hu := sum_move_zero_of_fricke hN hA.pos h he (vanishing hA q hsq)
  have hs := HasQ.sum (s := Finset.univ) (fun (b : ZMod q.val) _ =>
    hasQ_move F (square_dvd hT ht) (q.val^k * b.val))
  rw [hu] at hs
  have hz := hs.coeff_zero one_pos 1
  have hh (b : ZMod q.val) : notes T F (q.val^k * b.val) 1 = 1 := by
    rw [notes_pow h hT ht hm, pow_mul, h1, one_pow]
  have hn : (q.val : ℂ) ≠ 0 := by exact_mod_cast q.prop.ne_zero
  exact hn (by simpa [hh, ZMod.card] using hz)

end EffectiveBSD.Level
