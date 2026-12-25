/-
Copyright (c) 2026 MINGZE GAO. Released under the Apache 2.0 license.
-/
/-
The four doubling maps never hit a root from a regular abscissa. For the
two nonzero roots this follows by taking the valuation at five.
-/
import EffectiveBSD.Angles.Valuation
import EffectiveBSD.Angles.Curve

namespace EffectiveBSD.Angles

open WeierstrassCurve

variable {a b n : ℕ} {x y : ℚ}

theorem Four.ten (h : Four a b) : (a:ℚ)+b = 10 := by
  exact_mod_cast (show a+b = 10 by unfold Four at h; omega)

theorem Four.not_five (h : Four a b) : ¬5 ∣ a ∧ ¬5 ∣ b := by
  unfold Four at h
  omega

private theorem nonsquare_ten {m : ℕ} (hm : 0 < m) (h5 : ¬5 ∣ m) (x : ℚ) :
    x^2 ≠ (m:ℚ)*10 := by
  let _ : Fact (Nat.Prime 5) := ⟨by decide⟩
  have h : padicValRat 5 ((m:ℚ)*10) = 1 := by
    rw [padicValRat.mul (by positivity) (by norm_num), padicValRat.of_nat,
      padicValNat.eq_zero_of_not_dvd h5,
      show (10:ℚ) = ((5:ℕ):ℚ)*((2:ℕ):ℚ) by norm_num,
      padicValRat.mul (by norm_num) (by norm_num),padicValRat.self (by norm_num),
      padicValRat.of_nat, padicValNat.eq_zero_of_not_dvd (by decide : ¬5 ∣ 2)]
    norm_num
  intro he
  rw [← he, padicValRat.pow] at h
  push_cast at h
  omega

theorem dup_regular (h : Four a b) (hx : regular a b x) :
    regular a b (dup a b x) := by
  obtain ⟨ha,hb⟩ := h.positive
  have hden : 4*x*(x-(a:ℚ))*(x+b) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) hx.1) hx.2.1) hx.2.2
  unfold regular dup
  refine ⟨div_ne_zero (by positivity) hden, ?_, ?_⟩
  · intro ht
    have he := (div_eq_iff hden).mp (sub_eq_zero.mp ht)
    have hz : ((x-a)^2-(a:ℚ)*((a:ℚ)+b))^2 = 0 := by linear_combination he
    have hs := sub_eq_zero.mp ((pow_eq_zero_iff two_ne_zero).mp hz)
    rw [h.ten] at hs
    exact nonsquare_ten ha h.not_five.1 _ hs
  · intro ht
    have he := (div_eq_iff hden).mp (eq_neg_of_add_eq_zero_left ht)
    have hz : ((x+b)^2-(b:ℚ)*((a:ℚ)+b))^2 = 0 := by linear_combination he
    have hs := sub_eq_zero.mp ((pow_eq_zero_iff two_ne_zero).mp hz)
    rw [h.ten] at hs
    exact nonsquare_ten hb h.not_five.2 _ hs

theorem normalized_regular (hn : 0 < n) (hp : (E a b n).toAffine.Nonsingular x y) :
    y ≠ 0 ↔ regular a b (x/n) := by
  have hn' : (n:ℚ) ≠ 0 := by positivity
  have he : x/n*(x/n-(a:ℚ))*(x/n+b) = y^2/n^3 := by
    rw [equation_iff.mp hp.1]
    field_simp
  unfold regular
  rw [← and_assoc, ← mul_ne_zero_iff, ← mul_ne_zero_iff, he]
  simp [hn']

theorem normalized_double (hn : 0 < n) (hp : (E a b n).toAffine.Nonsingular x y)
    (hy : y ≠ 0) :
    ∃ x' y', ∃ hp' : (E a b n).toAffine.Nonsingular x' y',
      Affine.Point.some x y hp + Affine.Point.some x y hp = Affine.Point.some x' y' hp' ∧
        x' / n = dup a b (x/n) := by
  have hn' : (n:ℚ) ≠ 0 := by positivity
  have he := equation_iff.mp hp.1
  have hneg : y ≠ (E a b n).toAffine.negY x y := by
    simp only [Affine.negY]
    intro e
    exact hy (by linear_combination e / 2)
  refine ⟨_,_,Affine.nonsingular_add hp hp (fun h => hneg h.right),
    Affine.Point.add_self_of_Y_ne hneg,?_⟩
  have hs : (E a b n).toAffine.slope x x y y =
      (3*x^2 + 2*((b:ℚ)-a)*n*x - a*b*n^2) / (2*y) := by
    rw [Affine.slope_of_Y_ne rfl hneg]
    simp only [Affine.negY]
    congr 1 <;> ring
  have hden : 4*(x/n)*(x/n-(a:ℚ))*(x/n+b) = 4*y^2/n^3 := by
    rw [he]
    field_simp
  rw [hs, dup, hden]
  simp only [Affine.addX]
  field_simp
  rw [he]
  ring

end EffectiveBSD.Angles
