/-
Copyright (c) 2026 MINGZE GAO. Released under the Apache 2.0 license.
-/
/-
A wider torsion-free criterion for rational angles. Suppose ab is a rational
square and the valuations of a and b at two differ by at most two.
Then no twist in this family has rational torsion outside the subgroup
killed by two. This supplies a separate generalization of the four cases.
-/
import EffectiveBSD.Angles.Orbit

namespace EffectiveBSD.Angles

open CongruentTorsion
local notation "V" => padicValRat 2

variable {a b n : ℕ} {x y c : ℚ}

private theorem no_square_sum_le (hx : x ≠ 0) (hy : y ≠ 0)
    (hl : V x ≤ V y) (hh : V y ≤ V x + 1) (z : ℚ) : z^2 ≠ x^2+y^2 := by
  intro he
  have hv := congrArg (padicValRat 2) he
  rw [v_sq, v_sum_sq hx hy] at hv
  have hz : z ≠ 0 := by
    intro hz
    exact (show 0 < x^2+y^2 by positivity).ne (by simpa [hz] using he)
  have hxy : V y = V x + 1 := by split at hv <;> omega
  have hzx : V z = V x := by split at hv <;> omega
  have hm : (z+x)*(z-x) = y^2 := by linear_combination he
  have hne : (z+x)*(z-x) ≠ 0 := by rw [hm]; exact pow_ne_zero _ hy
  obtain ⟨hp,hn⟩ := mul_ne_zero_iff.mp hne
  have hp' : V z + 1 ≤ V (z+x) := by
    rw [← sub_neg_eq_add z x] at hp ⊢
    exact v_sub_eqval hz (neg_ne_zero.mpr hx) hp (by rw [padicValRat.neg,hzx])
  have hn' := v_sub_eqval hz hx hn hzx
  have htot := congrArg (padicValRat 2) hm
  rw [padicValRat.mul hp hn, v_sq] at htot
  have hsum : (z+x) - -(z-x) = 2*z := by ring
  have hne' : (z+x) - -(z-x) ≠ 0 := by rw [hsum]; exact mul_ne_zero (by norm_num) hz
  have hk := v_sub_eqval hp (neg_ne_zero.mpr hn) hne'
    (by rw [padicValRat.neg]; omega)
  rw [hsum, padicValRat.mul (by norm_num) hz, v_two] at hk
  omega

theorem no_square_sum_close (hx : x ≠ 0) (hy : y ≠ 0)
    (hh : |V x - V y| ≤ 1) (z : ℚ) : z^2 ≠ x^2+y^2 := by
  rw [abs_le] at hh
  rcases le_total (V x) (V y) with h | h
  · exact no_square_sum_le hx hy h (by omega) z
  · rw [add_comm]
    exact no_square_sum_le hy hx h (by omega) z

/-- Sufficient arithmetic conditions for rank alone to decide every twist. -/
structure Balanced (a b : ℕ) (c : ℚ) : Prop where
  ha : 0 < a
  hb : 0 < b
  hc : c ≠ 0
  product : (a:ℚ)*b = c^2
  bound : |V a - V b| ≤ 2

namespace Balanced

theorem valuations (h : Balanced a b c) :
    (V a = V c ∧ V b = V c) ∨
    (V a = V c - 1 ∧ V b = V c + 1) ∨ (V b = V c - 1 ∧ V a = V c + 1) := by
  have ha := h.ha
  have hb := h.hb
  have hv := congrArg (padicValRat 2) h.product
  rw [padicValRat.mul (by positivity) (by positivity),v_sq] at hv
  have hl := abs_le.mp h.bound
  omega

theorem regular_dup (h : Balanced a b c) (hx : regular a b x) :
    regular a b (dup a b x) := by
  have ha := h.ha
  have hb := h.hb
  have hv := h.valuations
  have hden : 4*x*(x-(a:ℚ))*(x+b) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) hx.1) hx.2.1) hx.2.2
  unfold regular dup
  refine ⟨div_ne_zero (by positivity) hden, ?_, ?_⟩
  · intro ht
    have he := (div_eq_iff hden).mp (sub_eq_zero.mp ht)
    have hz : ((x-a)^2-((a:ℚ)^2+a*b))^2 = 0 := by linear_combination he
    have hs := sub_eq_zero.mp ((pow_eq_zero_iff two_ne_zero).mp hz)
    rw [h.product] at hs
    exact no_square_sum_close (x := (a:ℚ)) (by positivity) h.hc (by rw [abs_le]; omega) _ hs
  · intro ht
    have he := (div_eq_iff hden).mp (eq_neg_of_add_eq_zero_left ht)
    have hz : ((x+b)^2-((b:ℚ)^2+a*b))^2 = 0 := by linear_combination he
    have hs := sub_eq_zero.mp ((pow_eq_zero_iff two_ne_zero).mp hz)
    rw [h.product] at hs
    exact no_square_sum_close (x := (b:ℚ)) (by positivity) h.hc (by rw [abs_le]; omega) _ hs


theorem progression (h : Balanced a b c) (hx : regular a b x) :
    V (dup a b x) < min (V x) (V c) ∨
      (V x = V c ∧ V (dup a b x) = V c+1) := by
  have ha := h.ha
  have hb := h.hb
  have ha' : (a:ℚ) ≠ 0 := by positivity
  have hb' : (b:ℚ) ≠ 0 := by positivity
  have ht : x^2+c^2 ≠ 0 := by have := h.hc; positivity
  obtain ⟨h0,h1,h2⟩ := hx
  have hu : 4*x ≠ 0 := mul_ne_zero (by norm_num) h0
  have he : V (dup a b x) = 2*V (x^2+c^2) - 2 - V x - V (x-a) - V (x+b) := by
    rw [dup, h.product, padicValRat.div (pow_ne_zero 2 ht) (mul_ne_zero (mul_ne_zero hu h1) h2),
      v_sq, padicValRat.mul (mul_ne_zero hu h1) h2, padicValRat.mul hu h1,
      padicValRat.mul (by norm_num) h0, v_four]
    ring
  rw [v_sum_sq h0 h.hc] at he
  have hstrict : V x = V a → V x + 1 ≤ V (x-a) := v_sub_eqval h0 ha' h1
  rw [sub_eq_add_neg x (a:ℚ)] at h1 he hstrict
  have hl := padicValRat.min_le_padicValRat_add (p := 2) h1
  have hr := padicValRat.min_le_padicValRat_add (p := 2) h2
  have hL := padicValRat.add_eq_min (p := 2) h1 h0 (neg_ne_zero.mpr ha')
  have hR := padicValRat.add_eq_min (p := 2) h2 h0 hb'
  rw [padicValRat.neg] at hl hL
  rcases h.valuations with hp | hp | hp <;> split at he <;> omega

theorem no_extra (h : Balanced a b c) (hn : 0 < n) : ¬ Extra (E a b n) := by
  rintro ⟨P,hp,hfin⟩
  let S := {Q : (E a b n).toAffine.Point |
    Q ∈ AddSubmonoid.multiples P ∧ (2:ℕ) • Q ≠ 0}
  have hfinite : S.Finite :=
    (finite_multiples.mpr (isOfFinAddOrder_iff_nsmul_eq_zero.mpr hfin)).subset
      (fun _ hQ => hQ.1)
  have hmem : P ∈ S := ⟨AddSubmonoid.mem_multiples_iff _ _ |>.mpr
    ⟨1,one_smul _ _⟩,hp⟩
  have hstep : ∀ Q ∈ S, Q+Q ∈ S ∧
      (orbitVal (Q+Q) < min (orbitVal Q) (V c) ∨
       (orbitVal Q = V c ∧ orbitVal (Q+Q) = V c+1)) := by
    intro Q hQ
    match Q,hQ with
    | .zero,hq => exact (hq.2 (by rw [two_nsmul]; rfl)).elim
    | .some x y hxy,hq =>
      have hy := (twice_ne_iff hxy).mp hq.2
      have hx := (normalized_regular hn hxy).mp hy
      obtain ⟨x',y',hxy',hd,ht⟩ := normalized_double hn hxy hy
      refine ⟨⟨(AddSubmonoid.multiples P).add_mem hq.1 hq.1,?_⟩,?_⟩
      · rw [hd, twice_ne_iff hxy', normalized_regular hn hxy', ht]
        exact h.regular_dup hx
      · rw [hd]
        simp only [orbitVal, ht]
        exact h.progression hx
  obtain ⟨Q,hQ,hmin⟩ := Set.exists_min_image S orbitVal hfinite ⟨P,hmem⟩
  obtain ⟨h1,r1⟩ := hstep Q hQ
  obtain ⟨h2,r2⟩ := hstep _ h1
  have hm := hmin _ h1
  have hm' := hmin _ h2
  omega

theorem rank_iff (h : Balanced a b c) (hn : 0 < n) :
    Congruent a b n ↔ Module.rank ℤ (E a b n).toAffine.Point ≠ 0 := by
  rw [congruent_iff_rank_or_extra h.ha h.hb hn, or_iff_left (h.no_extra hn)]

end Balanced

/-- An infinite family of rational sine and cosine values. -/
theorem odd_squares_rank {u v : ℕ} (hu : ¬2 ∣ u) (hv : ¬2 ∣ v) (hn : 0 < n) :
    Congruent (u^2) (v^2) n ↔ Module.rank ℤ (E (u^2) (v^2) n).toAffine.Point ≠ 0 := by
  have hu' : 0 < u := by omega
  have hv' : 0 < v := by omega
  have h : Balanced (u^2) (v^2) ((u:ℚ)*v) := by
    refine ⟨by positivity,by positivity,by positivity,?_,?_⟩
    · simp [mul_pow]
    · rw [Nat.cast_pow, Nat.cast_pow, v_sq, v_sq, padicValRat.of_nat,
        padicValRat.of_nat, padicValNat.eq_zero_of_not_dvd hu,
        padicValNat.eq_zero_of_not_dvd hv]
      norm_num
  exact h.rank_iff hn

end EffectiveBSD.Angles
