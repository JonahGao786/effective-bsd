/-
Copyright (c) 2026 MINGZE GAO. Released under the Apache 2.0 license.
-/
/-
Translate to the conventional rational cosine s/r and target area
n√(r²-s²). There is no requirement that this presentation be reduced.
-/
import EffectiveBSD.Angles.Geometry

namespace EffectiveBSD.Angles

def Fujiwara (r : ℕ) (s : ℤ) (n : ℕ) : Prop :=
  |s| < (r:ℤ) ∧ 0 < n ∧
    ∃ u v w : ℚ, 0 < u ∧ 0 < v ∧ 0 < w ∧
      u*v = 2*(r:ℚ)*n ∧ w^2 = u^2+v^2-4*(s:ℚ)*n

def left (r : ℕ) (s : ℤ) := ((r:ℤ)-s).toNat
def right (r : ℕ) (s : ℤ) := ((r:ℤ)+s).toNat

variable {r : ℕ} {s : ℤ}

theorem left_cast (h : |s| < (r:ℤ)) : (left r s : ℚ) = (r:ℚ)-s := by
  have hh := abs_lt.mp h
  exact_mod_cast (show (left r s : ℤ) = (r:ℤ)-s from Int.toNat_of_nonneg (by omega))

theorem right_cast (h : |s| < (r:ℤ)) : (right r s : ℚ) = (r:ℚ)+s := by
  have hh := abs_lt.mp h
  exact_mod_cast (show (right r s : ℤ) = (r:ℤ)+s from Int.toNat_of_nonneg (by omega))

theorem positive_iff : 0 < left r s ∧ 0 < right r s ↔ |s| < (r:ℤ) := by
  unfold left right
  rw [abs_lt]
  omega

theorem cosine_convention (h : |s| < (r:ℤ)) :
    cosine (left r s) (right r s) = (s:ℚ)/r := by
  have hr : 0 < r := by exact_mod_cast (abs_nonneg s).trans_lt h
  rw [cosine, left_cast h, right_cast h]
  rw [show (r:ℚ)-s+((r:ℚ)+s) = 2*r by ring]
  field_simp
  ring

theorem all_cosines {c : ℚ} (h : -1 < c) (h' : c < 1) :
    ∃ a b : ℕ, 0 < a ∧ 0 < b ∧ cosine a b = c := by
  have hd : 0 < (c.den : ℚ) := by exact_mod_cast c.den_pos
  have hv : |c.num| < (c.den:ℤ) := by
    rw [← c.num_div_den, lt_div_iff₀ hd] at h
    rw [← c.num_div_den, div_lt_iff₀ hd] at h'
    rw [abs_lt]
    simp only [neg_mul, one_mul] at h h'
    exact_mod_cast And.intro h h'
  exact ⟨_,_,(positive_iff.mpr hv).1,(positive_iff.mpr hv).2,
    (cosine_convention hv).trans c.num_div_den⟩

theorem fujiwara_iff (r : ℕ) (s : ℤ) (n : ℕ) :
    Fujiwara r s n ↔ Congruent (left r s) (right r s) n := by
  constructor
  · rintro ⟨h,hn,u,v,w,hu,hv,hw,hp,hl⟩
    refine ⟨(positive_iff.mpr h).1,(positive_iff.mpr h).2,hn,u,v,w,hu,hv,hw,?_,?_⟩
    · rw [left_cast h, right_cast h, hp]
      ring
    · rw [left_cast h, right_cast h, hl]
      ring
  · rintro ⟨ha,hb,hn,u,v,w,ht⟩
    have h := positive_iff.mp ⟨ha,hb⟩
    refine ⟨h,hn,u,v,w,ht.hu,ht.hv,ht.hw,?_,?_⟩
    · rw [ht.product, left_cast h, right_cast h]
      ring
    · rw [ht.law, left_cast h, right_cast h]
      ring

theorem fujiwara_squarefree (r : ℕ) (s : ℤ) (n : ℕ) :
    Fujiwara r s n ↔ Fujiwara r s (squarefreePart n) := by
  rw [fujiwara_iff, fujiwara_iff, congruent_squarefree _ _ n]

theorem im_shin_pairs (n : ℕ) :
    (Fujiwara 5 3 n ↔ Congruent 2 8 n) ∧
    (Fujiwara 5 (-3) n ↔ Congruent 8 2 n) ∧
    (Fujiwara 5 4 n ↔ Congruent 1 9 n) ∧
    (Fujiwara 5 (-4) n ↔ Congruent 9 1 n) :=
  ⟨fujiwara_iff _ _ _,fujiwara_iff _ _ _,fujiwara_iff _ _ _,fujiwara_iff _ _ _⟩

end EffectiveBSD.Angles
