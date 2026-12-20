/-
Copyright (c) 2026 MINGZE GAO. Released under the Apache 2.0 license.
-/
/-
A finite injective list containing every rational root of a monic quartic.
We only need that all roots occur. The list need not consist of roots.
-/
import EffectiveBSD.RationalPoints.RationalCode
import Mathlib.Tactic.Linarith

namespace EffectiveBSD.RationalPoints

namespace QCode

def size (q : QCode) := q.1 + q.2.1

theorem abs_val_le (q : QCode) : |val q| ≤ (size q : ℚ) := by
  have hd : (1 : ℚ) ≤ den q := by exact_mod_cast den_pos q
  have hp : (0 : ℚ) < den q := by exact_mod_cast den_pos q
  rw [val, abs_div, abs_of_pos hp, div_le_iff₀ hp]
  have h := le_mul_of_one_le_right (Nat.cast_nonneg (α := ℚ) (size q)) hd
  apply le_trans _ h
  unfold size
  push_cast
  rw [abs_le]
  constructor <;> linarith [Nat.cast_nonneg (α := ℚ) q.1, Nat.cast_nonneg (α := ℚ) q.2.1]

theorem int_mul {M : ℕ} (q : QCode) (h : den q ∣ M) :
    ∃ z : ℤ, (M : ℚ) * val q = z := by
  obtain ⟨t, rfl⟩ := h
  refine ⟨((q.1 : ℤ) - q.2.1) * t, ?_⟩
  unfold val
  push_cast
  have := den_ne q
  field_simp

theorem prim_size : Primrec size := Primrec.nat_add.comp .fst (Primrec.fst.comp .snd)

end QCode

abbrev Quartic := QCode × QCode × QCode × QCode

namespace Quartic
open QCode

def Holds (f : Quartic) (x : ℚ) : Prop :=
  x^4 = val f.1 * x^3 + val f.2.1 * x^2 + val f.2.2.1 * x + val f.2.2.2

def common (f : Quartic) := den f.1 * den f.2.1 * den f.2.2.1 * den f.2.2.2

def majorant (f : Quartic) := 1 + size f.1 + size f.2.1 + size f.2.2.1 + size f.2.2.2

def limit (f : Quartic) := common f * majorant f

def span (f : Quartic) := 2 * limit f + 1

def candidate (f : Quartic) (i : ℕ) := frac i (limit f) (common f)

theorem common_pos (f : Quartic) : 0 < common f :=
  Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (den_pos _) (den_pos _)) (den_pos _)) (den_pos _)

private theorem den_dvd_of_eq (x : ℚ) (M : ℕ) (a b c d : ℤ)
    (h : (M : ℚ) * x^4 = a*x^3 + b*x^2 + c*x + d) :
    x.den ∣ M := by
  have hd : (x.den : ℚ) ≠ 0 := by exact_mod_cast x.den_pos.ne'
  have h' : (M : ℚ) * ((x.num : ℚ) / x.den)^4 =
      a*((x.num : ℚ)/x.den)^3 + b*((x.num : ℚ)/x.den)^2 + c*((x.num : ℚ)/x.den) + d := by
    simpa only [Rat.num_div_den] using h
  have h'' : (M : ℚ) * (x.num : ℚ)^4 =
      (x.den : ℚ) * (a*(x.num : ℚ)^3 + b*(x.num : ℚ)^2*x.den +
        c*(x.num : ℚ)*(x.den : ℚ)^2 + d*(x.den : ℚ)^3) := by
    field_simp at h'
    linear_combination h'
  have hdvd : (x.den : ℤ) ∣ (M : ℤ) * x.num^4 := by
    refine ⟨a*x.num^3 + b*x.num^2*x.den + c*x.num*(x.den : ℤ)^2 + d*(x.den : ℤ)^3, ?_⟩
    exact_mod_cast h''
  have hnat : x.den ∣ M * x.num.natAbs^4 := by
    simpa only [Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_natCast] using
      Int.natAbs_dvd_natAbs.mpr hdvd
  exact (x.reduced.symm.pow_right 4).dvd_of_dvd_mul_right hnat

theorem den_dvd {f : Quartic} {x : ℚ} (hx : Holds f x) : x.den ∣ common f := by
  obtain ⟨a,ha⟩ := int_mul f.1 (M := common f)
    (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_right _ _) _) _)
  obtain ⟨b,hb⟩ := int_mul f.2.1 (M := common f)
    (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_left _ _) _) _)
  obtain ⟨c,hc⟩ := int_mul f.2.2.1 (M := common f)
    (dvd_mul_of_dvd_left (dvd_mul_left _ _) _)
  obtain ⟨d,hd⟩ := int_mul f.2.2.2 (M := common f) (dvd_mul_left _ _)
  apply den_dvd_of_eq x (common f) a b c d
  unfold Holds at hx
  rw [← ha, ← hb, ← hc, ← hd, hx]
  ring

private theorem abs_bound {x a b c d : ℚ}
    (h : x^4 = a*x^3 + b*x^2 + c*x + d) :
    |x| ≤ 1 + |a| + |b| + |c| + |d| := by
  by_contra! hx
  have hu : 1 ≤ |x| := by
    linarith [abs_nonneg a, abs_nonneg b, abs_nonneg c, abs_nonneg d]
  have h₂ : |x|^2 ≤ |x|^3 := pow_le_pow_right₀ hu (by decide)
  have h₁ : |x| ≤ |x|^3 := by
    simpa only [pow_one] using pow_le_pow_right₀ hu (show (1 : ℕ) ≤ 3 by decide)
  have h₀ : 1 ≤ |x|^3 := one_le_pow₀ hu
  have he : |x|^4 ≤ (|a| + |b| + |c| + |d|)*|x|^3 := by
    rw [← abs_pow, h]
    have he₁ := abs_add_le (a*x^3 + b*x^2 + c*x) d
    have he₂ := abs_add_le (a*x^3 + b*x^2) (c*x)
    have he₃ := abs_add_le (a*x^3) (b*x^2)
    rw [abs_mul] at he₂
    rw [abs_mul, abs_mul, abs_pow, abs_pow] at he₃
    linarith [mul_le_mul_of_nonneg_left h₂ (abs_nonneg b),
      mul_le_mul_of_nonneg_left h₁ (abs_nonneg c),
      mul_le_mul_of_nonneg_left h₀ (abs_nonneg d)]
  have hs : |a| + |b| + |c| + |d| < |x| := by linarith
  have ht := mul_lt_mul_of_pos_right hs (show 0 < |x|^3 by linarith)
  linarith

theorem abs_le_majorant {f : Quartic} {x : ℚ} (hx : Holds f x) :
    |x| ≤ (majorant f : ℚ) := by
  have h := abs_bound hx
  unfold majorant
  push_cast
  linarith [abs_val_le f.1, abs_val_le f.2.1, abs_val_le f.2.2.1, abs_val_le f.2.2.2]

theorem candidate_injective (f : Quartic) :
    Function.Injective (fun i => val (candidate f i)) := by
  intro i j h
  have hp : (common f : ℚ) ≠ 0 := by exact_mod_cast (common_pos f).ne'
  simp only [candidate, val_frac _ _ _ (common_pos f)] at h
  exact_mod_cast sub_left_inj.mp ((div_left_inj' hp).mp h)

theorem exists_index {f : Quartic} {x : ℚ} (hx : Holds f x) :
    ∃ i < span f, val (candidate f i) = x := by
  have hp : 0 < (common f : ℚ) := by exact_mod_cast common_pos f
  obtain ⟨t, ht⟩ := den_dvd hx
  let z := x.num * (t : ℤ)
  have hz : (z : ℚ) = (common f : ℚ) * x := by
    have hd : (x.den : ℚ) ≠ 0 := by exact_mod_cast x.den_pos.ne'
    calc
      (z : ℚ) = ((x.den : ℚ) * t) * ((x.num : ℚ)/x.den) := by
        unfold z
        push_cast
        field_simp
      _ = _ := by rw [Rat.num_div_den, ht, Nat.cast_mul]
  have hbound : |(z : ℚ)| ≤ (limit f : ℚ) := by
    rw [hz, abs_mul, abs_of_pos hp, limit, Nat.cast_mul]
    exact mul_le_mul_of_nonneg_left (abs_le_majorant hx) hp.le
  have hzi : |z| ≤ (limit f : ℤ) := by exact_mod_cast hbound
  have hb := abs_le.mp hzi
  let i := (z + (limit f : ℤ)).toNat
  have hi : i < span f := by unfold i span; omega
  have hei : (i : ℤ) - (limit f : ℤ) = z := by unfold i; omega
  have heq : (i : ℚ) - (limit f : ℚ) = z := by exact_mod_cast hei
  refine ⟨i, hi, ?_⟩
  rw [candidate, val_frac _ _ _ (common_pos f), heq, hz, mul_div_cancel_left₀ _ hp.ne']

theorem prim_common : Primrec common := by
  exact Primrec.nat_mul.comp (Primrec.nat_mul.comp
    (Primrec.nat_mul.comp (prim_den.comp .fst)
      (prim_den.comp (Primrec.fst.comp .snd)))
    (prim_den.comp (Primrec.fst.comp (Primrec.snd.comp .snd))))
    (prim_den.comp (Primrec.snd.comp (Primrec.snd.comp .snd)))

theorem prim_majorant : Primrec majorant := by
  exact Primrec.nat_add.comp (Primrec.nat_add.comp (Primrec.nat_add.comp
    (Primrec.nat_add.comp (.const 1) (prim_size.comp .fst))
    (prim_size.comp (Primrec.fst.comp .snd)))
    (prim_size.comp (Primrec.fst.comp (Primrec.snd.comp .snd))))
    (prim_size.comp (Primrec.snd.comp (Primrec.snd.comp .snd)))

theorem prim_limit : Primrec limit := Primrec.nat_mul.comp prim_common prim_majorant

theorem prim_span : Primrec span :=
  Primrec.succ.comp (Primrec.nat_mul.comp (.const 2) prim_limit)

theorem prim_candidate : Primrec₂ candidate :=
  Primrec₂.mk (prim_frac .snd (prim_limit.comp .fst) (prim_common.comp .fst))

end Quartic
end EffectiveBSD.RationalPoints
