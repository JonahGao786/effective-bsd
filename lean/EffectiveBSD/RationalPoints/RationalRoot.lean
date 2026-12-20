/-
Copyright (c) 2026 MINGZE GAO. Released under the Apache 2.0 license.
-/
/-
Square-root candidates on arbitrary ratio codes. On squares the candidate
is exact, with no need to first cancel common factors of a ratio.
-/
import EffectiveBSD.RationalPoints.RationalCode
import Mathlib.Data.Rat.Sqrt
import Mathlib.Tactic.Linarith

namespace EffectiveBSD.RationalPoints.QCode

def root (q : QCode) : QCode :=
  frac (Nat.sqrt ((q.1 - q.2.1) * den q)) 0 (den q)

theorem prim_root : Primrec root :=
  prim_frac (Primrec.nat_sqrt.comp (Primrec.nat_mul.comp
    (Primrec.nat_sub.comp .fst (Primrec.fst.comp .snd)) prim_den)) (.const 0) prim_den

theorem val_root {q : QCode} {x : ℚ} (hx : val q = x * x) :
    val (root q) = |x| := by
  have hpos : (0 : ℚ) < den q := by exact_mod_cast den_pos q
  have heq : (q.1 : ℚ) - q.2.1 = x * x * den q :=
    (div_eq_iff hpos.ne').mp hx
  have hle : q.2.1 ≤ q.1 := by
    have hq : (q.2.1 : ℚ) ≤ q.1 := by
      rw [← sub_nonneg, heq]
      exact mul_nonneg (mul_self_nonneg _) hpos.le
    exact_mod_cast hq
  have hs : (((q.1 - q.2.1) * den q : ℕ) : ℚ) = (x * den q) * (x * den q) := by
    rw [Nat.cast_mul, Nat.cast_sub hle, heq]
    ring
  have hsqrt := congrArg Rat.sqrt hs
  rw [Rat.sqrt_natCast, Rat.sqrt_eq, abs_mul, abs_of_pos hpos] at hsqrt
  rw [root, val_frac _ _ _ (den_pos q), Nat.cast_zero, sub_zero,
    hsqrt, mul_div_cancel_right₀ _ hpos.ne']

theorem root_cases {q : QCode} {x : ℚ} (hx : val q = x * x) :
    val (root q) = x ∨ val (root q) = -x := by
  rw [val_root hx]
  rcases le_total 0 x with h|h
  · exact Or.inl (abs_of_nonneg h)
  · exact Or.inr (abs_of_nonpos h)

end EffectiveBSD.RationalPoints.QCode
