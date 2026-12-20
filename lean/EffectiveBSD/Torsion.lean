/-
Copyright (c) 2026 Joel Cruz Cabrera. MIT license, see licenses/Cabrera-MIT.txt.
Adapted for Lean 4.34.1 by MINGZE GAO, 2026. Import list narrowed,
integer certificate examples omitted and compatibility edits applied.
Original source at joelcanary/congruent-numbers-certified,
80a7cec0fbef66c1b50d9b70898d8be32a940eef, lean-mathlib/Torsion.lean.
The signed congruentNumber definition is from Formal Conjectures,
Copyright 2025 The Formal Conjectures Authors, Apache-2.0. See NOTICE.
-/
/-
The torsion of the congruent-number curves, by 2-adic descent on the x-coordinate.

For every rational `n ≠ 0`, a rational point of `E_n : y² = x³ - n² x` has finite order exactly when it is killed by
2, that is, when it is the point at infinity or has `y = 0`. So `E_n(ℚ)_tors` is `{O, (0, 0), (n, 0), (-n, 0)}`, and
`n` is a congruent number if and only if `E_n(ℚ)` has a point of infinite order.

Proof (elementary, no reduction modulo primes and no Nagell–Lutz). If `s = x / n`, the point `2P` has
`x(2P) / n = D(s)` with `D(s) = (s² + 1)² / (4 s (s² - 1))`. The 2-adic valuation of `D(s)` is always negative, and once
the valuation of `s` is negative, doubling lowers it by exactly 2. Hence the points `2P, 4P, 8P, …` are distinct.
-/
import Mathlib.AlgebraicGeometry.EllipticCurve.Affine.Point
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.NumberTheory.Padics.PadicVal.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

open WeierstrassCurve

namespace CongruentTorsion

/-! ### The 2-adic valuation of the doubling map -/

/-- The doubling map of `E_n` on `s = x / n`. -/
def D (s : ℚ) : ℚ := (s ^ 2 + 1) ^ 2 / (4 * s * (s ^ 2 - 1))

local notation "v" => padicValRat 2

lemma v_four : v 4 = 2 := by
  rw [show (4 : ℚ) = (2 : ℕ) ^ 2 by norm_num, padicValRat.pow, padicValRat.self (by norm_num)]
  norm_num

lemma v_two : v 2 = 1 := by
  rw [show (2 : ℚ) = ((2 : ℕ) : ℚ) by norm_num, padicValRat.self (by norm_num)]

lemma v_int_nonneg (z : ℤ) : 0 ≤ v (z : ℚ) := by
  rw [padicValRat.of_int]
  positivity

lemma v_int_of_odd {z : ℤ} (h : ¬ (2 : ℤ) ∣ z) : v (z : ℚ) = 0 := by
  rw [padicValRat.of_int, padicValInt.eq_zero_of_not_dvd (p := 2) (by exact_mod_cast h)]
  rfl

lemma one_le_v_int {z : ℤ} (hz : z ≠ 0) (h : (2 : ℤ) ∣ z) : 1 ≤ v (z : ℚ) := by
  obtain ⟨w, rfl⟩ := h
  have hw : (w : ℚ) ≠ 0 := by
    intro h0
    apply hz
    rw [Int.cast_eq_zero.mp h0, mul_zero]
  rw [Int.cast_mul, Int.cast_ofNat, padicValRat.mul (by norm_num) hw, v_two]
  have := v_int_nonneg w
  omega

/-- A rational of valuation 0 is a quotient of odd integers, so subtracting 1 gives positive valuation. -/
lemma one_le_v_sub_one {s : ℚ} (hs : s ≠ 0) (h1 : s ≠ 1) (hv : v s = 0) : 1 ≤ v (s - 1) := by
  have hcop : Nat.Coprime s.num.natAbs s.den := s.reduced
  have hn0 : s.num ≠ 0 := Rat.num_ne_zero.mpr hs
  have hd0 : (s.den : ℤ) ≠ 0 := by exact_mod_cast s.den_nz
  have hnq : (s.num : ℚ) ≠ 0 := by exact_mod_cast hn0
  have hdq : ((s.den : ℤ) : ℚ) ≠ 0 := by exact_mod_cast hd0
  have hsnd : s = (s.num : ℚ) / ((s.den : ℤ) : ℚ) := by
    push_cast
    exact (Rat.num_div_den s).symm
  have e : v (s.num : ℚ) - v ((s.den : ℤ) : ℚ) = 0 := by
    rw [← padicValRat.div hnq hdq, ← hsnd, hv]
  have hden : ¬ (2 : ℤ) ∣ (s.den : ℤ) := by
    intro h
    have hn : ¬ (2 : ℤ) ∣ s.num := by
      intro h'
      have h'' : 2 ∣ s.num.natAbs := by exact_mod_cast Int.natAbs_dvd_natAbs.mpr h'
      have := Nat.dvd_gcd h'' (by exact_mod_cast h)
      rw [Nat.Coprime.gcd_eq_one hcop] at this
      omega
    rw [v_int_of_odd hn] at e
    have := one_le_v_int hd0 h
    omega
  rw [v_int_of_odd hden] at e
  have hnum : ¬ (2 : ℤ) ∣ s.num := by
    intro h
    have := one_le_v_int hn0 h
    omega
  have hne : s.num - s.den ≠ 0 := by
    intro h
    apply h1
    rw [hsnd, sub_eq_zero.mp h]
    exact div_self hdq
  have heq : s - 1 = ((s.num - s.den : ℤ) : ℚ) / ((s.den : ℤ) : ℚ) := by
    conv_lhs => rw [hsnd]
    rw [Int.cast_sub, sub_div, div_self hdq]
  rw [heq, padicValRat.div (by exact_mod_cast hne) hdq, v_int_of_odd hden, sub_zero]
  exact one_le_v_int hne (by omega)

lemma sq_sub_one_ne {s : ℚ} (h1 : s ≠ 1) (h2 : s ≠ -1) : s ^ 2 - 1 ≠ 0 := by
  intro h
  have : (s - 1) * (s + 1) = 0 := by linear_combination h
  rcases mul_eq_zero.mp this with h | h
  · exact h1 (by linear_combination h)
  · exact h2 (by linear_combination h)

lemma sq_add_one_ne (s : ℚ) : s ^ 2 + 1 ≠ 0 := by positivity

/-- The valuation of the doubling map. -/
lemma v_D {s : ℚ} (h0 : s ≠ 0) (h1 : s ≠ 1) (h2 : s ≠ -1) :
    v (D s) = 2 * v (s ^ 2 + 1) - 2 - v s - v (s ^ 2 - 1) := by
  have hm := sq_sub_one_ne h1 h2
  have hp := sq_add_one_ne s
  unfold D
  rw [padicValRat.div (pow_ne_zero 2 hp) (mul_ne_zero (mul_ne_zero (by norm_num) h0) hm), padicValRat.pow,
    padicValRat.mul (by simpa using h0) hm, padicValRat.mul (by norm_num) h0, v_four]
  push_cast
  ring

lemma v_sq (s : ℚ) : v (s ^ 2) = 2 * v s := by
  rw [padicValRat.pow]; push_cast; ring

/-- Once the valuation is negative, doubling lowers it by exactly 2. -/
lemma v_D_of_neg {s : ℚ} (h0 : s ≠ 0) (h1 : s ≠ 1) (h2 : s ≠ -1) (hv : v s < 0) : v (D s) = v s - 2 := by
  have h0' : s ^ 2 ≠ 0 := pow_ne_zero 2 h0
  have e1 : v (s ^ 2 + 1) = 2 * v s := by
    rw [padicValRat.add_eq_of_lt (sq_add_one_ne s) h0' one_ne_zero (by rw [v_sq, padicValRat.one]; omega), v_sq]
  have e2 : v (s ^ 2 - 1) = 2 * v s := by
    rw [sub_eq_add_neg, padicValRat.add_eq_of_lt (by rw [← sub_eq_add_neg]; exact sq_sub_one_ne h1 h2) h0'
      (by norm_num) (by rw [v_sq, padicValRat.neg, padicValRat.one]; omega), v_sq]
  rw [v_D h0 h1 h2, e1, e2]; ring

/-- The doubling map always has negative valuation. -/
lemma v_D_neg {s : ℚ} (h0 : s ≠ 0) (h1 : s ≠ 1) (h2 : s ≠ -1) : v (D s) < 0 := by
  have h0' : s ^ 2 ≠ 0 := pow_ne_zero 2 h0
  have hm := sq_sub_one_ne h1 h2
  rcases lt_trichotomy (v s) 0 with hv | hv | hv
  · rw [v_D_of_neg h0 h1 h2 hv]; omega
  · -- `s` is a unit: `s² - 1` has valuation at least 2 and `s² + 1` exactly 1
    have a1 := one_le_v_sub_one h0 h1 hv
    have a2 : 1 ≤ v (s + 1) := by
      have := one_le_v_sub_one (s := -s) (neg_ne_zero.mpr h0) (fun h => h2 (by linear_combination -h))
        (by rw [padicValRat.neg]; exact hv)
      rwa [show -s - 1 = -(s + 1) by ring, padicValRat.neg] at this
    have n1 : s - 1 ≠ 0 := sub_ne_zero.mpr h1
    have n2 : s + 1 ≠ 0 := fun h => h2 (by linear_combination h)
    have e : v (s ^ 2 - 1) = v (s - 1) + v (s + 1) := by
      rw [show s ^ 2 - 1 = (s - 1) * (s + 1) by ring, padicValRat.mul n1 n2]
    have e1 : v (s ^ 2 + 1) = 1 := by
      rw [show s ^ 2 + 1 = 2 + (s ^ 2 - 1) by ring,
        padicValRat.add_eq_of_lt (by rw [show 2 + (s ^ 2 - 1) = s ^ 2 + 1 by ring]; exact sq_add_one_ne s)
          (by norm_num) hm (by rw [v_two]; omega), v_two]
    rw [v_D h0 h1 h2, e1]; omega
  · have e1 : v (s ^ 2 + 1) = 0 := by
      rw [add_comm, padicValRat.add_eq_of_lt (by rw [add_comm]; exact sq_add_one_ne s) one_ne_zero h0'
        (by rw [v_sq, padicValRat.one]; omega), padicValRat.one]
    have e2 : v (s ^ 2 - 1) = 0 := by
      rw [show s ^ 2 - 1 = -1 + s ^ 2 by ring, padicValRat.add_eq_of_lt
        (by rw [show -1 + s ^ 2 = s ^ 2 - 1 by ring]; exact hm) (by norm_num) h0'
        (by rw [v_sq, padicValRat.neg, padicValRat.one]; omega), padicValRat.neg, padicValRat.one]
    rw [v_D h0 h1 h2, e1, e2]; omega

/-! ### The curve and its doubling formula -/

/-- The congruent-number curve `y² = x³ - n² x`. -/
abbrev E (n : ℚ) : WeierstrassCurve.Affine ℚ := ⟨0, 0, 0, -n ^ 2, 0⟩

variable {n : ℚ}

lemma equation_iff {x y : ℚ} : (E n).Equation x y ↔ y ^ 2 = x ^ 3 - n ^ 2 * x := by
  rw [Affine.equation_iff]
  dsimp only
  constructor <;> intro h <;> linear_combination h

lemma nonsingular_of_y_ne {x y : ℚ} (h : y ^ 2 = x ^ 3 - n ^ 2 * x) (hy : y ≠ 0) : (E n).Nonsingular x y := by
  rw [Affine.nonsingular_iff]
  refine ⟨equation_iff.mpr h, Or.inr ?_⟩
  dsimp only
  intro h'
  exact hy (by linear_combination h' / 2)

/-- If `y ≠ 0` then `x / n` is none of `0, 1, -1`. -/
lemma s_ne (hn : n ≠ 0) {x y : ℚ} (h : y ^ 2 = x ^ 3 - n ^ 2 * x) (hy : y ≠ 0) :
    x / n ≠ 0 ∧ x / n ≠ 1 ∧ x / n ≠ -1 := by
  have key : x = 0 ∨ x = n ∨ x = -n → False := by
    intro hx
    apply hy
    have : y ^ 2 = 0 := by
      rcases hx with hx | hx | hx <;> rw [h, hx] <;> ring
    exact pow_eq_zero_iff two_ne_zero |>.mp this
  refine ⟨fun h' => key (Or.inl ?_), fun h' => key (Or.inr (Or.inl ?_)), fun h' => key (Or.inr (Or.inr ?_))⟩
  · rcases div_eq_zero_iff.mp h' with h | h
    · exact h
    · exact absurd h hn
  · exact (div_eq_one_iff_eq hn).mp h'
  · rw [div_eq_iff hn] at h'; linear_combination h'

/-- A point with `x / n ∉ {0, 1, -1}` has `y ≠ 0`. -/
lemma y_ne (hn : n ≠ 0) {x y : ℚ} (h : y ^ 2 = x ^ 3 - n ^ 2 * x) (h0 : x / n ≠ 0) (h1 : x / n ≠ 1)
    (h2 : x / n ≠ -1) : y ≠ 0 := by
  intro hy
  rw [hy] at h
  have e : (x / n) * ((x / n - 1) * (x / n + 1)) = 0 := by
    field_simp
    linear_combination -h
  rcases mul_eq_zero.mp e with h | h
  · exact h0 h
  rcases mul_eq_zero.mp h with h | h
  · exact h1 (by linear_combination h)
  · exact h2 (by linear_combination h)

/-- Doubling a point with `y ≠ 0`. -/
lemma double (hn : n ≠ 0) {x y : ℚ} (hP : (E n).Nonsingular x y) (hy : y ≠ 0) :
    ∃ x' y', ∃ h' : (E n).Nonsingular x' y',
      (Affine.Point.some x y hP) + (Affine.Point.some x y hP) = Affine.Point.some x' y' h' ∧
      y' ≠ 0 ∧ x' / n = D (x / n) := by
  have heq := equation_iff.mp hP.1
  have hneg : y ≠ (E n).negY x y := by
    simp only [Affine.negY]
    intro h
    exact hy (by linear_combination h / 2)
  refine ⟨_, _, Affine.nonsingular_add hP hP fun hxy => hneg hxy.right, Affine.Point.add_self_of_Y_ne hneg, ?_⟩
  obtain ⟨s0, s1, s2⟩ := s_ne hn heq hy
  have hx : x ≠ 0 := fun h => s0 (by rw [h, zero_div])
  have hx1 : x ^ 2 - n ^ 2 ≠ 0 := by
    intro h
    apply hy
    have : y ^ 2 = 0 := by rw [heq]; linear_combination x * h
    exact pow_eq_zero_iff two_ne_zero |>.mp this
  have hslope : (E n).slope x x y y = (3 * x ^ 2 - n ^ 2) / (2 * y) := by
    rw [Affine.slope_of_Y_ne rfl hneg]
    simp only [Affine.negY]
    congr 1 <;> ring
  have hD : (E n).addX x x ((E n).slope x x y y) / n = D (x / n) := by
    rw [hslope]
    simp only [Affine.addX, D]
    have hl : ((3 * x ^ 2 - n ^ 2) / (2 * y)) ^ 2 = (3 * x ^ 2 - n ^ 2) ^ 2 / (4 * (x * (x ^ 2 - n ^ 2))) := by
      rw [div_pow, mul_pow, heq]; congr 1; ring
    have hd : 4 * (x / n) * ((x / n) ^ 2 - 1) = 4 * x * (x ^ 2 - n ^ 2) / n ^ 3 := by
      field_simp
    rw [hl, hd]
    field_simp
    ring
  refine ⟨?_, hD⟩
  have h' := equation_iff.mp (Affine.nonsingular_add hP hP fun hxy => hneg hxy.right).1
  have hvneg := v_D_neg s0 s1 s2
  rw [← hD] at hvneg
  refine y_ne hn h' ?_ ?_ ?_ <;> intro hh <;> rw [hh] at hvneg
  · simp at hvneg
  · simp at hvneg
  · rw [padicValRat.neg, padicValRat.one] at hvneg; exact lt_irrefl _ hvneg

/-! ### Infinite order and torsion -/

/-- The valuations of the points `2P, 4P, 8P, …` go down by 2 at each step. -/
lemma pow_two_smul (hn : n ≠ 0) {x y : ℚ} (hP : (E n).Nonsingular x y) (hy : y ≠ 0) (k : ℕ) :
    ∃ x' y', ∃ h' : (E n).Nonsingular x' y',
      (2 ^ (k + 1)) • (Affine.Point.some x y hP) = Affine.Point.some x' y' h' ∧ y' ≠ 0 ∧
      v (x' / n) = v (D (x / n)) - 2 * k := by
  induction k with
  | zero =>
    obtain ⟨x', y', h', e, hy', hx'⟩ := double hn hP hy
    exact ⟨x', y', h', by rw [zero_add, pow_one, two_nsmul, e], hy', by rw [hx']; simp⟩
  | succ k ih =>
    obtain ⟨x1, y1, h1, e1, hy1, hv1⟩ := ih
    obtain ⟨x', y', h', e, hy', hx'⟩ := double hn h1 hy1
    obtain ⟨s0, s1, s2⟩ := s_ne hn (equation_iff.mp hP.1) hy
    obtain ⟨t0, t1, t2⟩ := s_ne hn (equation_iff.mp h1.1) hy1
    have hneg := v_D_neg s0 s1 s2
    refine ⟨x', y', h', ?_, hy', ?_⟩
    · rw [pow_succ, mul_comm, mul_nsmul', e1, two_nsmul, e]
    · rw [hx', v_D_of_neg t0 t1 t2 (by rw [hv1]; omega), hv1]; push_cast; ring

/-- **A rational point of `E_n` with `y ≠ 0` has infinite order.** -/
theorem not_isOfFinAddOrder_of_y_ne (hn : n ≠ 0) {x y : ℚ} (hP : (E n).Nonsingular x y) (hy : y ≠ 0) :
    ¬ IsOfFinAddOrder (Affine.Point.some x y hP) := by
  intro hfin
  have hset : (AddSubmonoid.multiples (Affine.Point.some x y hP) : Set (E n).Point).Finite :=
    finite_multiples.mpr hfin
  refine Set.infinite_of_injective_forall_mem (f := fun k : ℕ => (2 ^ (k + 1)) • (Affine.Point.some x y hP))
    ?_ ?_ hset
  · intro k l hkl
    obtain ⟨x1, y1, h1, e1, -, hv1⟩ := pow_two_smul hn hP hy k
    obtain ⟨x2, y2, h2, e2, -, hv2⟩ := pow_two_smul hn hP hy l
    have : (Affine.Point.some x1 y1 h1 : (E n).Point) = Affine.Point.some x2 y2 h2 := by
      rw [← e1, ← e2]; exact hkl
    injection this with hx
    rw [hx] at hv1
    have : (k : ℤ) = l := by omega
    exact_mod_cast this
  · intro k
    exact AddSubmonoid.mem_multiples_iff _ _ |>.mpr ⟨2 ^ (k + 1), rfl⟩

/-- A point with `y = 0` is killed by 2. -/
lemma two_nsmul_of_y_eq {x : ℚ} (hP : (E n).Nonsingular x 0) :
    2 • (Affine.Point.some x 0 hP : (E n).Point) = 0 := by
  rw [two_nsmul]
  apply Affine.Point.add_self_of_Y_eq
  simp [Affine.negY]

/-- **The torsion of `E_n(ℚ)` is its 2-torsion**, for every `n ≠ 0`. -/
theorem isOfFinAddOrder_iff (hn : n ≠ 0) (P : (E n).Point) :
    IsOfFinAddOrder P ↔ 2 • P = 0 := by
  constructor
  · intro h
    match P, h with
    | .zero, _ => rw [two_nsmul]; rfl
    | .some x y hP, h =>
      by_cases hy : y = 0
      · subst hy
        exact two_nsmul_of_y_eq hP
      · exact absurd h (not_isOfFinAddOrder_of_y_ne hn hP hy)
  · intro h
    exact isOfFinAddOrder_iff_nsmul_eq_zero.mpr ⟨2, by norm_num, h⟩

/-- The torsion points, one by one: `O`, `(0, 0)`, `(n, 0)` and `(-n, 0)`. -/
theorem isOfFinAddOrder_some_iff (hn : n ≠ 0) {x y : ℚ} (hP : (E n).Nonsingular x y) :
    IsOfFinAddOrder (Affine.Point.some x y hP) ↔ y = 0 ∧ (x = 0 ∨ x = n ∨ x = -n) := by
  have heq := equation_iff.mp hP.1
  constructor
  · intro h
    have hy : y = 0 := by
      by_contra hy
      exact not_isOfFinAddOrder_of_y_ne hn hP hy h
    refine ⟨hy, ?_⟩
    rw [hy] at heq
    have e : x * ((x - n) * (x + n)) = 0 := by linear_combination -heq
    rcases mul_eq_zero.mp e with h | h
    · exact Or.inl h
    rcases mul_eq_zero.mp h with h | h
    · exact Or.inr (Or.inl (by linear_combination h))
    · exact Or.inr (Or.inr (by linear_combination h))
  · rintro ⟨rfl, -⟩
    rw [isOfFinAddOrder_iff hn]
    exact two_nsmul_of_y_eq hP

/-! ### Congruent numbers -/

/-- A natural number `n` is congruent if there is a right triangle with rational sides `a`, `b`,
hypotenuse `c`, and area `ab/2 = n` (formal-conjectures' definition, copied verbatim; Apache License 2.0). -/
def congruentNumber (n : ℕ) : Prop :=
  ∃ (a b c : ℚ), a ^ 2 + b ^ 2 = c ^ 2 ∧ n = (2⁻¹ : ℚ) * a * b

/-- `2 a² = c²` has no rational solution with `a ≠ 0`. -/
lemma two_mul_sq_ne {a c : ℚ} (ha : a ≠ 0) : 2 * a ^ 2 ≠ c ^ 2 := by
  intro h
  have e := congrArg (padicValRat 2) h
  rw [padicValRat.mul (by norm_num) (pow_ne_zero 2 ha), v_two, v_sq, v_sq] at e
  omega

/-- **`n` is a congruent number if and only if `E_n(ℚ)` has a point of infinite order.** -/
theorem congruentNumber_iff {n : ℕ} (hn : n ≠ 0) :
    congruentNumber n ↔ ∃ P : (E (n : ℚ)).Point, ¬ IsOfFinAddOrder P := by
  have hn' : (n : ℚ) ≠ 0 := by exact_mod_cast hn
  constructor
  · rintro ⟨a, b, c, hp, ha⟩
    have hab : a * b = 2 * n := by rw [ha]; ring
    have ha0 : a ≠ 0 := by
      intro h
      rw [h, zero_mul] at hab
      exact hn' (by linear_combination -hab / 2)
    have hc0 : c ≠ 0 := by
      intro h
      have h1 : 0 < a ^ 2 := by positivity
      have h2 : 0 ≤ b ^ 2 := sq_nonneg b
      rw [h] at hp
      linarith
    have hne : a ^ 2 - b ^ 2 ≠ 0 := by
      intro h
      exact two_mul_sq_ne ha0 (c := c) (by linear_combination h + hp)
    have hy : c * (a ^ 2 - b ^ 2) / 8 ≠ 0 := div_ne_zero (mul_ne_zero hc0 hne) (by norm_num)
    have hcurve : (c * (a ^ 2 - b ^ 2) / 8) ^ 2 = ((c / 2) ^ 2) ^ 3 - (n : ℚ) ^ 2 * (c / 2) ^ 2 := by
      have hn2 : (n : ℚ) = a * b / 2 := by linear_combination -hab / 2
      rw [hn2]
      linear_combination c ^ 2 / 64 * (a ^ 2 + b ^ 2 + c ^ 2) * hp
    exact ⟨_, not_isOfFinAddOrder_of_y_ne hn' (nonsingular_of_y_ne hcurve hy) hy⟩
  · rintro ⟨P, hP⟩
    match P, hP with
    | .zero, hP => exact absurd IsOfFinAddOrder.zero hP
    | .some x y h, hP =>
      have heq := equation_iff.mp h.1
      have hy : y ≠ 0 := by
        intro hy
        subst hy
        exact hP ((isOfFinAddOrder_iff hn' _).mpr (two_nsmul_of_y_eq h))
      refine ⟨(x ^ 2 - (n : ℚ) ^ 2) / y, 2 * n * x / y, (x ^ 2 + (n : ℚ) ^ 2) / y, ?_, ?_⟩
      · field_simp; ring
      · have e : (2⁻¹ : ℚ) * ((x ^ 2 - (n : ℚ) ^ 2) / y) * (2 * n * x / y)
            = n * (x ^ 3 - (n : ℚ) ^ 2 * x) / y ^ 2 := by
          field_simp
        rw [e, ← heq]
        field_simp

/-- A point of infinite order is the same as positive rank. -/
theorem exists_not_isOfFinAddOrder_iff_rank_ne_zero :
    (∃ P : (E n).Point, ¬ IsOfFinAddOrder P) ↔ Module.rank ℤ (E n).Point ≠ 0 := by
  rw [Ne, rank_eq_zero_iff, not_forall]
  refine exists_congr fun P => not_congr ?_
  rw [isOfFinAddOrder_iff_zsmul_eq_zero]

/-- **`n` is a congruent number if and only if `E_n(ℚ)` has positive rank.** -/
theorem congruentNumber_iff_rank {n : ℕ} (hn : n ≠ 0) :
    congruentNumber n ↔ Module.rank ℤ (E (n : ℚ)).Point ≠ 0 := by
  rw [congruentNumber_iff hn, exists_not_isOfFinAddOrder_iff_rank_ne_zero]

end CongruentTorsion
