/-
Copyright (c) 2026 MINGZE GAO. Released under the Apache 2.0 license.
-/
module

public import EffectiveBSD.Counts
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Computability.Partrec

/-!
# Residues, sign pairs and the square-reduced test

These finite arithmetic results require no input about elliptic curves.
In particular, a positive Boolean answer here expresses the equality of
the two representation counts on the squarefree part.
-/

@[expose] public section

set_option autoImplicit false

namespace EffectiveBSD

open Finset

theorem computable_tunnellDecision : Computable tunnellDecision :=
  primrec_tunnellDecision.to_comp

/-- The square mod 8 keeps track of the parity of the coordinate. -/
theorem sq_mod8_cases (x : ℕ) :
    (x % 2 = 0 ∧ (x ^ 2 % 8 = 0 ∨ x ^ 2 % 8 = 4)) ∨
    (x % 2 = 1 ∧ x ^ 2 % 8 = 1) := by
  by_cases ho : x % 2 = 1
  · exact Or.inr ⟨ho, sq_mod8_of_odd ho⟩
  refine Or.inl ⟨by omega, ?_⟩
  rw [Nat.pow_two, Nat.mul_mod]
  have h : x % 8 = 0 ∨ x % 8 = 2 ∨ x % 8 = 4 ∨ x % 8 = 6 := by omega
  rcases h with h | h | h | h <;> rw [h] <;> decide

/-- The two admissible odd residues, with the parity used by the fast counter. -/
theorem odd_form_residues {c n x y z : ℕ} (hc : c = 8 ∨ c = 32) (hn : n % 2 = 1)
    (h : ternaryValue 2 1 c x y z = n) :
    y % 2 = 1 ∧ ((n % 8 = 1 ∧ x % 2 = 0) ∨ (n % 8 = 3 ∧ x % 2 = 1)) := by
  have hx := sq_mod8_cases x
  have hy := sq_mod8_cases y
  unfold ternaryValue at h
  rcases hc with rfl | rfl <;> omega

/-- At a squarefree even index, the equation selects one parity of x modulo 16. -/
theorem even_form_residues {c n x y z : ℕ} (hc : c = 16 ∨ c = 64) (hn : n % 4 = 2)
    (h : ternaryValue 8 2 c x y z = n) :
    y % 2 = 1 ∧ ((n % 16 = 2 ∧ x % 2 = 0) ∨ (n % 16 = 10 ∧ x % 2 = 1)) := by
  have hx := sq_mod8_cases x
  have hy := sq_mod8_cases y
  unfold ternaryValue at h
  rcases hc with rfl | rfl <;> omega

theorem tunnellAB_zero {n : ℕ} (h : n % 8 = 5 ∨ n % 8 = 7) :
    tunnellA n = 0 ∧ tunnellB n = 0 := by
  have hz (c : ℕ) (hc : c = 8 ∨ c = 32) : ternaryCount 2 1 c n = 0 := by
    apply (ternaryCount_eq_zero_iff 2 1 c n (by decide) (by decide) (by omega)).mpr
    intro x y z he
    have hr := odd_form_residues hc (by omega) he
    omega
  exact ⟨hz 32 (Or.inr rfl), hz 8 (Or.inl rfl)⟩

theorem tunnellCD_zero {n : ℕ} (h : n % 8 = 6) :
    tunnellC n = 0 ∧ tunnellD n = 0 := by
  have hz (c : ℕ) (hc : c = 16 ∨ c = 64) : ternaryCount 8 2 c n = 0 := by
    apply (ternaryCount_eq_zero_iff 8 2 c n (by decide) (by decide) (by omega)).mpr
    intro x y z he
    have hr := even_form_residues hc (by omega) he
    omega
  exact ⟨hz 64 (Or.inr rfl), hz 16 (Or.inl rfl)⟩

theorem tunnellTest_eq_true_of_mod8 {n : ℕ}
    (h : n % 8 = 5 ∨ n % 8 = 6 ∨ n % 8 = 7) : tunnellTest n = true := by
  by_cases he : n % 8 = 6
  · obtain ⟨hC,hD⟩ := tunnellCD_zero he
    apply (tunnellTest_even (by omega)).mpr
    rw [hC, hD, Nat.mul_zero]
  · obtain ⟨hA,hB⟩ := tunnellAB_zero (n := n) (by omega)
    apply (tunnellTest_odd (by omega)).mpr
    rw [hA, hB, Nat.mul_zero]

theorem tunnellDecision_eq_true_of_mod8 {n : ℕ}
    (h : n % 8 = 5 ∨ n % 8 = 6 ∨ n % 8 = 7) : tunnellDecision n = true := by
  rw [tunnellDecision_of_pos (by omega)]
  apply tunnellTest_eq_true_of_mod8
  rwa [squarefreePart_mod8_eq (by omega)]

/-- Whenever each y is positive, changing its sign pairs the integer solutions.
The proof uses the multiplicity formula in place of an involution. -/
theorem two_dvd_ternaryCount {a b c n : ℕ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (hy : ∀ x y z : ℕ, ternaryValue a b c x y z = n → y ≠ 0) :
    2 ∣ ternaryCount a b c n := by
  rw [ternaryCount_eq_card a b c n hb, card_signedRepresentatives]
  apply dvd_sum
  rintro ⟨x,y,z⟩ h
  have hne := hy x y z ((mem_absoluteRepresentatives ha hb hc).mp h)
  have hw : signWeight y = 2 := ite_eq_right hne
  change 2 ∣ signWeight x * (signWeight y * signWeight z)
  rw [hw]
  exact dvd_mul_of_dvd_right (dvd_mul_right _ _) _

theorem two_dvd_tunnellAB {n : ℕ} (hn : n % 2 = 1) :
    2 ∣ tunnellA n ∧ 2 ∣ tunnellB n := by
  have hd (c : ℕ) (hc : c = 8 ∨ c = 32) : 2 ∣ ternaryCount 2 1 c n := by
    apply two_dvd_ternaryCount (by decide) (by decide) (by omega)
    intro x y z h
    have ho := (odd_form_residues hc hn h).1
    omega
  exact ⟨hd 32 (Or.inr rfl), hd 8 (Or.inl rfl)⟩

theorem two_dvd_tunnellCD {n : ℕ} (hn : n % 4 = 2) :
    2 ∣ tunnellC n ∧ 2 ∣ tunnellD n := by
  have hd (c : ℕ) (hc : c = 16 ∨ c = 64) : 2 ∣ ternaryCount 8 2 c n := by
    apply two_dvd_ternaryCount (by decide) (by decide) (by omega)
    intro x y z h
    have ho := (even_form_residues hc hn h).1
    omega
  exact ⟨hd 64 (Or.inr rfl), hd 16 (Or.inl rfl)⟩

/-- Doubling z sends the solutions with last weight 4c bijectively onto
those with last weight c and even z. -/
theorem count_even_last {a b c : ℕ} (n : ℕ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) :
    ternaryCount a b (4 * c) n =
      ((signedRepresentatives a b c n).filter fun p => 2 ∣ p.2.2).card := by
  have hd (x y z : ℤ) :
      (x,y,z) ∈ signedRepresentatives a b (4 * c) n ↔
        (x,y,2*z) ∈ signedRepresentatives a b c n := by
    rw [mem_signedRepresentatives ha hb (Nat.mul_pos (by decide) hc),
      mem_signedRepresentatives ha hb hc]
    have hlast : ((4 * c : ℕ) : ℤ) * z ^ 2 = (c : ℤ) * (2 * z) ^ 2 := by
      rw [Nat.cast_mul, Nat.cast_ofNat, mul_pow, show (2 : ℤ)^2 = 4 by decide]
      rw [mul_assoc, mul_left_comm]
    rw [hlast]
  rw [ternaryCount_eq_card a b (4 * c) n hb]
  apply card_bij fun p _ => (p.1, p.2.1, 2 * p.2.2)
  · rintro ⟨x,y,z⟩ h
    exact mem_filter.mpr ⟨(hd x y z).mp h, dvd_mul_right _ _⟩
  · rintro ⟨x,y,z⟩ _ ⟨u,v,w⟩ _ h
    simp only [Prod.mk.injEq] at h ⊢
    exact ⟨h.1, h.2.1, by omega⟩
  · rintro ⟨x,y,z⟩ h
    obtain ⟨hs, h2⟩ := mem_filter.mp h
    change 2 ∣ z at h2
    obtain ⟨w,rfl⟩ := h2
    exact ⟨(x,y,w), (hd x y w).mpr hs, rfl⟩

/-- Weight a signed integer representative by +1 for even z and −1 for odd z. -/
def signedThetaSum (a b c n : ℕ) : ℤ :=
  ∑ p ∈ signedRepresentatives a b c n, if 2 ∣ p.2.2 then (1 : ℤ) else -1

theorem signedThetaSum_eq {a b c : ℕ} (n : ℕ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) :
    signedThetaSum a b c n =
      2 * (ternaryCount a b (4*c) n : ℤ) - (ternaryCount a b c n : ℤ) := by
  have hs := card_filter_add_card_filter_not (s := signedRepresentatives a b c n)
    (fun p => 2 ∣ p.2.2)
  rw [signedThetaSum, sum_ite, sum_const, sum_const, nsmul_eq_mul, nsmul_eq_mul,
    mul_one, mul_neg_one, count_even_last n ha hb hc, ternaryCount_eq_card a b c n hb]
  omega

/-- The normalized integer coefficient in the odd and even Tunnell tests.
The division by two is exact whenever the input is not a multiple of four. -/
def tunnellCoefficient (n : ℕ) : ℤ :=
  if n % 2 = 1 then (tunnellA n : ℤ) - ((tunnellB n / 2 : ℕ) : ℤ)
  else (tunnellC n : ℤ) - ((tunnellD n / 2 : ℕ) : ℤ)

theorem twice_tunnellCoefficient_odd {n : ℕ} (hn : n % 2 = 1) :
    2 * tunnellCoefficient n = signedThetaSum 2 1 8 n := by
  rw [tunnellCoefficient, ite_eq_left hn,
    signedThetaSum_eq n (by decide) (by decide) (by decide)]
  change 2 * _ = 2 * (tunnellA n : ℤ) - (tunnellB n : ℤ)
  have hd := (two_dvd_tunnellAB hn).2
  omega

theorem twice_tunnellCoefficient_even {n : ℕ} (hn : n % 4 = 2) :
    2 * tunnellCoefficient n = signedThetaSum 8 2 16 n := by
  have h : n % 2 ≠ 1 := by omega
  rw [tunnellCoefficient, ite_eq_right h,
    signedThetaSum_eq n (by decide) (by decide) (by decide)]
  change 2 * _ = 2 * (tunnellC n : ℤ) - (tunnellD n : ℤ)
  have hd := (two_dvd_tunnellCD hn).2
  omega

theorem tunnellTest_eq_true_iff_coefficient_zero {n : ℕ} (hn : ¬ 4 ∣ n) :
    tunnellTest n = true ↔ tunnellCoefficient n = 0 := by
  by_cases ho : n % 2 = 1
  · rw [tunnellTest_odd ho, tunnellCoefficient, ite_eq_left ho]
    have hd := (two_dvd_tunnellAB ho).2
    omega
  · rw [tunnellTest_even (by omega), tunnellCoefficient, ite_eq_right ho]
    have hd := (two_dvd_tunnellCD (n := n) (by omega)).2
    omega

theorem tunnellDecision_eq_true_iff_coefficient_zero {n : ℕ} (hn : 0 < n) :
    tunnellDecision n = true ↔ tunnellCoefficient (squarefreePart n) = 0 := by
  rw [tunnellDecision_of_pos hn]
  apply tunnellTest_eq_true_iff_coefficient_zero
  intro h
  have hu := Nat.isUnit_iff.mp (squarefree_squarefreePart hn 2 h)
  omega

/-! ## The elementary coefficient normalization in Tunnell's Theorem 1 -/

/-- Select the y-coordinate in the class 1 mod 4. -/
def thetaSection (t m : ℕ) : Finset (ℤ × ℤ × ℤ) :=
  (signedRepresentatives t 1 8 m).filter fun p => p.2.1 % 4 = 1

/-- Index the selected coordinates as y = 4h + 1, with h signed. -/
def thetaIndices (t m : ℕ) : Finset (ℤ × ℤ × ℤ) :=
  (thetaSection t m).image fun p => (p.1, p.2.1 / 4, p.2.2)

theorem mem_thetaIndices {t m : ℕ} (ht : 0 < t) {x h z : ℤ} :
    (x,h,z) ∈ thetaIndices t m ↔
      (t : ℤ) * x ^ 2 + (4*h + 1) ^ 2 + 8 * z ^ 2 = (m : ℤ) := by
  have hsec (u v w : ℤ) : (u,v,w) ∈ thetaSection t m ↔
      ((t : ℤ) * u ^ 2 + v ^ 2 + 8 * w ^ 2 = (m : ℤ) ∧ v % 4 = 1) := by
    rw [thetaSection, mem_filter, mem_signedRepresentatives ht (by decide) (by decide)]
    simp
  rw [thetaIndices, mem_image]
  constructor
  · rintro ⟨⟨u,v,w⟩, hmem, heq⟩
    obtain ⟨he, hv⟩ := (hsec u v w).mp hmem
    simp only [Prod.mk.injEq] at heq
    obtain ⟨rfl,rfl,rfl⟩ := heq
    rwa [show 4 * (v / 4) + 1 = v by omega]
  · intro he
    refine ⟨(x,4*h+1,z), (hsec _ _ _).mpr ⟨he, by omega⟩, ?_⟩
    change (x, (4*h+1)/4, z) = (x,h,z)
    rw [show (4*h+1)/4 = h by omega]

/-- Finite coefficient of the product of the binary and unary theta series.
Each triple satisfies m = t x² + (4h+1)² + 8z² and contributes (−1)^z. -/
def thetaCoefficient (t m : ℕ) : ℤ :=
  ∑ p ∈ thetaIndices t m, if 2 ∣ p.2.2 then (1 : ℤ) else -1

private theorem thetaSection_sum (t m : ℕ) :
    (∑ p ∈ thetaSection t m, if 2 ∣ p.2.2 then (1 : ℤ) else -1) =
      thetaCoefficient t m := by
  unfold thetaCoefficient
  apply sum_bij fun p _ => (p.1, p.2.1 / 4, p.2.2)
  · exact fun p hp => mem_image_of_mem _ hp
  · rintro ⟨x,y,z⟩ hp ⟨u,v,w⟩ hq he
    have hy : y % 4 = 1 := (mem_filter.mp hp).2
    have hv : v % 4 = 1 := (mem_filter.mp hq).2
    simp only [Prod.mk.injEq] at he ⊢
    omega
  · intro p hp
    obtain ⟨q,hq,he⟩ := mem_image.mp hp
    exact ⟨q,hq,he⟩
  · exact fun _ _ => rfl

theorem signedThetaSum_eq_twice_thetaCoefficient {t m : ℕ} (ht : t = 2 ∨ t = 4)
    (hm : m % 2 = 1) : signedThetaSum t 1 8 m = 2 * thetaCoefficient t m := by
  let S := signedRepresentatives t 1 8 m
  let w := fun p : ℤ × ℤ × ℤ => if 2 ∣ p.2.2 then (1 : ℤ) else -1
  have hflip (x y z : ℤ) : (x,y,z) ∈ S ↔ (x,-y,z) ∈ S := by
    simp only [S, mem_signedRepresentatives_iff_abs, Int.natAbs_neg]
  have hodd (x y z : ℤ) (h : (x,y,z) ∈ S) : y % 2 = 1 := by
    rw [mem_signedRepresentatives_iff_abs,
      mem_absoluteRepresentatives (by omega) (by decide) (by decide)] at h
    unfold ternaryValue at h
    have hy := sq_mod8_cases y.natAbs
    rcases ht with rfl | rfl <;> omega
  have heq : (∑ p ∈ S with p.2.1 % 4 = 1, w p) =
      ∑ p ∈ S with ¬ p.2.1 % 4 = 1, w p := by
    apply sum_bij fun p _ => (p.1,-p.2.1,p.2.2)
    · rintro ⟨x,y,z⟩ h
      obtain ⟨hs,hr⟩ := mem_filter.mp h
      change y % 4 = 1 at hr
      exact mem_filter.mpr ⟨(hflip x y z).mp hs, show ¬ (-y) % 4 = 1 by omega⟩
    · rintro ⟨x,y,z⟩ _ ⟨u,v,r⟩ _ h
      simpa using h
    · rintro ⟨x,y,z⟩ h
      obtain ⟨hs,hr⟩ := mem_filter.mp h
      have ho := hodd x y z hs
      change ¬ y % 4 = 1 at hr
      exact ⟨(x,-y,z), mem_filter.mpr ⟨(hflip x y z).mp hs,
        show (-y) % 4 = 1 by omega⟩, by simp⟩
    · exact fun _ _ => rfl
  change (∑ p ∈ S, w p) = 2 * thetaCoefficient t m
  rw [← sum_filter_add_sum_filter_not S (fun p => p.2.1 % 4 = 1) w, ← heq, two_mul]
  exact congrArg (fun u => u + u) (thetaSection_sum t m)

/-- The even equation reduces to the t = 4 equation after dividing by two. -/
theorem even_signedRepresentatives (m : ℕ) :
    signedRepresentatives 8 2 16 (2 * m) = signedRepresentatives 4 1 8 m := by
  apply Finset.ext
  rintro ⟨x,y,z⟩
  rw [mem_signedRepresentatives (by decide) (by decide) (by decide),
    mem_signedRepresentatives (by decide) (by decide) (by decide)]
  simp only [Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]
  omega

/-- Tunnell's a(n) as a finite signed sum. -/
theorem tunnellCoefficient_odd {n : ℕ} (hn : n % 2 = 1) :
    tunnellCoefficient n = thetaCoefficient 2 n := by
  have h := twice_tunnellCoefficient_odd hn
  rw [signedThetaSum_eq_twice_thetaCoefficient (Or.inl rfl) hn] at h
  omega

/-- Tunnell's b(m) for n = 2m as a finite signed sum. -/
theorem tunnellCoefficient_two_mul {m : ℕ} (hm : m % 2 = 1) :
    tunnellCoefficient (2*m) = thetaCoefficient 4 m := by
  have h := twice_tunnellCoefficient_even (n := 2*m) (by omega)
  have hs : signedThetaSum 8 2 16 (2*m) = signedThetaSum 4 1 8 m := by
    unfold signedThetaSum
    rw [even_signedRepresentatives]
  rw [hs, signedThetaSum_eq_twice_thetaCoefficient (Or.inr rfl) hm] at h
  omega

end EffectiveBSD
