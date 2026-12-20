/-
Copyright (c) 2026 MINGZE GAO. Released under the Apache 2.0 license.
-/
module

public import EffectiveBSD.Squarefree
public import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
public import Mathlib.Algebra.Order.Ring.Int
public import Mathlib.Data.Set.Card

/-!
# Exact signed Tunnell counts

The executable counter enumerates the nonnegative first and third coordinates.
At most one nonnegative middle coordinate is possible. An integer square root
gives the candidate, and evaluating the original equation checks it even when
natural subtraction truncated a negative residual. The proof partitions all
integer representatives by their absolute values.
-/

@[expose] public section

set_option autoImplicit false

namespace EffectiveBSD

open Finset

/-- The exclusive coordinate bound for a term of weight a and target n. -/
def coordinateBound (a n : ℕ) : ℕ := (n / a).sqrt + 1

/-- Number of integers of absolute value k. -/
def signWeight (k : ℕ) : ℕ := if k = 0 then 1 else 2

/-- Diagonal ternary form on nonnegative coordinates. -/
def ternaryValue (a b c x y z : ℕ) : ℕ :=
  a * x ^ 2 + b * y ^ 2 + c * z ^ 2

/-- For fixed x,z this is the only possible nonnegative y when b is positive. -/
def middleCandidate (a b c n x z : ℕ) : ℕ :=
  ((n - (a * x ^ 2 + c * z ^ 2)) / b).sqrt

/-- Signed contribution of one pair of absolute values. -/
def pairCount (a b c n x z : ℕ) : ℕ :=
  let y := middleCandidate a b c n x z
  if ternaryValue a b c x y z = n then signWeight x * (signWeight y * signWeight z)
  else 0

/-- The two loops have at most (⌊√n⌋ + 1)² iterations in total. -/
def ternaryCount (a b c n : ℕ) : ℕ :=
  ∑ x ∈ range (coordinateBound a n),
    ∑ z ∈ range (coordinateBound c n), pairCount a b c n x z

/-- Odd input, last coefficient 32. -/
def tunnellA : ℕ → ℕ := ternaryCount 2 1 32
/-- Odd input, last coefficient 8. -/
def tunnellB : ℕ → ℕ := ternaryCount 2 1 8
/-- Even input, last coefficient 64. -/
def tunnellC : ℕ → ℕ := ternaryCount 8 2 64
/-- Even input, last coefficient 16. -/
def tunnellD : ℕ → ℕ := ternaryCount 8 2 16

/-- Raw test. The number-theoretic criterion uses squarefree inputs. -/
def tunnellTest (n : ℕ) : Bool :=
  if n % 2 = 1 then decide (2 * tunnellA n = tunnellB n)
  else decide (2 * tunnellC n = tunnellD n)

/-- Square-reduced test, returning false on zero. -/
def tunnellDecision (n : ℕ) : Bool :=
  if n = 0 then false else tunnellTest (squarefreePart n)

theorem tunnellTest_odd {n : ℕ} (h : n % 2 = 1) :
    tunnellTest n = true ↔ 2 * tunnellA n = tunnellB n := by
  simp [tunnellTest, h]

theorem tunnellTest_even {n : ℕ} (h : n % 2 = 0) :
    tunnellTest n = true ↔ 2 * tunnellC n = tunnellD n := by
  simp [tunnellTest, h]

@[simp] theorem tunnellDecision_zero : tunnellDecision 0 = false := rfl

theorem tunnellDecision_of_pos {n : ℕ} (h : 0 < n) :
    tunnellDecision n = tunnellTest (squarefreePart n) := by
  simp [tunnellDecision, h.ne']

theorem lt_coordinateBound_iff {a n x : ℕ} (ha : 0 < a) :
    x < coordinateBound a n ↔ a * x ^ 2 ≤ n := by
  rw [coordinateBound, Nat.lt_succ_iff, Nat.le_sqrt', Nat.le_div_iff_mul_le ha, Nat.mul_comm]

theorem coordinateBound_le (a n : ℕ) :
    coordinateBound a n ≤ n.sqrt + 1 :=
  Nat.succ_le_succ (Nat.sqrt_le_sqrt (Nat.div_le_self n a))

theorem middleCandidate_lt (a b c n x z : ℕ) :
    middleCandidate a b c n x z < coordinateBound b n :=
  Nat.lt_succ_of_le (Nat.sqrt_le_sqrt (Nat.div_le_div_right (Nat.sub_le _ _)))

theorem middleCandidate_eq {a b c n x y z : ℕ} (hb : 0 < b)
    (h : ternaryValue a b c x y z = n) : middleCandidate a b c n x z = y := by
  unfold ternaryValue at h
  have hres : n - (a * x ^ 2 + c * z ^ 2) = b * y ^ 2 := by omega
  rw [middleCandidate, hres, Nat.mul_div_cancel_left _ hb, Nat.sqrt_eq']

/-- The bounded box, filtered by the equation in nonnegative coordinates. -/
def absoluteRepresentatives (a b c n : ℕ) : Finset (ℕ × ℕ × ℕ) :=
  ((range (coordinateBound a n)) ×ˢ
    (range (coordinateBound b n)) ×ˢ (range (coordinateBound c n))).filter
      fun t => ternaryValue a b c t.1 t.2.1 t.2.2 = n

theorem mem_absoluteRepresentatives {a b c n x y z : ℕ}
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) :
    (x, y, z) ∈ absoluteRepresentatives a b c n ↔ ternaryValue a b c x y z = n := by
  rw [absoluteRepresentatives, mem_filter, mem_product, mem_product, mem_range,
    mem_range, mem_range, lt_coordinateBound_iff ha, lt_coordinateBound_iff hb,
    lt_coordinateBound_iff hc]
  simp only [ternaryValue]
  omega

/-- Every allowed sign, with zero present only once. -/
def signedValues (k : ℕ) : Finset ℤ := {(k : ℤ), -(k : ℤ)}

theorem mem_signedValues {u : ℤ} {k : ℕ} : u ∈ signedValues k ↔ u.natAbs = k := by
  simp only [signedValues, mem_insert, mem_singleton]
  omega

theorem card_signedValues (k : ℕ) : (signedValues k).card = signWeight k := by
  by_cases h : k = 0
  · simp [signedValues, signWeight, h]
  · have hne : (k : ℤ) ≠ -(k : ℤ) := by omega
    simp [signedValues, signWeight, h, hne]

/-- One fiber of the coordinatewise absolute value map. -/
def signedFiber (t : ℕ × ℕ × ℕ) : Finset (ℤ × ℤ × ℤ) :=
  signedValues t.1 ×ˢ signedValues t.2.1 ×ˢ signedValues t.2.2

theorem mem_signedFiber {p : ℤ × ℤ × ℤ} {t : ℕ × ℕ × ℕ} :
    p ∈ signedFiber t ↔ (p.1.natAbs, p.2.1.natAbs, p.2.2.natAbs) = t := by
  rcases p with ⟨x,y,z⟩
  rcases t with ⟨j,k,l⟩
  simp only [signedFiber, mem_product, mem_signedValues, Prod.mk.injEq]

theorem card_signedFiber (t : ℕ × ℕ × ℕ) :
    (signedFiber t).card = signWeight t.1 * (signWeight t.2.1 * signWeight t.2.2) := by
  simp only [signedFiber, card_product, card_signedValues]

/-- Finite specification of the ordered signed triples. -/
def signedRepresentatives (a b c n : ℕ) : Finset (ℤ × ℤ × ℤ) :=
  (absoluteRepresentatives a b c n).biUnion signedFiber

theorem mem_signedRepresentatives_iff_abs {a b c n : ℕ} {x y z : ℤ} :
    (x,y,z) ∈ signedRepresentatives a b c n ↔
      (x.natAbs,y.natAbs,z.natAbs) ∈ absoluteRepresentatives a b c n := by
  rw [signedRepresentatives, mem_biUnion]
  constructor
  · rintro ⟨t, ht, hp⟩
    exact (mem_signedFiber.mp hp).symm ▸ ht
  · exact fun h => ⟨_, h, mem_signedFiber.mpr rfl⟩

theorem mem_signedRepresentatives {a b c n : ℕ} {x y z : ℤ}
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) :
    (x,y,z) ∈ signedRepresentatives a b c n ↔
      (a : ℤ) * x ^ 2 + (b : ℤ) * y ^ 2 + (c : ℤ) * z ^ 2 = (n : ℤ) := by
  rw [mem_signedRepresentatives_iff_abs, mem_absoluteRepresentatives ha hb hc,
    ← Int.ofNat_inj]
  simp only [ternaryValue, Nat.cast_add, Nat.cast_mul, pow_two, Int.natAbs_mul_self']

/-- Each fiber contributes a product of three independent sign multiplicities. -/
theorem card_signedRepresentatives (a b c n : ℕ) :
    (signedRepresentatives a b c n).card =
      ∑ t ∈ absoluteRepresentatives a b c n,
        signWeight t.1 * (signWeight t.2.1 * signWeight t.2.2) := by
  unfold signedRepresentatives
  rw [card_biUnion]
  · exact sum_congr rfl fun t _ => card_signedFiber t
  · intro t _ u _ hne
    exact disjoint_left.mpr fun _ ht hu =>
      hne ((mem_signedFiber.mp ht).symm.trans (mem_signedFiber.mp hu))

theorem sum_middle_eq_pairCount {a b c n x z : ℕ} (hb : 0 < b) :
    (∑ y ∈ range (coordinateBound b n), if ternaryValue a b c x y z = n then
      signWeight x * (signWeight y * signWeight z) else 0) = pairCount a b c n x z := by
  rw [sum_eq_single_of_mem _ (mem_range.mpr (middleCandidate_lt a b c n x z))]
  · rfl
  · intro y _ hy
    exact ite_eq_right fun h => hy (middleCandidate_eq hb h).symm

/-- The two-loop counter agrees with the finite set specification. -/
theorem ternaryCount_eq_card (a b c n : ℕ) (hb : 0 < b) :
    ternaryCount a b c n = (signedRepresentatives a b c n).card := by
  rw [card_signedRepresentatives, absoluteRepresentatives, sum_filter, sum_product]
  unfold ternaryCount
  refine sum_congr rfl fun x _ => ?_
  rw [sum_product_right]
  exact sum_congr rfl fun z _ => (sum_middle_eq_pairCount hb).symm

/-- Equality with the unrestricted integer count, including signs, zeros and order. -/
theorem ternaryCount_eq_ncard (a b c n : ℕ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) :
    ternaryCount a b c n =
      {p : ℤ × ℤ × ℤ |
        (a : ℤ) * p.1 ^ 2 + (b : ℤ) * p.2.1 ^ 2 + (c : ℤ) * p.2.2 ^ 2 = (n : ℤ)}.ncard := by
  rw [ternaryCount_eq_card a b c n hb, ← Set.ncard_coe_finset]
  apply congrArg Set.ncard
  exact Set.ext fun ⟨_,_,_⟩ => mem_signedRepresentatives ha hb hc

theorem tunnellA_eq_ncard (n : ℕ) :
    tunnellA n = {p : ℤ × ℤ × ℤ |
      2 * p.1 ^ 2 + p.2.1 ^ 2 + 32 * p.2.2 ^ 2 = (n : ℤ)}.ncard := by
  simpa [tunnellA] using ternaryCount_eq_ncard 2 1 32 n (by decide) (by decide) (by decide)

theorem tunnellB_eq_ncard (n : ℕ) :
    tunnellB n = {p : ℤ × ℤ × ℤ |
      2 * p.1 ^ 2 + p.2.1 ^ 2 + 8 * p.2.2 ^ 2 = (n : ℤ)}.ncard := by
  simpa [tunnellB] using ternaryCount_eq_ncard 2 1 8 n (by decide) (by decide) (by decide)

theorem tunnellC_eq_ncard (n : ℕ) :
    tunnellC n = {p : ℤ × ℤ × ℤ |
      8 * p.1 ^ 2 + 2 * p.2.1 ^ 2 + 64 * p.2.2 ^ 2 = (n : ℤ)}.ncard := by
  simpa [tunnellC] using ternaryCount_eq_ncard 8 2 64 n (by decide) (by decide) (by decide)

theorem tunnellD_eq_ncard (n : ℕ) :
    tunnellD n = {p : ℤ × ℤ × ℤ |
      8 * p.1 ^ 2 + 2 * p.2.1 ^ 2 + 16 * p.2.2 ^ 2 = (n : ℤ)}.ncard := by
  simpa [tunnellD] using ternaryCount_eq_ncard 8 2 16 n (by decide) (by decide) (by decide)

/-- Vanishing reduces to the absence of a nonnegative representative. -/
theorem ternaryCount_eq_zero_iff (a b c n : ℕ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) :
    ternaryCount a b c n = 0 ↔ ∀ x y z : ℕ, ternaryValue a b c x y z ≠ n := by
  rw [ternaryCount_eq_card a b c n hb, card_eq_zero]
  constructor
  · intro h x y z hxyz
    have hm : ((x : ℤ), (y : ℤ), (z : ℤ)) ∈ signedRepresentatives a b c n := by
      exact mem_biUnion.mpr ⟨(x,y,z), (mem_absoluteRepresentatives ha hb hc).mpr hxyz,
        mem_signedFiber.mpr (by simp)⟩
    rw [h] at hm
    exact notMem_empty _ hm
  · intro h
    apply eq_empty_of_forall_notMem
    intro p hp
    obtain ⟨⟨x,y,z⟩, hr, _⟩ := mem_biUnion.mp hp
    exact h x y z ((mem_absoluteRepresentatives ha hb hc).mp hr)

section PrimitiveRecursion

variable {α : Type} [Primcodable α]

/-- A bounded sum of primitive recursive natural numbers is primitive recursive. -/
theorem primrec_sum_range {f : α → ℕ} {g : α → ℕ → ℕ}
    (hf : Primrec f) (hg : Primrec₂ g) :
    Primrec fun x => ∑ i ∈ range (f x), g x i := by
  refine (Primrec.nat_rec' (h := fun x p => p.2 + g x p.1)
    hf (Primrec.const 0) (Primrec.nat_add.comp (Primrec.snd.comp .snd)
      (hg.comp .fst (Primrec.fst.comp .snd)))).of_eq fun x => ?_
  induction f x with
  | zero => simp
  | succ n ih => simp only [sum_range_succ, ih]

theorem primrec_coordinateBound (a : ℕ) : Primrec (coordinateBound a) :=
  Primrec.succ.comp (primrec_natSqrt.comp (Primrec.nat_div.comp .id (Primrec.const a)))

theorem primrec_signWeight : Primrec signWeight :=
  Primrec.ite (Primrec.eq.comp .id (Primrec.const 0)) (Primrec.const 1) (Primrec.const 2)

private theorem primrec_weightedSquare (a : ℕ) {x : α → ℕ} (hx : Primrec x) :
    Primrec fun p => a * (x p) ^ 2 := by
  simp only [Nat.pow_two]
  exact Primrec.nat_mul.comp (Primrec.const a) (Primrec.nat_mul.comp hx hx)

private theorem primrec_pairCount_of (a b c : ℕ) {n x z : α → ℕ}
    (hn : Primrec n) (hx : Primrec x) (hz : Primrec z) :
    Primrec fun p => pairCount a b c (n p) (x p) (z p) := by
  have hx' := primrec_weightedSquare a hx
  have hz' := primrec_weightedSquare c hz
  have hy : Primrec fun p => middleCandidate a b c (n p) (x p) (z p) :=
    primrec_natSqrt.comp (Primrec.nat_div.comp
      (Primrec.nat_sub.comp hn (Primrec.nat_add.comp hx' hz')) (Primrec.const b))
  exact Primrec.ite
    (Primrec.eq.comp (Primrec.nat_add.comp
      (Primrec.nat_add.comp hx' (primrec_weightedSquare b hy)) hz') hn)
    (Primrec.nat_mul.comp (primrec_signWeight.comp hx)
      (Primrec.nat_mul.comp (primrec_signWeight.comp hy) (primrec_signWeight.comp hz)))
    (Primrec.const 0)

/-- Uniformity in the target n for each fixed diagonal ternary form. -/
theorem primrec_ternaryCount (a b c : ℕ) : Primrec (ternaryCount a b c) := by
  apply primrec_sum_range (primrec_coordinateBound a)
  apply Primrec₂.mk
  apply primrec_sum_range ((primrec_coordinateBound c).comp .fst)
  apply Primrec₂.mk
  exact primrec_pairCount_of a b c (Primrec.fst.comp .fst) (Primrec.snd.comp .fst) .snd

theorem primrec_tunnellTest : Primrec tunnellTest :=
  Primrec.ite (Primrec.eq.comp (Primrec.nat_mod.comp .id (Primrec.const 2)) (Primrec.const 1))
    (Primrec.eq.comp (Primrec.nat_mul.comp (Primrec.const 2)
      (primrec_ternaryCount 2 1 32)) (primrec_ternaryCount 2 1 8)).decide
    (Primrec.eq.comp (Primrec.nat_mul.comp (Primrec.const 2)
      (primrec_ternaryCount 8 2 64)) (primrec_ternaryCount 8 2 16)).decide

theorem primrec_tunnellDecision : Primrec tunnellDecision :=
  Primrec.ite (Primrec.eq.comp .id (Primrec.const 0)) (Primrec.const false)
    (primrec_tunnellTest.comp primrec_squarefreePart)

end PrimitiveRecursion

end EffectiveBSD
