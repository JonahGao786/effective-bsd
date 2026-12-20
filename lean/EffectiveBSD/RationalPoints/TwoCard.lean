/-
Copyright (c) 2026 MINGZE GAO. Released under the Apache 2.0 license.
-/
/-
Computing the exact cardinality of the kernel of doubling.
The coordinate z = 4x makes the torsion cubic monic and integral whenever
the input equation has integral coefficients. The extra quartic root
z = 0 is harmless because each candidate must pass the nonsingularity test.
-/
import EffectiveBSD.RationalPoints.FiberGeometry
import EffectiveBSD.RationalPoints.PointArithmetic
import EffectiveBSD.RationalPoints.BoundedSearch
import Mathlib.Data.Set.Card

namespace EffectiveBSD.RationalPoints

open QCode Model WeierstrassCurve

def torsionPoly (c : Model) : Quartic :=
  (neg (b₂ c), neg (mul (lit 8) (b₄ c)), neg (mul (lit 16) (b₆ c)), lit 0)

def torsionX (c : Model) (i : ℕ) : QCode :=
  div (Quartic.candidate (torsionPoly c) i) (lit 4)

def torsionXY (c : Model) (i : ℕ) : XY :=
  let x := torsionX c i
  (x, div (neg (linearY c x)) (lit 2))

def torsionTest (c : Model) (i : ℕ) : Bool := good c (torsionXY c i)

def twoCount (c : Model) : ℕ :=
  boundedCount (torsionTest c) (Quartic.span (torsionPoly c)) + 1

theorem prim_torsionPoly : Primrec torsionPoly :=
  (prim_neg.comp prim_b₂).pair
    ((prim_neg.comp (prim_mul.comp (.const _) prim_b₄)).pair
      ((prim_neg.comp (prim_mul.comp (.const _) prim_b₆)).pair (.const _)))

theorem prim_torsionX : Primrec₂ torsionX :=
  Primrec₂.mk (prim_div.comp
    (Quartic.prim_candidate.comp (prim_torsionPoly.comp .fst) .snd) (.const _))

theorem prim_torsionXY : Primrec₂ torsionXY := by
  apply Primrec₂.mk
  have x : Primrec fun a : Model × ℕ => torsionX a.1 a.2 := prim_torsionX.comp .fst .snd
  exact x.pair (prim_div.comp (prim_neg.comp (prim_linearY.comp .fst x)) (.const _))

theorem prim_torsionTest : Primrec₂ torsionTest :=
  Primrec₂.mk (prim_good.comp .fst (prim_torsionXY.comp .fst .snd))

theorem prim_twoCount : Primrec twoCount :=
  Primrec.succ.comp ((prim_boundedCount prim_torsionTest).comp .id
    (Quartic.prim_span.comp prim_torsionPoly))

theorem torsionX_injective (c : Model) : Function.Injective fun i => val (torsionX c i) := by
  intro i j h
  apply Quartic.candidate_injective (torsionPoly c)
  simp only [torsionX, val_div, val_lit] at h
  exact (div_left_inj' (by norm_num : ((4 : ℕ) : ℚ) ≠ 0)).mp h

theorem torsionY_fixed (c : Model) (i : ℕ) :
    val (torsionXY c i).2 =
      (curve c).toAffine.negY (val (torsionXY c i).1) (val (torsionXY c i).2) := by
  simp [torsionXY, linearY, Affine.negY, curve]
  ring

theorem torsion_abscissa {c : Model} {x y : ℚ}
    {hp : (curve c).toAffine.Nonsingular x y}
    (h : (2 : ℕ) • (Affine.Point.some x y hp) = 0) :
    Quartic.Holds (torsionPoly c) (4*x) := by
  rw [two_nsmul] at h
  have hx := Affine.Point.isRoot_twoTorsionPolynomial_of_add_self hp h
  rw [Polynomial.IsRoot.def, WeierstrassCurve.eval_toPoly_twoTorsionPolynomial] at hx
  simp [Quartic.Holds, torsionPoly]
  linear_combination 64*x * hx

theorem torsion_complete {c : Model} {x y : ℚ}
    {hp : (curve c).toAffine.Nonsingular x y}
    (h : (2 : ℕ) • (Affine.Point.some x y hp) = 0) :
    ∃ i < Quartic.span (torsionPoly c), torsionTest c i = true ∧
      readPoint c (some (torsionXY c i)) = Affine.Point.some x y hp := by
  obtain ⟨i, hi, hz⟩ := Quartic.exists_index (torsion_abscissa (c := c) h)
  have hx : val (torsionX c i) = x := by simp [torsionX, hz]
  have hneg : y = (curve c).toAffine.negY x y := by
    by_contra hne
    rw [two_nsmul, Affine.Point.add_self_of_Y_ne hne] at h
    exact Affine.Point.some_ne_zero _ h
  have hy : val (torsionXY c i).2 = y := by
    simp [torsionXY, linearY, hx]
    change y = -y - val (a₁ c)*x - val (a₃ c) at hneg
    linear_combination -hneg / 2
  refine ⟨i, hi, ?_, (represents_of_eq (torsionXY c i) hp hx hy).read⟩
  apply (good_iff c (torsionXY c i)).mpr
  change (curve c).toAffine.Nonsingular (val (torsionX c i)) (val (torsionXY c i).2)
  rw [hx, hy]
  exact hp

/-- The abstract kernel used by the index formula. -/
abbrev twoKernel (c : Model) := (nsmulAddMonoidHom (α := Points c) 2).ker

theorem twoCount_eq (c : Model) : twoCount c = Nat.card (twoKernel c) := by
  classical
  let s := (Finset.range (Quartic.span (torsionPoly c))).filter fun i => torsionTest c i = true
  let f : ℕ → Points c := fun i => readPoint c (some (torsionXY c i))
  have hf : ∀ i ∈ s, ∃ h : (curve c).toAffine.Nonsingular
      (val (torsionXY c i).1) (val (torsionXY c i).2), f i = .some _ _ h := by
    intro i hi
    have h := (good_iff c (torsionXY c i)).mp (Finset.mem_filter.mp hi).2
    exact ⟨h, (Represents.affine (c := c) _ h).read⟩
  have hinj : Set.InjOn f (s : Set ℕ) := by
    intro i hi j hj he
    obtain ⟨_, hi'⟩ := hf i hi
    obtain ⟨_, hj'⟩ := hf j hj
    rw [hi', hj'] at he
    exact torsionX_injective c (Affine.Point.some.inj he).1
  have hzero : (0 : Points c) ∉ s.image f := by
    intro h
    obtain ⟨i, hi, he⟩ := Finset.mem_image.mp h
    obtain ⟨_, hi'⟩ := hf i hi
    exact Affine.Point.some_ne_zero _ (hi'.symm.trans he)
  have hs : (twoKernel c : Set (Points c)) = (↑(insert 0 (s.image f)) : Set (Points c)) := by
    ext P
    change (2 : ℕ) • P = 0 ↔ P ∈ insert 0 (s.image f)
    rw [Finset.mem_insert, Finset.mem_image]
    constructor
    · intro hP
      cases P with
      | zero => exact Or.inl rfl
      | some x y hp =>
        obtain ⟨i, hi, ht, he⟩ := torsion_complete (c := c) hP
        exact Or.inr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hi, ht⟩, he⟩
    · rintro (rfl | ⟨i, hi, rfl⟩)
      · exact nsmul_zero _
      · obtain ⟨_, hi'⟩ := hf i hi
        rw [hi', two_nsmul]
        exact Affine.Point.add_self_of_Y_eq (torsionY_fixed c i)
  change twoCount c = Nat.card (twoKernel c : Set (Points c))
  rw [Nat.card_coe_set_eq, hs, Set.ncard_coe_finset, Finset.card_insert_of_notMem hzero,
    Finset.card_image_of_injOn hinj, twoCount, boundedCount_eq]

theorem primrec_twoCard : Primrec fun c => Nat.card (twoKernel c) :=
  prim_twoCount.of_eq twoCount_eq

theorem computable_twoCard : Computable fun c => Nat.card (twoKernel c) :=
  primrec_twoCard.to_comp

end EffectiveBSD.RationalPoints
