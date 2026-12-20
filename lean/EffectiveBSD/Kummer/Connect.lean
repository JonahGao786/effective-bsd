/-
Copyright (c) 2026 MINGZE GAO. Released under the Apache 2.0 license.
-/
import EffectiveBSD.Search
import Mathlib.AlgebraicGeometry.EllipticCurve.Affine.Point
import EffectiveBSD.Kummer.ClassAlgorithm
import EffectiveBSD.Kummer.Dimensions
import EffectiveBSD.Kummer.Successive
import EffectiveBSD.Kummer.Bounded

/-!
# Connection to the executable numerical search

The three input sequences are defined using the actual groups. We prove
the full Models predicate from a surjective enumeration and the explicit
upstream hypotheses. The Computable theorem still requires implementations
of each input sequence.
-/

namespace EffectiveBSD.Kummer

open SAV AddCommGroup Descent

variable {k : Type} [Field k] [NumberField k] (A : AbVar k)
  (K : Type) [Field K] [NumberField K] [Algebra k K]

/-- The data are independent of the rank. The first Selmer order is one. -/
noncomputable def dyadicData (points : ℕ → A.Point K) : Data where
  torsion := Nat.card (killed (A.Point K) 2)
  classes := initialClasses (A.Point K) points 2
  selmer := fun j => Nat.card (A.Sel K (2 ^ j))

section

variable [Module.Finite ℤ (A.Point K)]

theorem sel_order_pos {p : ℕ} (hp : 0 < p) [Finite (primaryComponent (A.Sha K) p)] (j : ℕ) :
    0 < Nat.card (A.Sel K (p ^ j)) := by
  let _ : Finite (killed (A.Sha K) (p ^ j)) :=
    Finite.of_injective _ (AddSubgroup.inclusion_injective (killed_le_primary (A.Sha K) p j))
  rw [card_sel A K (pow_pos hp j)]
  exact Nat.mul_pos (Nat.mul_pos (pow_pos (pow_pos hp j) _)
    (card_point_killed_pos A K (pow_pos hp j))) Nat.card_pos

/-- The growth at every level, including unsuccessful levels, is by a
prime power with exponent at least the rank. -/
theorem sel_order_growth {p : ℕ} (hp : p.Prime) [Finite (primaryComponent (A.Sha K) p)]
    (j : ℕ) :
    ∃ u : ℕ, Module.finrank ℤ (A.Point K) ≤ u ∧
      Nat.card (A.Sel K (p ^ (j + 1))) = Nat.card (A.Sel K (p ^ j)) * p ^ u := by
  let _ : Finite (killed (A.Point K) (p ^ (j + 1))) :=
    (Nat.card_pos_iff.mp (card_point_killed_pos A K (pow_pos hp.pos _))).2
  let _ : Finite (killed (A.Sha K) (p ^ (j + 1))) :=
    Finite.of_injective _
      (AddSubgroup.inclusion_injective (killed_le_primary (A.Sha K) p (j+1)))
  obtain ⟨a, ha⟩ := killed_growth (A.Point K) hp j
  obtain ⟨b, hb⟩ := killed_growth (A.Sha K) hp j
  refine ⟨Module.finrank ℤ (A.Point K) + (a + b), Nat.le_add_right _ _, ?_⟩
  rw [card_sel A K (pow_pos hp.pos (j+1)), card_sel A K (pow_pos hp.pos j), ha, hb,
    pow_succ p j, mul_pow, pow_add p _ (a + b), pow_add p a b]
  ac_rfl

theorem sel_order_stable {p : ℕ} (hp : 0 < p) [Finite (primaryComponent (A.Sha K) p)] :
    ∃ i : ℕ, ∀ j ≥ i,
      Nat.card (A.Sel K (p ^ (j + 1))) =
        Nat.card (A.Sel K (p ^ j)) * p ^ Module.finrank ℤ (A.Point K) := by
  let _ := primary_finite_fg (A.Point K) hp
  obtain ⟨N, ht⟩ := primary_eventually_killed (A.Point K) p
  obtain ⟨M, hx⟩ := primary_eventually_killed (A.Sha K) p
  refine ⟨max N M, fun j hj => ?_⟩
  have hj' := hj.trans (Nat.le_succ j)
  rw [mul_comm]
  exact card_sel_step A K hp
    ((ht j ((le_max_left N M).trans hj)).trans (ht (j + 1) ((le_max_left N M).trans hj')).symm)
    ((hx j ((le_max_right N M).trans hj)).trans (hx (j + 1) ((le_max_right N M).trans hj')).symm)

/-- The primary finiteness assumption suffices for the entire numerical model. -/
theorem models_dyadic [Finite (primaryComponent (A.Sha K) 2)]
    (points : ℕ → A.Point K) (hpoints : Function.Surjective points) :
    Models (dyadicData A K points) (Module.finrank ℤ (A.Point K)) where
  torsion_pos := card_point_killed_pos A K Nat.two_pos
  selmer_pos := sel_order_pos A K Nat.two_pos
  bound := initialClasses_le (A.Point K) points Nat.two_pos
  growth := sel_order_growth A K Nat.prime_two
  exhaustion := initialClasses_exhaust (A.Point K) points hpoints Nat.two_pos
  stable := sel_order_stable A K Nat.two_pos

end

theorem models_dyadic_of_inputs (mw : MW) (sha : ShaFinite)
    (points : ℕ → A.Point K) (hpoints : Function.Surjective points) :
    Models (dyadicData A K points) (Module.finrank ℤ (A.Point K)) := by
  let _ := mw.fg A K
  let _ := sha.finite A K
  exact models_dyadic A K points hpoints

theorem search_eq_rank_of_inputs (mw : MW) (sha : ShaFinite)
    (points : ℕ → A.Point K) (hpoints : Function.Surjective points) :
    (dyadicData A K points).search (models_dyadic_of_inputs A K mw sha points hpoints).witness =
      Module.finrank ℤ (A.Point K) :=
  (models_dyadic_of_inputs A K mw sha points hpoints).search_eq

/-- A reduction for any family indexed by codes of a fixed primitive-recursive type.
The three computability hypotheses concern torsion, classes, and Selmer orders.
The arithmetic part of the reduction uses the actual upstream definitions. -/
theorem computable_rank_of_inputs {α : Type} [Primcodable α] (F : α → AbVar k)
    (mw : MW) (sha : ShaFinite)
    (points : ∀ x : α, ℕ → (F x).Point K)
    (hpoints : ∀ x, Function.Surjective (points x))
    (ht : Computable fun x => Nat.card (killed ((F x).Point K) 2))
    (hc : Computable₂ fun x j => initialClasses ((F x).Point K) (points x) 2 j)
    (hs : Computable₂ fun x j => Nat.card ((F x).Sel K (2 ^ j))) :
    Computable fun x => Module.finrank ℤ ((F x).Point K) := by
  exact Descent.computable_rank (D := fun x => dyadicData (F x) K (points x))
    (fun x => models_dyadic_of_inputs (F x) K mw sha (points x) (hpoints x)) ht hc hs

/-- Version with a Boolean test for divisibility by two in place of a
class-counting routine. The executable counter is proved correct in
ClassAlgorithm. -/
theorem computable_rank_of_division {α : Type} [Primcodable α] (F : α → AbVar k)
    (mw : MW) (sha : ShaFinite)
    (points : ∀ x : α, ℕ → (F x).Point K)
    (hpoints : ∀ x, Function.Surjective (points x))
    (ht : Computable fun x => Nat.card (killed ((F x).Point K) 2))
    (D : α → ℕ × ℕ → Bool) (hD : Computable₂ D)
    (hd : ∀ x i j, D x (i,j) = true ↔
      ∃ y : (F x).Point K, (2 : ℕ) • y = points x i - points x j)
    (hs : Computable₂ fun x j => Nat.card ((F x).Sel K (2 ^ j))) :
    Computable fun x => Module.finrank ℤ ((F x).Point K) :=
  computable_rank_of_inputs K F mw sha points hpoints ht
    (computable_initialClasses (G := fun x => (F x).Point K) points 2 hD hd) hs

private theorem map_killed {G H : Type*} [AddCommGroup G] [AddCommGroup H]
    (f : G ≃+ H) {n : ℕ} (x : killed G n) : f x.val ∈ killed H n := by
  change n • f x.val = 0
  rw [← map_nsmul, show n • x.val = 0 from x.property, map_zero]

/-- Transport of the finite multiplication kernels needs no comparison
on Galois cohomology. -/
theorem card_killed_equiv {G H : Type*} [AddCommGroup G] [AddCommGroup H]
    (e : G ≃+ H) (n : ℕ) : Nat.card (killed G n) = Nat.card (killed H n) := by
  exact Nat.card_congr (show killed G n ≃ killed H n from
    { toFun := fun x => ⟨e x.val, map_killed e x⟩
      invFun := fun y => ⟨e.symm y.val, map_killed e.symm y⟩
      left_inv := fun x => Subtype.ext (e.symm_apply_apply x.val)
      right_inv := fun y => Subtype.ext (e.apply_symm_apply y.val) })

theorem division_equiv {G H : Type*} [AddCommGroup G] [AddCommGroup H]
    (e : G ≃+ H) (n : ℕ) (x y : G) :
    (∃ z : G, n • z = x - y) ↔ ∃ w : H, n • w = e x - e y := by
  constructor
  · rintro ⟨z, hz⟩
    exact ⟨e z, by rw [← map_nsmul, hz, map_sub]⟩
  · rintro ⟨w, hw⟩
    exact ⟨e.symm w, by rw [← map_nsmul, hw, map_sub, e.symm_apply_apply, e.symm_apply_apply]⟩

/-- A point-group comparison suffices for transfer to affine Weierstrass
models. The comparison itself need not be computable. This result assumes
its mathematical existence and makes no claim to construct such models. -/
theorem computable_affine_rank_of_selmer {α : Type} [Primcodable α]
    (E : α → WeierstrassCurve ℚ) (F : α → AbVar k)
    (comparison : ∀ x, Nonempty ((E x).toAffine.Point ≃+ (F x).Point K))
    (mw : MW) (sha : ShaFinite)
    (points : ∀ x, ℕ → (E x).toAffine.Point) (hpoints : ∀ x, Function.Surjective (points x))
    (ht : Computable fun x => Nat.card (killed (E x).toAffine.Point 2))
    (D : α → ℕ × ℕ → Bool) (hD : Computable₂ D)
    (hd : ∀ x i j, D x (i,j) = true ↔
      ∃ y : (E x).toAffine.Point, (2 : ℕ) • y = points x i - points x j)
    (hs : Computable₂ fun x j => Nat.card ((F x).Sel K (2 ^ j))) :
    Computable fun x => Module.finrank ℤ (E x).toAffine.Point := by
  let e (x : α) := Classical.choice (comparison x)
  have h := computable_rank_of_division K F mw sha
    (fun x => (e x) ∘ (points x)) (fun x => (e x).surjective.comp (hpoints x))
    (ht.of_eq (fun x => card_killed_equiv (e x) 2)) D hD
    (fun x i j => (hd x i j).trans (division_equiv (e x) 2 _ _)) hs
  exact h.of_eq (fun x => (e x).toIntLinearEquiv.finrank_eq.symm)

end EffectiveBSD.Kummer
