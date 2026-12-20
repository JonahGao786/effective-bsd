/-
Copyright (c) 2026 MINGZE GAO. Released under the Apache 2.0 license.
-/
import EffectiveBSD.GoodEuler.IntegralModel
import EffectiveBSD.RationalPoints.BoundedSearch
import Mathlib.AlgebraicGeometry.EllipticCurve.Affine.Point
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.ZMod.Basic
import Mathlib.FieldTheory.Finite.Basic

/-! A bounded trace computation at primes outside the chosen integral discriminant. -/

namespace EffectiveBSD.GoodEuler

open ZCode ZModel RationalPoints WeierstrassCurve

def reducedCurve (c : ZModel) (p : ℕ) : WeierstrassCurve (ZMod p) :=
  (integerCurve c).map (Int.castRingHom (ZMod p))

theorem good_reducedCurve {p : ℕ} [Fact p.Prime] {c : ZModel}
    (h : excluded c p = false) : (reducedCurve c p).IsElliptic := by
  rw [WeierstrassCurve.isElliptic_iff, isUnit_iff_ne_zero, reducedCurve,
    WeierstrassCurve.map_Δ, Int.coe_castRingHom, Ne, ZMod.intCast_zmod_eq_zero_iff_dvd,
    ← excluded_iff]
  simp [h]

def equationValue (c : ZModel) (v : ℕ × ℕ) : ZCode :=
  let x := lit v.1
  let y := lit v.2
  sub (add (add (mul y y) (mul (mul (a₁ c) x) y)) (mul (a₃ c) y))
    (add (add (add (mul (mul x x) x) (mul (a₂ c) (mul x x))) (mul (a₄ c) x)) (a₆ c))

theorem prim_equationValue : Primrec₂ equationValue := by
  apply Primrec₂.mk
  have x : Primrec fun z : ZModel × ℕ × ℕ => lit z.2.1 := prim_lit.comp (Primrec.fst.comp .snd)
  have y : Primrec fun z : ZModel × ℕ × ℕ => lit z.2.2 := prim_lit.comp (Primrec.snd.comp .snd)
  exact prim_sub.comp
    (prim_add.comp
      (prim_add.comp (prim_mul.comp y y) (prim_mul.comp (prim_mul.comp (prim_a₁.comp .fst) x) y))
      (prim_mul.comp (prim_a₃.comp .fst) y))
    (prim_add.comp
      (prim_add.comp
        (prim_add.comp (prim_mul.comp (prim_mul.comp x x) x)
          (prim_mul.comp (prim_a₂.comp .fst) (prim_mul.comp x x)))
        (prim_mul.comp (prim_a₄.comp .fst) x))
      (prim_a₆.comp .fst))

def pairAt (p i : ℕ) : ZMod p × ZMod p := (↑(i % p), ↑(i / p))

def pairIndex {p : ℕ} (v : ZMod p × ZMod p) : ℕ := v.1.val + p*v.2.val

theorem pairIndex_lt {p : ℕ} [NeZero p] (v : ZMod p × ZMod p) : pairIndex v < p*p := by
  calc
    pairIndex v < p + p*v.2.val := Nat.add_lt_add_right (ZMod.val_lt _) _
    _ = p*(v.2.val+1) := by ring
    _ ≤ p*p := Nat.mul_le_mul_left p (ZMod.val_lt _)

theorem pairAt_index {p : ℕ} [NeZero p] (v : ZMod p × ZMod p) :
    pairAt p (pairIndex v) = v := by
  rw [pairAt, pairIndex, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (ZMod.val_lt _),
    Nat.add_mul_div_left _ _ (Nat.pos_of_ne_zero (NeZero.ne p)),
    Nat.div_eq_of_lt (ZMod.val_lt _), Nat.zero_add, ZMod.natCast_zmod_val,
    ZMod.natCast_zmod_val]

theorem index_pairAt {p i : ℕ} [NeZero p] (hi : i < p*p) :
    pairIndex (pairAt p i) = i := by
  have hp := Nat.pos_of_ne_zero (NeZero.ne p)
  simp only [pairIndex, pairAt, ZMod.val_natCast_of_lt (Nat.mod_lt i hp),
    ZMod.val_natCast_of_lt ((Nat.div_lt_iff_lt_mul hp).mpr hi), Nat.mod_add_div]

def hit (z : ZModel × ℕ) (i : ℕ) : Bool :=
  divides z.2 (equationValue z.1 (i % z.2, i / z.2))

theorem prim_hit : Primrec₂ hit := by
  apply Primrec₂.mk
  have p : Primrec fun z : (ZModel × ℕ) × ℕ => z.1.2 := Primrec.snd.comp .fst
  exact prim_divides.comp p (prim_equationValue.comp (Primrec.fst.comp .fst)
    ((Primrec.nat_mod.comp .snd p).pair (Primrec.nat_div.comp .snd p)))

theorem hit_iff (c : ZModel) (p i : ℕ) : hit (c,p) i = true ↔
    (reducedCurve c p).toAffine.Equation (pairAt p i).1 (pairAt p i).2 := by
  rw [hit, divides_iff_zmod, Affine.equation_iff]
  dsimp only [pairAt]
  generalize i / p = y
  generalize i % p = x
  simp [equationValue, reducedCurve, integerCurve, pow_succ, sub_eq_zero]

def pointCount (c : ZModel) (p : ℕ) : ℕ := boundedCount (hit (c,p)) (p*p) + 1

def traceCode (c : ZModel) (p : ℕ) : ZCode :=
  trim (p+1, pointCount c p)

theorem prim_pointCount : Primrec₂ pointCount :=
  Primrec₂.mk (Primrec.succ.comp
    ((prim_boundedCount prim_hit).comp .id (Primrec.nat_mul.comp .snd .snd)))

theorem prim_traceCode : Primrec₂ traceCode :=
  Primrec₂.mk (prim_trim.comp ((Primrec.succ.comp .snd).pair (prim_pointCount.comp .fst .snd)))

theorem pointCount_eq {p : ℕ} [Fact p.Prime] {c : ZModel} (h : excluded c p = false) :
    pointCount c p = Nat.card (reducedCurve c p).toAffine.Point := by
  classical
  let _ := good_reducedCurve h
  rw [pointCount, boundedCount_eq, Nat.card_congr ((reducedCurve c p).toAffine.pointEquiv)]
  change _ = Nat.card (Option {v : ZMod p × ZMod p //
    (reducedCurve c p).toAffine.Equation v.1 v.2})
  rw [Nat.card_eq_fintype_card, Fintype.card_option, Fintype.card_subtype]
  congr 1
  refine Finset.card_bij (fun i _ => pairAt p i) ?_ ?_ ?_
  · intro i hi
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hit_iff c p i).mp (Finset.mem_filter.mp hi).2⟩
  · intro i hi j hj he
    have hi' := Finset.mem_range.mp (Finset.mem_filter.mp hi).1
    have hj' := Finset.mem_range.mp (Finset.mem_filter.mp hj).1
    exact (index_pairAt hi').symm.trans ((congrArg pairIndex he).trans (index_pairAt hj'))
  · intro v hv
    refine ⟨pairIndex v, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (pairIndex_lt v), ?_⟩,
      pairAt_index v⟩
    rw [hit_iff, pairAt_index]
    exact (Finset.mem_filter.mp hv).2

theorem traceCode_eq {p : ℕ} [Fact p.Prime] {c : ZModel} (h : excluded c p = false) :
    val (traceCode c p) =
      (p : ℤ) + 1 - Nat.card (reducedCurve c p).toAffine.Point := by
  rw [traceCode, val_trim, pointCount_eq h]
  simp [val]

end EffectiveBSD.GoodEuler
