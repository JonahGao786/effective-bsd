/-
Copyright (c) 2026 MINGZE GAO. Released under the Apache 2.0 license.
-/
/-
Uniform primitive-recursive membership in 2E(ℚ) for a coded point and
for the difference of two entries in the surjective rational enumeration.
-/
import EffectiveBSD.RationalPoints.PointArithmetic
import EffectiveBSD.RationalPoints.FiberGeometry
import EffectiveBSD.RationalPoints.BoundedSearch

namespace EffectiveBSD.RationalPoints

open QCode Model WeierstrassCurve

def checkHalf (c : Model) (r : PCode × XY) : Bool :=
  good c r.2 && eqCode (addCode c (some r.2, some r.2)) r.1

def checkX (c : Model) (r : PCode × QCode) : Bool :=
  checkHalf c (r.1, r.2, upperY c r.2) || checkHalf c (r.1, r.2, lowerY c r.2)

def atIndex (z : Model × PCode) (i : ℕ) : Bool :=
  checkX z.1 (z.2, Quartic.candidate (halfPoly z.1 (z.2.getD default).1) i)

def halfTest (c : Model) (p : PCode) : Bool :=
  bif p.isSome then
    boundedAny (atIndex (c,p)) (Quartic.span (halfPoly c (p.getD default).1))
  else true

theorem prim_checkHalf : Primrec₂ checkHalf := by
  apply Primrec₂.mk
  have q : Primrec fun z : Model × PCode × XY => z.2.2 := Primrec.snd.comp .snd
  have s := Primrec.option_some.comp q
  exact Primrec.and.comp (prim_good.comp .fst q)
    (prim_eqCode.comp (prim_addCode.comp .fst (s.pair s)) (Primrec.fst.comp .snd))

theorem prim_checkX : Primrec₂ checkX := by
  apply Primrec₂.mk
  have x : Primrec fun z : Model × PCode × QCode => z.2.2 := Primrec.snd.comp .snd
  have p : Primrec fun z : Model × PCode × QCode => z.2.1 := Primrec.fst.comp .snd
  exact Primrec.or.comp
    (prim_checkHalf.comp .fst (p.pair (x.pair (prim_upperY.comp .fst x))))
    (prim_checkHalf.comp .fst (p.pair (x.pair (prim_lowerY.comp .fst x))))

theorem prim_targetPoly : Primrec fun z : Model × PCode => halfPoly z.1 (z.2.getD default).1 :=
  prim_halfPoly.comp .fst (Primrec.fst.comp (Primrec.option_getD_default.comp .snd))

theorem prim_atIndex : Primrec₂ atIndex :=
  Primrec₂.mk (prim_checkX.comp (Primrec.fst.comp .fst)
    ((Primrec.snd.comp .fst).pair (Quartic.prim_candidate.comp (prim_targetPoly.comp .fst) .snd)))

theorem prim_halfTest : Primrec₂ halfTest :=
  Primrec₂.mk (Primrec.cond (Primrec.option_isSome.comp .snd)
    ((prim_boundedAny prim_atIndex).comp .id (Quartic.prim_span.comp prim_targetPoly)) (.const true))

variable {c : Model} {p : PCode} {P : Points c}

theorem checkHalf_sound (hp : Represents c p P) {q : XY}
    (h : checkHalf c (p,q) = true) : ∃ Q : Points c, (2 : ℕ) • Q = P := by
  obtain ⟨hg, he⟩ := Bool.and_eq_true_iff.mp h
  have hq := (good_iff c q).mp hg
  have hr := Represents.affine (c := c) q hq
  exact ⟨_, (two_nsmul _).trans ((eqCode_iff (hr.add hr) hp).mp he)⟩

theorem checkHalf_complete (hp : Represents c p P) {q : XY} {Q : Points c}
    (hq : Represents c (some q) Q) (h : (2 : ℕ) • Q = P) : checkHalf c (p,q) = true := by
  have he := (eqCode_iff (hq.add hq) hp).mpr ((two_nsmul _).symm.trans h)
  have hg : good c q = true := by
    cases hq with
    | affine q hv => exact (good_iff _ _).mpr hv
  exact Bool.and_eq_true_iff.mpr ⟨hg, he⟩

theorem checkX_sound (hp : Represents c p P) {x : QCode}
    (h : checkX c (p,x) = true) : ∃ Q : Points c, (2 : ℕ) • Q = P := by
  rcases Bool.or_eq_true_iff.mp h with hu|hl
  · exact checkHalf_sound hp (q := (x, upperY c x)) hu
  · exact checkHalf_sound hp (q := (x, lowerY c x)) hl

theorem checkX_complete (hp : Represents c p P) {x : QCode} {a y : ℚ}
    (hq : (curve c).toAffine.Nonsingular a y) (hx : val x = a)
    (h : (2 : ℕ) • Affine.Point.some a y hq = P) : checkX c (p,x) = true := by
  subst a
  apply Bool.or_eq_true_iff.mpr
  rcases ordinate_cases (c := c) (x := x) hq.1 with hu|hl
  · exact Or.inl (checkHalf_complete hp
      (represents_of_eq (x, upperY c x) hq rfl hu) h)
  · exact Or.inr (checkHalf_complete hp
      (represents_of_eq (x, lowerY c x) hq rfl hl) h)

theorem halfTest_iff (hp : Represents c p P) :
    halfTest c p = true ↔ ∃ Q : Points c, (2 : ℕ) • Q = P := by
  cases hp with
  | zero => exact iff_of_true rfl ⟨0, nsmul_zero _⟩
  | affine t ht =>
    change boundedAny (atIndex (c, some t)) (Quartic.span (halfPoly c t.1)) = true ↔ _
    rw [boundedAny_iff]
    constructor
    · rintro ⟨i, _, hi⟩
      exact checkX_sound (.affine t ht) (x := Quartic.candidate (halfPoly c t.1) i) hi
    · rintro ⟨Q, hQ⟩
      cases Q with
      | zero =>
        rw [← Affine.Point.zero_def, nsmul_zero] at hQ
        exact (Affine.Point.some_ne_zero ht hQ.symm).elim
      | some x y hq =>
        obtain ⟨i, hi, hx⟩ := Quartic.exists_index (half_abscissa (c := c) (u := t.1) hQ)
        exact ⟨i, hi, checkX_complete (.affine t ht) hq hx hQ⟩

/-- Decision procedure on the surjective enumeration. -/
def D (c : Model) (ij : ℕ × ℕ) : Bool := halfTest c (diffCode c ij)

theorem primrec_D : Primrec₂ D :=
  Primrec₂.mk (prim_halfTest.comp .fst (prim_diffCode.comp .fst .snd))

theorem computable_D : Computable₂ D := primrec_D.to_comp

theorem D_iff (c : Model) (i j : ℕ) :
    D c (i,j) = true ↔ ∃ Q : Points c, (2 : ℕ) • Q = points c i - points c j :=
  halfTest_iff (represents_diff c i j)

end EffectiveBSD.RationalPoints
