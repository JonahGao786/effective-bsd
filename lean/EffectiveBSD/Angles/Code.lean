/-
Copyright (c) 2026 MINGZE GAO. Released under the Apache 2.0 license.
-/
/-
Rank and extra-torsion algorithms on the shared rational model encoding
give a single program uniform in all three angle inputs.
-/
import EffectiveBSD.Angles.Curve
import EffectiveBSD.Angles.Convention
import EffectiveBSD.RationalPoints.PointEnumeration

namespace EffectiveBSD.Angles

open RationalPoints

abbrev Input := ℕ × ℕ × ℕ

/-- A fully integral model on the project's natural-number coding. -/
def model (x : Input) : Model :=
  let (a,b,n) := x
  ((0,0,0), (b*n,a*n,0), (0,0,0), (0,a*b*n*n,0), (0,0,0))

theorem prim_model : Primrec model := by
  have ha : Primrec fun x : Input => x.1 := .fst
  have hb : Primrec fun x : Input => x.2.1 := Primrec.fst.comp .snd
  have hn : Primrec fun x : Input => x.2.2 := Primrec.snd.comp .snd
  have h2 := (Primrec.nat_mul.comp hb hn).pair
    ((Primrec.nat_mul.comp ha hn).pair (.const 0))
  have h4 := (Primrec.const (α := Input) 0).pair
    ((Primrec.nat_mul.comp (Primrec.nat_mul.comp (Primrec.nat_mul.comp ha hb) hn) hn).pair
    (.const 0))
  exact (Primrec.const (0,0,0)).pair (h2.pair
    ((Primrec.const (0,0,0)).pair (h4.pair (.const (0,0,0)))))

@[simp] theorem curve_model (x : Input) :
    curve (model x) = E x.1 x.2.1 x.2.2 := by
  rcases x with ⟨a,b,n⟩
  simp [model,curve,Model.a₁,Model.a₂,Model.a₃,Model.a₄,Model.a₆,QCode.val,QCode.den,E]
  constructor <;> ring

def rankSpec (rank : Model → ℕ) : Prop :=
  ∀ m, (curve m).IsElliptic → Module.rank ℤ (Points m) = (rank m : Cardinal)

def extraSpec (extra : Model → Bool) : Prop :=
  ∀ m, (curve m).IsElliptic → (extra m = true ↔ Extra (curve m))

def decision (rank : Model → ℕ) (extra : Model → Bool) (x : Input) : Bool :=
  if 0 < x.1 ∧ 0 < x.2.1 ∧ 0 < x.2.2 then
    if 0 < rank (model x) then true else extra (model x)
  else false

theorem computable_decision {rank : Model → ℕ} {extra : Model → Bool}
    (hr : Computable rank) (he : Primrec extra) : Computable (decision rank extra) := by
  have hv : Primrec fun x : Input => decide (0 < x.1 ∧ 0 < x.2.1 ∧ 0 < x.2.2) :=
    ((Primrec.nat_lt.comp (.const 0) .fst).and
      ((Primrec.nat_lt.comp (.const 0) (Primrec.fst.comp .snd)).and
        (Primrec.nat_lt.comp (.const 0) (Primrec.snd.comp .snd)))).decide
  have hp : Primrec fun m : ℕ => decide (0 < m) := (Primrec.nat_lt.comp (.const 0) .id).decide
  refine (hv.to_comp.cond ((hp.to_comp.comp (hr.comp prim_model.to_comp)).cond
    (.const true) (he.comp prim_model).to_comp) (.const false)).of_eq ?_
  intro x
  simp [decision]

theorem decision_iff {rank : Model → ℕ} {extra : Model → Bool}
    (hr : rankSpec rank) (he : extraSpec extra) (x : Input) :
    decision rank extra x = true ↔ Congruent x.1 x.2.1 x.2.2 := by
  unfold decision
  split
  next hx =>
    have h : (curve (model x)).IsElliptic := by
      rw [curve_model]
      exact elliptic hx.1 hx.2.1 hx.2.2
    have hr' := hr (model x) h
    have he' := he (model x) h
    unfold Points at hr'
    rw [curve_model] at hr' he'
    rw [congruent_iff_rank_or_extra hx.1 hx.2.1 hx.2.2, hr', ← he']
    by_cases hpos : 0 < rank (model x)
    · simp [hpos,hpos.ne']
    · simp [Nat.eq_zero_of_not_pos hpos]
  next hx =>
    simp only [Bool.false_eq_true, false_iff]
    rintro ⟨ha,hb,hn,_⟩
    exact hx ⟨ha,hb,hn⟩

theorem computable_congruent {rank : Model → ℕ} {extra : Model → Bool}
    (hr : Computable rank) (hs : rankSpec rank) (he : Primrec extra) (ht : extraSpec extra) :
    ComputablePred (fun x : Input => Congruent x.1 x.2.1 x.2.2) :=
  ComputablePred.computable_iff.mpr ⟨decision rank extra,computable_decision hr he,
    funext fun x => propext (decision_iff hs ht x).symm⟩

abbrev SignedInput := ℕ × ℕ × ℕ × ℕ

/-- The code (r,p,m,n) denotes cosine (p-m)/r. Invalid codes give false. -/
def asInput (x : SignedInput) : Input :=
  (x.1 + x.2.2.1 - x.2.1, x.1 + x.2.1 - x.2.2.1, x.2.2.2)

theorem prim_asInput : Primrec asInput := by
  have hr : Primrec fun x : SignedInput => x.1 := .fst
  have hp : Primrec fun x : SignedInput => x.2.1 := Primrec.fst.comp .snd
  have hm : Primrec fun x : SignedInput => x.2.2.1 := Primrec.fst.comp (Primrec.snd.comp .snd)
  have hn : Primrec fun x : SignedInput => x.2.2.2 := Primrec.snd.comp (Primrec.snd.comp .snd)
  exact (Primrec.nat_sub.comp (Primrec.nat_add.comp hr hm) hp).pair
    ((Primrec.nat_sub.comp (Primrec.nat_add.comp hr hp) hm).pair hn)

theorem computable_fujiwara {rank : Model → ℕ} {extra : Model → Bool}
    (hr : Computable rank) (hs : rankSpec rank) (he : Primrec extra) (ht : extraSpec extra) :
    ComputablePred (fun x : SignedInput => Fujiwara x.1 ((x.2.1:ℤ)-x.2.2.1) x.2.2.2) := by
  refine ComputablePred.computable_iff.mpr ⟨_,(computable_decision hr he).comp prim_asInput.to_comp,
    funext fun x => propext ?_⟩
  rw [decision_iff hs ht, fujiwara_iff]
  have ha : left x.1 ((x.2.1:ℤ)-x.2.2.1) = (asInput x).1 := by
    simp only [left,asInput]
    omega
  have hb : right x.1 ((x.2.1:ℤ)-x.2.2.1) = (asInput x).2.1 := by
    simp only [right,asInput]
    omega
  rw [ha,hb]
  rfl

end EffectiveBSD.Angles
