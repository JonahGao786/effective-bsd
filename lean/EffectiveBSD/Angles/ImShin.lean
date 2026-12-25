/-
Copyright (c) 2026 MINGZE GAO. Released under the Apache 2.0 license.
-/
/-
For the four rational cosines no squarefree condition and no torsion test
are needed. The central-value statement uses just the rank conjecture.
-/
import EffectiveBSD.Angles.Orbit
import EffectiveBSD.Angles.Central
import EffectiveBSD.Angles.Convention
import EffectiveBSD.Angles.Code

namespace EffectiveBSD.Angles

open OAI.NumberTheory RationalPoints

def ImShin (s : ℤ) : Prop := s = 3 ∨ s = -3 ∨ s = 4 ∨ s = -4

theorem ImShin.four {s : ℤ} (hs : ImShin s) : Four (left 5 s) (right 5 s) := by
  unfold Four left right
  unfold ImShin at hs
  omega

abbrev imShinCurve (s : ℤ) (n : ℕ) := E (left 5 s) (right 5 s) n

theorem im_shin_rank {s : ℤ} (hs : ImShin s) {n : ℕ} (hn : 0 < n) :
    Fujiwara 5 s n ↔ Module.rank ℤ (imShinCurve s n).toAffine.Point ≠ 0 :=
  (fujiwara_iff 5 s n).trans (four_rank hs.four hn)

theorem im_shin_central (bsd : BSD.MainStatement) {s : ℤ} (hs : ImShin s)
    {n : ℕ} (hn : 0 < n) {L : ℂ → ℂ}
    (hL : EllipticRank.IsLFunction (imShinCurve s n) L) :
    Fujiwara 5 s n ↔ L 1 = 0 := by
  rw [fujiwara_iff, congruent_iff_central_or_extra bsd hs.four.positive.1
    hs.four.positive.2 hn hL, or_iff_left (no_extra hs.four hn)]

theorem computable_im_shin {rank : Model → ℕ} (hr : Computable rank) (hrank : rankSpec rank)
    {s : ℤ} (hs : ImShin s) : ComputablePred (Fujiwara 5 s) := by
  let code := fun n : ℕ => model (left 5 s,right 5 s,n)
  have hc : Primrec code := prim_model.comp
    ((Primrec.const (left 5 s)).pair ((Primrec.const (right 5 s)).pair .id))
  have ht : Primrec (fun x : ℕ × ℕ => decide (0 < x.1 ∧ 0 < x.2)) :=
    ((Primrec.nat_lt.comp (.const 0) .fst).and (Primrec.nat_lt.comp (.const 0) .snd)).decide
  refine ComputablePred.computable_iff.mpr
    ⟨fun n => decide (0 < n ∧ 0 < rank (code n)),
      ht.to_comp.comp (Computable.id.pair (hr.comp hc.to_comp)),funext fun n => propext ?_⟩
  by_cases hn : 0 < n
  · have he : (curve (code n)).IsElliptic := by
      rw [show curve (code n) = imShinCurve s n from curve_model _]
      exact elliptic hs.four.positive.1 hs.four.positive.2 hn
    have h := hrank (code n) he
    unfold Points at h
    rw [show curve (code n) = imShinCurve s n from curve_model _] at h
    rw [im_shin_rank hs hn, h]
    simp [hn, Nat.pos_iff_ne_zero]
  · simp [Fujiwara,hn]

/-- At cosine 1/2 the equilateral example exhibits genuine extra torsion. -/
theorem equilateral_exception :
    Fujiwara 2 1 1 ∧ Extra (E 1 3 1) := by
  constructor
  · exact ⟨by norm_num,by decide,2,2,2,by norm_num,by norm_num,by norm_num,
      by norm_num,by norm_num⟩
  · have hp : (E 1 3 1).toAffine.Nonsingular 3 6 :=
      nonsingular_of_ne (by norm_num) (by norm_num)
    have h2 := (twice_ne_iff hp).mpr (by norm_num)
    refine ⟨_,h2,4,by decide,?_⟩
    obtain ⟨x,y,hq,hp2,hx⟩ := normalized_double (by decide) hp (by norm_num)
    rw [show (4:ℕ) = 2*2 by decide, mul_smul,
      two_nsmul (WeierstrassCurve.Affine.Point.some 3 6 hp), hp2]
    by_contra h
    have hh := (normalized_regular (by decide) hq).mp ((twice_ne_iff hq).mp h)
    norm_num [dup] at hx
    norm_num [regular,hx] at hh

end EffectiveBSD.Angles
