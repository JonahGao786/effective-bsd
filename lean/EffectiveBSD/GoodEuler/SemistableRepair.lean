/-
Copyright (c) 2026 MINGZE GAO. Released under the Apache 2.0 license.
-/
import EffectiveBSD.GoodEuler.SemistableTest

/-! Uniform input coding of elliptic models certified by the raw c₄ test. -/

namespace EffectiveBSD.GoodEuler

open RationalPoints QCode

def base37 : Model := (lit 0, lit 0, lit 1, neg (lit 1), lit 0)

theorem valid_base37 : valid base37 = true := by decide

theorem rawSemistable_base37 : rawSemistable base37 = true := by
  have _ : (curve base37).IsElliptic := (valid_iff _).mp valid_base37
  rw [rawSemistable_iff]
  have hsize : rawSize base37 = 37 := by decide
  have hc : (integerCurve (integralize base37)).c₄ = 48 := by decide
  rw [hsize, hc]
  intro p hp hdiv
  have he := (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 37)).mp hdiv
  rw [he]
  decide

def semistableRepair (m : Model) : Model :=
  bif valid m && rawSemistable m then m else base37

theorem prim_semistableRepair : Primrec semistableRepair :=
  Primrec.cond (Primrec.and.comp prim_valid prim_rawSemistable) .id (.const _)

theorem semistableRepair_of_valid {m : Model} (h : (curve m).IsElliptic)
    (hs : rawSemistable m = true) : semistableRepair m = m := by
  simp [semistableRepair, (valid_iff m).mpr h, hs]

theorem semistableRepair_spec (m : Model) :
    (curve (semistableRepair m)).IsElliptic ∧ rawSemistable (semistableRepair m) = true := by
  rw [← valid_iff]
  cases h : (valid m && rawSemistable m) with
  | true =>
    simpa only [semistableRepair, h, Bool.cond_true] using Bool.and_eq_true_iff.mp h
  | false =>
    simp [semistableRepair, h, valid_base37, rawSemistable_base37]

end EffectiveBSD.GoodEuler
