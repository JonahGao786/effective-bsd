/-
Copyright (c) 2026 MINGZE GAO. Released under the Apache 2.0 license.
-/
import EffectiveBSD.GoodEuler.RootSign
import EffectiveBSD.GoodEuler.IntrinsicLevel

/-!
# Simultaneous computation of the analytic order, level and sign

For the raw semistable input class, a total routine computing the analytic
order can also return the exact scale and sign of every completion.
-/

namespace EffectiveBSD.GoodEuler

open RationalPoints OAI.NumberTheory.RankCircuits

def invariantCodes (r : Model → ℕ) (m : Model) : ℕ × ℕ × ZCode :=
  (r m, rawRadical m, signCode (r m))

theorem computable_invariantCodes {r : Model → ℕ} (hr : Computable r) :
    Computable (invariantCodes r) :=
  hr.pair (prim_rawRadical.to_comp.pair (prim_signCode.to_comp.comp hr))

theorem invariantCodes_spec (modular : XL.Modularity) (m : Model) [(curve m).IsElliptic]
    (hs : rawSemistable m = true) {r : Model → ℕ} {N : ℕ} {w : ℂ} {L Λ : ℂ → ℂ}
    (h : CompletionData (curve m) N w L Λ) (hr : analyticOrderAt L 1 = r m) :
    analyticOrderAt Λ 1 = (invariantCodes r m).1 ∧
    (invariantCodes r m).2.1 = N ∧ (ZCode.val (invariantCodes r m).2.2 : ℂ) = w :=
  ⟨h.order_eq.trans hr, ((hasLevel_iff_rawRadical modular m hs N).mp ⟨w,L,Λ,h⟩).symm,
    h.signCode_eq hr⟩

end EffectiveBSD.GoodEuler
