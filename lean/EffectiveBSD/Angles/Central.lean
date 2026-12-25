/-
Copyright (c) 2026 MINGZE GAO. Released under the Apache 2.0 license.
-/
/-
Only the rank statement of BSD is used. Extra torsion remains an explicit
disjunct for a general rational angle.
-/
import EffectiveBSD.Angles.Curve
import OAI.NumberTheory.BSD.Statement
import Mathlib.Analysis.Complex.CauchyIntegral

namespace EffectiveBSD.Angles

open OAI.NumberTheory

theorem congruent_iff_central_or_extra (bsd : BSD.MainStatement)
    {a b n : ℕ} (ha : 0 < a) (hb : 0 < b) (hn : 0 < n)
    {L : ℂ → ℂ} (hL : EllipticRank.IsLFunction (E a b n) L) :
    Congruent a b n ↔ L 1 = 0 ∨ Extra (E a b n) := by
  obtain ⟨k,hk,hr⟩ := (bsd _ (elliptic ha hb hn)).2 L hL
  rw [congruent_iff_rank_or_extra ha hb hn, ← (hL.1.analyticAt 1).analyticOrderAt_ne_zero, hk]
  change EllipticRank.pointRank (E a b n) ≠ 0 ∨ _ ↔ _
  rw [hr]
  simp

end EffectiveBSD.Angles
