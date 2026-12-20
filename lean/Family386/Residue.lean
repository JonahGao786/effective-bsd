/-
Copyright (c) 2026 MINGZE GAO. Released under the Apache 2.0 license.
-/
import Family386.Rank
import A1.OAI

/-!
# The congruence classes 5, 6 and 7

The only hypothesis beyond the residue condition in
'congruent_of_mod8_of_lower' is the lower inequality in the upstream statement.
The inequality is used just once, with m = 1.
-/

namespace EffectiveBSD
open OAI.NumberTheory

theorem congruent_curve_central_zero {d : ℕ}
    (hd : d % 8 = 5 ∨ d % 8 = 6 ∨ d % 8 = 7) (hsq : Squarefree d) :
    ∃ L : ℂ → ℂ, EllipticRank.IsLFunction (congruentCurve d) L ∧ L 1 = 0 :=
  CM.exists_central_zero_OAI hd hsq

theorem congruent_of_mod8_of_lower (lower : BSD.Lower) {n : ℕ}
    (h : n % 8 = 5 ∨ n % 8 = 6 ∨ n % 8 = 7) : CongruentNumber n := by
  have hn : 0 < n := by omega
  have hd := squarefreePart_pos hn
  rw [congruent_iff_squarefreePart, congruent_iff_rank hd]
  have r := squarefreePart_mod8_eq (show ¬4 ∣ n by omega)
  obtain ⟨L, hL, hz⟩ := congruent_curve_central_zero (by rwa [r]) (squarefree_squarefreePart hn)
  have hp := (hL.1.analyticAt 1).analyticOrderAt_ne_zero.mpr hz
  have h1 : ((1 : ℕ) : ℕ∞) ≤ analyticOrderAt L 1 := by
    simpa using (Order.one_le_iff_pos.mpr (pos_of_ne_zero hp))
  have hpos := lower _ (congruentCurve_isElliptic hd) L hL 1 h1
  exact ne_of_gt (lt_of_lt_of_le (by simp) hpos)

theorem congruent_of_mod8_of_bsd (bsd : BSD.MainStatement) {n : ℕ}
    (h : n % 8 = 5 ∨ n % 8 = 6 ∨ n % 8 = 7) : CongruentNumber n :=
  congruent_of_residue_from_vanishing bsd
    (fun _ _ hsq hd _ hL => CM.central_vanishing_OAI hd hsq hL) h

end EffectiveBSD
