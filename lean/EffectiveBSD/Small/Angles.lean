/-
Copyright (c) 2026 MINGZE GAO. Released under the Apache 2.0 license.
-/
import EffectiveBSD.Small.General
import EffectiveBSD.Angles.Apply
import EffectiveBSD.Angles.Wide
import EffectiveBSD.Angles.ImShin

/-!
# Deciding every rational angle and finding the rational sides
-/

namespace EffectiveBSD
open OAI.NumberTheory OAI.NumberTheory.RankCircuits RationalPoints Angles

theorem angle_rank_spec (bsd : BSD.MainStatement) :
    Angles.rankSpec Kummer.codeRank :=
  Angles.rankSpec_of_finrank
    (fun _ hm => Kummer.affine_fg_of_bsd bsd _ hm)
    Kummer.codeRank_of_valid

theorem computable_angle (bsd : BSD.MainStatement) (hmod : XL.Modularity) :
    ComputablePred (fun x : Angles.Input => Angles.Congruent x.1 x.2.1 x.2.2) :=
  Angles.computable_congruent_of_rank (computable_code_rank bsd hmod) (angle_rank_spec bsd)

theorem computable_fujiwara (bsd : BSD.MainStatement) (hmod : XL.Modularity) :
    ComputablePred (fun x : SignedInput => Fujiwara x.1 ((x.2.1:ℤ)-x.2.2.1) x.2.2.2) :=
  Angles.computable_fujiwara_of_rank (computable_code_rank bsd hmod) (angle_rank_spec bsd)

theorem rational_sides_algorithm (bsd : BSD.MainStatement) (hmod : XL.Modularity) :
    ∃ f : Angles.Input → Option Sides, Computable f ∧
      (∀ x : Angles.Input, (f x).isSome = true ↔ Angles.Congruent x.1 x.2.1 x.2.2) ∧
      ∀ (x : Angles.Input) {p : Sides}, f x = some p →
        Angles.Triangle x.1 x.2.1 x.2.2 (QCode.val p.1) (QCode.val p.2.1) (QCode.val p.2.2) :=
  ⟨_, computable_sidesOfRank (computable_code_rank bsd hmod) (angle_rank_spec bsd),
    sidesOfRank_iff (angle_rank_spec bsd), fun x _ hp => sidesOfRank_spec (angle_rank_spec bsd) x hp⟩

end EffectiveBSD
