/-
Copyright (c) 2026 MINGZE GAO. Released under the Apache 2.0 license.
-/
import EffectiveBSD.Small.Rank
import EffectiveBSD.Level.Assembly
import EffectiveBSD.Level.SharpAssembly

/-!
# Computing Mordell–Weil rank from the two pinned mathematical statements

The code rank is total, repairing singular inputs. On every nonsingular
code it is the integer-module rank of the rational affine point group.
No choice of level, sign, analytic interval procedure or Selmer algorithm
is passed to the theorem.
-/

namespace EffectiveBSD
open OAI.NumberTheory OAI.NumberTheory.RankCircuits
open RationalPoints Kummer Level

theorem computable_code_rank (bsd : BSD.MainStatement) (hmod : XL.Modularity) :
    Computable codeRank :=
  Small.computable_rank_family bsd prim_repair.to_comp repair_isElliptic
    (prim_sharpCap.to_comp.comp prim_repair.to_comp)
    (fun m => boundedModularitySharp hmod (repair_isElliptic m))

theorem rank_algorithm (bsd : BSD.MainStatement) (hmod : XL.Modularity) :
    ∃ r : Model → ℕ, Computable r ∧
      (∀ m, (curve m).IsElliptic →
        r m = Module.finrank ℤ (curve m).toAffine.Point) ∧
      ∀ E : WeierstrassCurve ℚ, E.IsElliptic →
        r (ofCurve E) = Module.finrank ℤ E.toAffine.Point :=
  ⟨codeRank, computable_code_rank bsd hmod, codeRank_of_valid, codeRank_ofCurve⟩

end EffectiveBSD
