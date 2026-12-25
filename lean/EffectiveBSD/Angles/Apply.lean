/-
Copyright (c) 2026 MINGZE GAO. Released under the Apache 2.0 license.
-/
/-
Instantiate the torsion algorithm. The only remaining algorithmic input
is a rank procedure on elliptic rational model codes.
-/
import EffectiveBSD.Angles.Witness
import EffectiveBSD.RationalPoints.TorsionEnumeration

namespace EffectiveBSD.Angles

open RationalPoints

theorem extraTorsion_spec : extraSpec extraTorsion := by
  intro m hm
  let _ := hm
  exact extraTorsion_iff m

variable {rank : Model → ℕ}

theorem rankSpec_of_finrank
    (hfg : ∀ m, (curve m).IsElliptic → Module.Finite ℤ (Points m))
    (hr : ∀ m, (curve m).IsElliptic → rank m = Module.finrank ℤ (Points m)) :
    rankSpec rank := by
  intro m hm
  let _ := hfg m hm
  rw [hr m hm,Module.finrank_eq_rank]

theorem computable_congruent_of_rank (hr : Computable rank) (hs : rankSpec rank) :
    ComputablePred (fun x : Input => Congruent x.1 x.2.1 x.2.2) :=
  computable_congruent hr hs prim_extraTorsion extraTorsion_spec

theorem computable_fujiwara_of_rank (hr : Computable rank) (hs : rankSpec rank) :
    ComputablePred (fun x : SignedInput => Fujiwara x.1 ((x.2.1:ℤ)-x.2.2.1) x.2.2.2) :=
  computable_fujiwara hr hs prim_extraTorsion extraTorsion_spec

theorem decides_of_rank (hs : rankSpec rank) : Decides (decision rank extraTorsion) :=
  decision_iff hs extraTorsion_spec

def sidesOfRank (hs : rankSpec rank) : Input → Option Sides :=
  witness (decides_of_rank hs)

theorem computable_sidesOfRank (hr : Computable rank) (hs : rankSpec rank) :
    Computable (sidesOfRank hs) :=
  computable_witness (decides_of_rank hs) (computable_decision hr prim_extraTorsion)

theorem sidesOfRank_iff (hs : rankSpec rank) (x : Input) :
    (sidesOfRank hs x).isSome = true ↔ Congruent x.1 x.2.1 x.2.2 :=
  witness_iff _ _

theorem sidesOfRank_spec (hs : rankSpec rank) (x : Input) {p : Sides}
    (hp : sidesOfRank hs x = some p) :
    Triangle x.1 x.2.1 x.2.2 (QCode.val p.1) (QCode.val p.2.1) (QCode.val p.2.2) :=
  witness_spec (decides_of_rank hs) x hp

end EffectiveBSD.Angles
