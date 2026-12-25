/-
Copyright (c) 2026 MINGZE GAO. Released under the Apache 2.0 license.
-/
import EffectiveBSD.GoodEuler.LevelProfile
import OAI.NumberTheory.RankCircuits.XL.Classic.Stages

/-!
# Effective level control for curves with a raw semistability certificate

The upstream strong modularity interface gives the polynomial implications
used in LevelProfile. No conductor formula is used here.
-/

noncomputable section

namespace EffectiveBSD.GoodEuler

open RationalPoints OAI.NumberTheory.RankCircuits.XL.Classic

variable {m : Model} {N : ℕ} {A : Atlas}

theorem profile_of_strongAt (hA : A.StrongAt N)
    (hpoly : ∀ p : Nat.Primes, primePolynomial (curve m) p = A.poly p) :
    LevelProfile m N where
  pos := hA.pos
  ramified p hp := by
    have hng := mt (hA.good p).mp hp
    exact ⟨A.trace p, by simp [hpoly, Atlas.poly, Atlas.det, hng]⟩
  deep p hp := by
    have hng := mt (hA.good p).mp (by omega)
    have ht : A.trace p = 0 := by
      by_contra hn
      have he := (hA.bad p hng).mp hn
      omega
    simp [hpoly, Atlas.poly, Atlas.det, hng, ht]

theorem level_le_of_rawSemistable [(curve m).IsElliptic] (hs : rawSemistable m = true)
    (hA : A.StrongAt N)
    (hpoly : ∀ p : Nat.Primes, primePolynomial (curve m) p = A.poly p) :
    N ≤ rawSize m :=
  (profile_of_strongAt hA hpoly).le_of_rawSemistable hs

end EffectiveBSD.GoodEuler
