/-
Copyright (c) 2026 MINGZE GAO. Released under the Apache 2.0 license.
-/

import EffectiveBSD.Level.SharpLinear
import EffectiveBSD.Level.SharpDyadic

/-!
# The sharper bound N ∣ 144 D
-/

namespace EffectiveBSD.Level

open RationalPoints GoodEuler
open OAI.NumberTheory.RankCircuits
open OAI.NumberTheory.Transcendence.MixedTate.Elliptic
open XL.Classic

variable {m : Model} {N : ℕ} {A : Atlas}

theorem two_le_eight (hA : A.StrongAt N) : N.factorization 2 ≤ 8 := by
  let _ : QGalois := qGalois
  by_contra! h
  exact Dyadic.no_512 hA ((Nat.prime_two.pow_dvd_iff_le_factorization hA.pos.ne').mpr
    (show 9 ≤ N.factorization 2 by omega))

def sharpCap (m : Model) : ℕ := 144 * rawSize m

theorem prim_sharpCap : Primrec sharpCap :=
  Primrec.nat_mul.comp (.const 144) prim_rawSize

theorem level_dvd_sharp [(curve m).IsElliptic] (hA : A.StrongAt N)
    (hp : ∀ p : Nat.Primes, primePolynomial (curve m) p = A.poly p) :
    N ∣ sharpCap m :=
  linear_dvd (K := 4) (C := 144) (profile_of_strongAt hA hp)
    (by decide) (by decide) (by decide) (exponent_bound hA) (two_le_eight hA)

theorem boundedModularitySharp (hmod : XL.Modularity) (he : (curve m).IsElliptic) :
    ∃ A : Atlas, ∃ N : ℕ, A.StrongAt N ∧ N ≤ sharpCap m ∧
      ∀ p : Nat.Primes, primePolynomial (curve m) p = A.poly p := by
  obtain ⟨A, ⟨N, hN⟩, hp⟩ := hmod (curve m) he
  let _ := he
  have ht : 0 < sharpCap m := mul_pos (by decide) (rawSize_pos m)
  exact ⟨A, N, hN, Nat.le_of_dvd ht (level_dvd_sharp (m := m) hN hp), hp⟩

end EffectiveBSD.Level
