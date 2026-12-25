/-
Copyright (c) 2026 MINGZE GAO. Released under the Apache 2.0 license.
-/

import EffectiveBSD.Level.Character
import OAI.NumberTheory.Transcendence.MixedTate.Elliptic.QGalois
import Mathlib.NumberTheory.Cyclotomic.CyclotomicCharacter
import Mathlib.RingTheory.RootsOfUnity.Complex

/-!
# Cyclotomic conjugacy of the first coefficient

Because the coefficients at infinity are integers, conjugating the form
fixes it there. The q-expansion principle at the lower cusp sends its
lower parameter x to x/u, with u the cyclotomic character. Taking x=u
forces the square of every automorphism to fix the lower character value.
-/

noncomputable section

namespace EffectiveBSD.Level

open CongruenceSubgroup UpperHalfPlane
open OAI.NumberTheory.Transcendence.MixedTate.Modular
open OAI.NumberTheory.RankCircuits.XL.Classic
open scoped MatrixGroups ModularForm

open Matrix ModularForm
open OAI.NumberTheory.Transcendence.MixedTate.Elliptic

variable {N T m : ℕ} [NeZero N] {A : Atlas} {F : CuspForm (Gamma0 N) 2}

theorem self_conjugate [QGalois] (h : Score F (fun n => (A.coeff n : ℂ)))
    (σ : ℂ ≃+* ℂ) : QConjugates σ N 2 F F := by
  let f := forgetLevel (Gamma1_in_Gamma0 N) F
  have hf : HasQ 1 f (fun n => (A.coeff n : ℂ)) := h
  obtain ⟨g,hg⟩ := QGalois.cusp σ f
  have he : (g : ℍ → ℂ) = f := by
    refine (hasQ g).ext hf fun n => ?_
    have hh : coeff g n = σ (coeff f n) := hg.1 n
    rw [hh, hf.coeff_eq, map_intCast]
  rw [he] at hg
  exact hg

theorem move_width (F : CuspForm (Gamma0 N) 2) (hd : N ∣ T^2) (x : ℕ) :
    (qExpansion N ((F : ℍ → ℂ) ∣[(2 : ℤ)] low ((T : ℤ)*x))).coeff N = notes T F x 1 := by
  let f := forgetLevel (Gamma1_in_Gamma0 N) F
  let g := slashSL (low ((T : ℤ)*x)) (atGamma f)
  have hh := (hasQ_move F hd x).widen (NeZero.pos N)
  rw [move, lower, slash_qsl] at hh
  have he := (hasQ_gamma g).unique hh (Nat.cast_pos.mpr (NeZero.pos N)) N
  rw [ite_eq_left (dvd_refl N), Nat.div_self (NeZero.pos N)] at he
  exact he

theorem low_twist (T : ℕ) (u : (ZMod N)ˣ) :
    let D := Matrix.diagonal ![1, (u : ZMod N)]
    (low ((T : ℤ) * (u : ZMod N).val)).val.map (Int.castRingHom (ZMod N)) * D =
      D * (low ((T : ℤ) * 1)).val.map (Int.castRingHom (ZMod N)) := by
  intro D
  ext i j
  dsimp only [D]
  rw [mul_diagonal, diagonal_mul]
  fin_cases i <;> fin_cases j <;> simp [low, mul_comm]

theorem cyclo_exists (σ : ℂ ≃+* ℂ) (N : ℕ) [NeZero N] :
    ∃ u : (ZMod N)ˣ, ∀ z : ℂ, z^N = 1 → σ z = z^(u : ZMod N).val := by
  have h := (Complex.isPrimitiveRoot_exp N (NeZero.ne _)).card_rootsOfUnity
  exact ⟨modularCyclotomicCharacter ℂ h σ, fun z hz =>
    modularCyclotomicCharacter.spec ℂ h σ (rootsOfUnity.mkOfPowEq z hz).property⟩

theorem lower_conjugate [QGalois] (h : Score F (fun n => (A.coeff n : ℂ)))
    (hd : N ∣ T^2) (σ : ℂ ≃+* ℂ) (u : (ZMod N)ˣ)
    (hu : ∀ z : ℂ, z^N = 1 → σ z = z^(u : ZMod N).val) :
    notes T F 1 1 = σ (notes T F (u : ZMod N).val 1) := by
  rw [← move_width F hd 1, ← move_width F hd (u : ZMod N).val]
  exact (self_conjugate h σ).2 u hu _ _ (low_twist T u) N

theorem square_fixes [QGalois] [NeZero m]
    (h : Score F (fun n => (A.coeff n : ℂ))) (hT : N = T*m) (ht : m^2 ∣ T)
    (hm : 1 < m) (σ : ℂ ≃+* ℂ) : σ (σ (notes T F 1 1)) = notes T F 1 1 := by
  obtain ⟨u, hu⟩ := cyclo_exists σ N
  have hz : (notes T F 1 1)^N = 1 := by
    apply orderOf_dvd_iff_pow_eq_one.mp
    exact (orderOf_dvd_of_pow_eq_one (notes_period h hT ht hm)).trans
      (by rw [hT]; exact dvd_mul_left _ _)
  have hs := lower_conjugate h (square_dvd hT ht) σ u hu
  rw [notes_pow h hT ht hm (u : ZMod N).val, ← hu _ hz] at hs
  exact hs.symm

end EffectiveBSD.Level
