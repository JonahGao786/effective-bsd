/-
Adapted from Deicyde/diophantine-z-q, ZInQKernel/Contrib/HeckeFE/Basic.lean
at 498e451f0c602c018d511593813d702197048412, Apache-2.0, see LICENSE.
Generalized CRT to odd moduli congruent to 3 mod 4. Added the even twist
at the prime 2, both Fourier identities and the associated finite checks.
-/
import A1.GaussPrime

open Complex Real Set Filter Asymptotics HurwitzZeta

namespace ZInQ.Contrib.HeckeFE

section
variable (U : ZMod 4 × ZMod 4 → ℂ)

noncomputable def cdCharU (d : ℕ) (x : ZMod (4 * d) × ZMod (4 * d)) : ℂ :=
  (jacobiSym ((x.1.val : ℤ) ^ 2 + (x.2.val : ℤ) ^ 2) d : ℂ) *
    U (((x.1.val : ℤ) : ZMod 4), ((x.2.val : ℤ) : ZMod 4))

theorem cdCharU_intCast {d : ℕ} [NeZero d] (p : ℤ × ℤ) :
    cdCharU U d ((p.1 : ZMod (4 * d)), (p.2 : ZMod (4 * d))) =
      (jacobiSym (p.1 ^ 2 + p.2 ^ 2) d : ℂ) * U ((p.1 : ZMod 4), (p.2 : ZMod 4)) := by
  have h4d : ∀ x : ℤ, ((x : ZMod (4 * d)).val : ℤ) ≡ x [ZMOD (4 * d : ℕ)] := fun x => by
    rw [ZMod.val_intCast]; exact Int.emod_emod_of_dvd x (dvd_refl _)
  have hd : ∀ x : ℤ, ((x : ZMod (4 * d)).val : ℤ) ≡ x [ZMOD d] := fun x => by
    have := h4d x; push_cast at this; exact this.of_mul_left 4
  have h4 : ∀ x : ℤ, ((x : ZMod (4 * d)).val : ℤ) ≡ x [ZMOD 4] := fun x => by
    have := h4d x; push_cast at this; exact this.of_mul_right d
  unfold cdCharU
  dsimp only
  rw [jacobiSym.mod_left' (((hd p.1).pow 2).add ((hd p.2).pow 2)),
    (ZMod.intCast_eq_intCast_iff _ _ 4).mpr (h4 p.1),
    (ZMod.intCast_eq_intCast_iff _ _ 4).mpr (h4 p.2)]

noncomputable def g2SumU (ν : ℤ × ℤ) : ℂ :=
  ∑ a : Fin 4 × Fin 4, U ((((a.1 : ℕ) : ℤ) : ZMod 4), (((a.2 : ℕ) : ℤ) : ZMod 4)) *
    cexp (2 * π * I * (((a.1 : ℕ) : ℂ) * ν.1 + ((a.2 : ℕ) : ℂ) * ν.2) / 4)

theorem fourierHat_cd_three (hU : ∀ a b, U (-a, -b) = -U (a, b)) {d : ℕ} (hd4 : d % 4 = 3) (ν : ℤ × ℤ) :
    fourierHat (4 * d) (cdCharU U d) ν = -g2SumU U ν * oddSum d ν := by
  have hodd : Odd d := Nat.odd_iff.mpr (by omega)
  have hd0 : 0 < d := hodd.pos
  have : NeZero d := ⟨hd0.ne'⟩
  have hdC : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hd0.ne'
  have hMC : ((4 * d : ℕ) : ℂ) ≠ 0 := by push_cast; exact mul_ne_zero (by norm_num) hdC
  set F : ℤ → ℤ → ℂ := fun x y => (jacobiSym (x ^ 2 + y ^ 2) d : ℂ) *
    U ((x : ZMod 4), (y : ZMod 4)) *
      cexp (2 * π * I * ((x : ℂ) * ν.1 + (y : ℂ) * ν.2) / ((4 * d : ℕ) : ℂ)) with hFdef
  -- periodicity of `F`
  have hmodd : ∀ x : ℤ, x % ((4 * d : ℕ) : ℤ) ≡ x [ZMOD d] := fun x => by
    have : (x % ((4 * d : ℕ) : ℤ)) ≡ x [ZMOD ((4 * d : ℕ) : ℤ)] :=
      Int.emod_emod_of_dvd x (dvd_refl _)
    push_cast at this
    exact this.of_mul_left 4
  have hmod4 : ∀ x : ℤ, ((x % ((4 * d : ℕ) : ℤ) : ℤ) : ZMod 4) = (x : ZMod 4) := fun x => by
    have : (x % ((4 * d : ℕ) : ℤ)) ≡ x [ZMOD ((4 * d : ℕ) : ℤ)] :=
      Int.emod_emod_of_dvd x (dvd_refl _)
    push_cast at this
    exact (ZMod.intCast_eq_intCast_iff _ _ 4).mpr (this.of_mul_right d)
  have hperx : ∀ x y : ℤ, F x y = F (x % ((4 * d : ℕ) : ℤ)) y := fun x y => by
    simp only [F]
    rw [hmod4, jacobiSym.mod_left' (((hmodd x).pow 2).add_right _).symm, intCast_emod_eq,
      add_mul, add_right_comm, cexp_shift hMC]
  have hpery : ∀ x y : ℤ, F x y = F x (y % ((4 * d : ℕ) : ℤ)) := fun x y => by
    simp only [F]
    rw [hmod4, jacobiSym.mod_left' (((hmodd y).pow 2).add_left _).symm, intCast_emod_eq,
      add_mul, ← add_assoc, cexp_shift hMC]
  -- the summand of `fourierHat` is `F`
  have h1 : fourierHat (4 * d) (cdCharU U d) ν =
      ∑ j1 : Fin (4 * d), ∑ j2 : Fin (4 * d), F j1 j2 := by
    rw [fourierHat, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun j1 _ => Finset.sum_congr rfl fun j2 _ => ?_
    rw [cdCharU_intCast U (d := d) ((j1 : ℤ), (j2 : ℤ))]
    simp only [F, ech]
    congr 2
    push_cast
    ring
  -- CRT on both coordinates
  have h2 : ∑ j1 : Fin (4 * d), ∑ j2 : Fin (4 * d), F j1 j2 =
      ∑ a1 : Fin 4, ∑ b1 : Fin d, ∑ a2 : Fin 4, ∑ b2 : Fin d,
        F (d * a1 + 4 * b1) (d * a2 + 4 * b2) := by
    have hin : ∀ x : ℤ, ∑ j2 : Fin (4 * d), F x j2 =
        ∑ a2 : Fin 4, ∑ b2 : Fin d, F x (d * a2 + 4 * b2) := fun x =>
      sum_crt hodd (F x) fun y => hpery x y
    simp_rw [hin]
    exact sum_crt hodd (fun x => ∑ a2 : Fin 4, ∑ b2 : Fin d, F x (d * a2 + 4 * b2))
      fun x => Finset.sum_congr rfl fun a2 _ =>
        Finset.sum_congr rfl fun b2 _ => hperx x _
  -- each term factors
  have hd4' : (d : ZMod 4) = -1 := by rw [← ZMod.natCast_mod, hd4]; rfl
  have hJ16 : jacobiSym 16 d = 1 := by
    have h4 : Int.gcd 4 d = 1 := by
      rw [show (4 : ℤ) = ((4 : ℕ) : ℤ) by norm_num, Int.gcd_natCast_natCast]
      exact Nat.Coprime.pow_left 2 ((Nat.coprime_two_left).mpr hodd)
    have := jacobiSym.sq_one' h4
    norm_num at this; exact this
  have h3 : ∀ (a1 a2 : Fin 4) (b1 b2 : Fin d),
      F (d * a1 + 4 * b1) (d * a2 + 4 * b2) =
        -(U ((((a1 : ℕ) : ℤ) : ZMod 4), (((a2 : ℕ) : ℤ) : ZMod 4)) *
          cexp (2 * π * I * (((a1 : ℕ) : ℂ) * ν.1 + ((a2 : ℕ) : ℂ) * ν.2) / 4)) *
        ((jacobiSym (((b1 : ℕ) : ℤ) ^ 2 + ((b2 : ℕ) : ℤ) ^ 2) d : ℂ) *
          cexp (2 * π * I * (((b1 : ℕ) : ℂ) * ν.1 + ((b2 : ℕ) : ℂ) * ν.2) / d)) := by
    intro a1 a2 b1 b2
    simp only [F]
    have hj : jacobiSym ((d * a1 + 4 * b1 : ℤ) ^ 2 + (d * a2 + 4 * b2 : ℤ) ^ 2) d =
        jacobiSym (((b1 : ℕ) : ℤ) ^ 2 + ((b2 : ℕ) : ℤ) ^ 2) d := by
      rw [jacobiSym.mod_left' (b := d) (a₂ := 16 * (((b1 : ℕ) : ℤ) ^ 2 + ((b2 : ℕ) : ℤ) ^ 2)),
        jacobiSym.mul_left, hJ16, one_mul]
      exact Int.modEq_of_dvd ⟨-(d * ((a1 : ℕ) : ℤ) ^ 2 + 8 * ((a1 : ℕ) : ℤ) * ((b1 : ℕ) : ℤ) +
        d * ((a2 : ℕ) : ℤ) ^ 2 + 8 * ((a2 : ℕ) : ℤ) * ((b2 : ℕ) : ℤ)), by ring⟩
    have hu : (((d * a1 + 4 * b1 : ℤ) : ZMod 4), ((d * a2 + 4 * b2 : ℤ) : ZMod 4)) =
        (-(((a1 : ℕ) : ℤ) : ZMod 4), -(((a2 : ℕ) : ℤ) : ZMod 4)) := by
      push_cast
      rw [hd4', show (4 : ZMod 4) = 0 from rfl]
      simp
    have he : cexp (2 * π * I * (((d * a1 + 4 * b1 : ℤ) : ℂ) * ν.1 +
        ((d * a2 + 4 * b2 : ℤ) : ℂ) * ν.2) / ((4 * d : ℕ) : ℂ)) =
        cexp (2 * π * I * (((a1 : ℕ) : ℂ) * ν.1 + ((a2 : ℕ) : ℂ) * ν.2) / 4) *
        cexp (2 * π * I * (((b1 : ℕ) : ℂ) * ν.1 + ((b2 : ℕ) : ℂ) * ν.2) / d) := by
      rw [← Complex.exp_add]
      congr 1
      push_cast
      field_simp
      ring
    rw [hj, hu, hU, he]
    ring
  rw [h1, h2, g2SumU, oddSum, Fintype.sum_prod_type, Fintype.sum_prod_type,
    ← Finset.sum_neg_distrib, Finset.sum_mul]
  refine Finset.sum_congr rfl fun a1 _ => ?_
  rw [Finset.sum_comm, ← Finset.sum_neg_distrib, Finset.sum_mul]
  refine Finset.sum_congr rfl fun a2 _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun b1 _ => ?_
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun b2 _ => h3 a1 a2 b1 b2


end

theorem unitOf_neg (a b : ZMod 4) : unitOf (-a, -b) = -unitOf (a,b) := by
  have h : ∀ x y : ZMod 4, unitG (-x, -y) = -unitG (x, y) := by decide
  rw [unitOf_eq_unitG, unitOf_eq_unitG, h, map_neg]

/-- At odd norm the factor (2/N) is negative exactly at N ≡ 5 mod 8. -/
def evenUnitG (t : ZMod 4 × ZMod 4) : GaussianInt :=
  if (t.1.val ^ 2 + t.2.val ^ 2) % 8 = 5 then -unitG t else unitG t

noncomputable def evenUnitOf (t : ZMod 4 × ZMod 4) : ℂ := ((evenUnitG t : GaussianInt) : ℂ)

theorem evenUnitOf_neg (a b : ZMod 4) : evenUnitOf (-a, -b) = -evenUnitOf (a,b) := by
  have h : ∀ x y : ZMod 4, evenUnitG (-x, -y) = -evenUnitG (x, y) := by decide
  rw [evenUnitOf, evenUnitOf, h, map_neg]

def g2EvenG (n : ZMod 4 × ZMod 4) : GaussianInt :=
  ∑ a : Fin 4 × Fin 4, evenUnitG ((((a.1 : ℕ) : ℤ) : ZMod 4), (((a.2 : ℕ) : ℤ) : ZMod 4)) *
    iPow ((((a.1 : ℕ) : ℤ) : ZMod 4) * n.1 + (((a.2 : ℕ) : ℤ) : ZMod 4) * n.2)

theorem g2EvenSum_eq (ν : ℤ × ℤ) :
    g2SumU evenUnitOf ν = ((g2EvenG ((ν.1 : ZMod 4), (ν.2 : ZMod 4)) : GaussianInt) : ℂ) := by
  rw [g2SumU, g2EvenG, map_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [map_mul, evenUnitOf]
  congr 1
  have := cexp_two_pi_I_div_four (((a.1 : ℕ) : ℤ) * ν.1 + ((a.2 : ℕ) : ℤ) * ν.2)
  push_cast at this ⊢
  exact this


/-- The extra factor at 2 changes the Fourier scalar and removes the rotation. -/
theorem g2EvenG_table :
    ∀ m1 m2 : ZMod 4, g2EvenG (m1, m2) = 4 * ⟨0, 1⟩ * evenUnitG (m1, m2) := by
  decide

theorem oddGauss_squarefree {d : ℕ} (ho : Odd d) (hs : Squarefree d) : OddGauss d :=
  oddGauss_of_prime (fun p hp hp2 => by
    have : Fact p.Prime := ⟨hp⟩
    exact oddGauss_prime hp2) d ho hs

theorem jacobiSym_two_of_seven {d : ℕ} (hd : d % 8 = 7) : jacobiSym 2 d = 1 := by
  rw [jacobiSym.at_two (Nat.odd_iff.mpr (by omega)), ZMod.χ₈_nat_eq_if_mod_eight]
  have h2 : d % 2 ≠ 0 := by omega
  simp [h2, hd]

theorem cdFourier_seven {d : ℕ} (hd : d % 8 = 7) (hs : Squarefree d) :
    FourierRel (4 * d) (cdChar d) (-(4 * d * (1 + I))) := by
  have hd4 : d % 4 = 3 := by omega
  have hO := oddGauss_squarefree (Nat.odd_iff.mpr (by omega)) hs
  have hcrt : ∀ ν : ℤ × ℤ, fourierHat (4 * d) (cdChar d) ν = -g2Sum ν * oddSum d ν :=
    fourierHat_cd_three unitOf unitOf_neg hd4
  have : NeZero d := ⟨by omega⟩
  refine ⟨fun μ => ?_, fun ν hν => ?_⟩
  · rw [hcrt, g2Sum_eq, hO, cdChar_intCast]
    push_cast
    rw [g2G_table.1, map_mul, map_mul, ← unitOf_eq_unitG]
    have hN : (μ.1 - μ.2) ^ 2 + (μ.1 + μ.2) ^ 2 = 2 * (μ.1 ^ 2 + μ.2 ^ 2) := by ring
    simp only [hN, jacobiSym.mul_left, jacobiSym_two_of_seven hd]
    push_cast
    have h4 : GaussianInt.toComplex 4 = 4 := map_ofNat _ 4
    simp [GaussianInt.toComplex_def', h4]
    ring
  · rw [hcrt, g2Sum_eq]
    have hpar : (((ν.1 : ZMod 4) + (ν.2 : ZMod 4))).val % 2 = 1 := by
      have h := ZMod.val_intCast (n := 4) (ν.1 + ν.2)
      push_cast at h
      obtain ⟨k, hk⟩ := hν
      have : ((((ν.1 : ZMod 4) + (ν.2 : ZMod 4))).val : ℤ) % 2 = 1 := by rw [h]; omega
      omega
    rw [g2G_table.2 _ _ hpar]
    simp


/-- The Fourier sign needed for d = 2e, with e ≡ 3 mod 4. -/
theorem cdFourier_even {e : ℕ} (he : e % 4 = 3) (hs : Squarefree e) (ν : ℤ × ℤ) :
    fourierHat (4 * e) (cdCharU evenUnitOf e) ν =
    -(((4 * e : ℕ) : ℂ) * I) *
      cdCharU evenUnitOf e ((ν.1 : ZMod (4 * e)), (ν.2 : ZMod (4 * e))) := by
  have : NeZero e := ⟨hs.ne_zero⟩
  have hO := oddGauss_squarefree (Nat.odd_iff.mpr (by omega)) hs
  rw [fourierHat_cd_three evenUnitOf evenUnitOf_neg he, g2EvenSum_eq, hO, cdCharU_intCast]
  rw [g2EvenG_table, map_mul, map_mul, evenUnitOf]
  have h4 : GaussianInt.toComplex 4 = 4 := map_ofNat _ 4
  simp [GaussianInt.toComplex_def', h4]
  ring

end ZInQ.Contrib.HeckeFE
