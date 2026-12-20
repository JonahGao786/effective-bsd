/-
Adapted for Lean 4.34.1 from Deicyde/diophantine-z-q at
498e451f0c602c018d511593813d702197048412, Apache-2.0, see LICENSE.
ZInQKernel sources: Contrib/HeckeFE/Basic.
Modified imports and scope. Only declarations for the CM L-series are included.
-/
import A1.Euler

open Complex Real Set Filter Asymptotics HurwitzZeta

namespace ZInQ.Contrib.HeckeFE
/-! ### `CdFourier` from the odd quadratic Gauss sum (node C2): CRT and the 2-part -/

/-- The CRT parametrization `(a, b) ↦ d a + 4 b` of `ℤ / 4d`, `d` odd. -/
theorem crt_injective {d : ℕ} (hd : Odd d) :
    Function.Injective fun x : Fin 4 × Fin d =>
      ((d * x.1 + 4 * x.2) % (4 * d) : ℕ) := by
  rintro ⟨a, b⟩ ⟨a', b'⟩ h
  simp only at h
  have hM : d * a + 4 * b ≡ d * a' + 4 * b' [MOD 4 * d] := h
  have h4 : d * a ≡ d * a' [MOD 4] := by
    have := hM.of_mul_right d
    have e1 : d * a + 4 * b ≡ d * a [MOD 4] := by
      simp [Nat.ModEq, Nat.add_mul_mod_self_left]
    have e2 : d * a' + 4 * b' ≡ d * a' [MOD 4] := by
      simp [Nat.ModEq, Nat.add_mul_mod_self_left]
    exact e1.symm.trans (this.trans e2)
  have hdd : d * a + 4 * b ≡ d * a' + 4 * b' [MOD d] := hM.of_mul_left 4
  have hd' : 4 * b ≡ 4 * b' [MOD d] := by
    have e1 : d * a + 4 * b ≡ 4 * b [MOD d] := by
      simp [Nat.ModEq]
    have e2 : d * a' + 4 * b' ≡ 4 * b' [MOD d] := by
      simp [Nat.ModEq]
    exact e1.symm.trans (hdd.trans e2)
  have hc4 : Nat.gcd 4 d = 1 := by
    have : Nat.Coprime 2 d := (Nat.coprime_two_left).mpr hd
    exact Nat.Coprime.pow_left 2 this
  have ha := Nat.ModEq.cancel_left_of_coprime hc4 h4
  have hb := Nat.ModEq.cancel_left_of_coprime (by rw [Nat.gcd_comm]; exact hc4) hd'
  have ha' : (a : ℕ) = a' := by
    have := ha; unfold Nat.ModEq at this
    rwa [Nat.mod_eq_of_lt a.2, Nat.mod_eq_of_lt a'.2] at this
  have hb' : (b : ℕ) = b' := by
    have := hb; unfold Nat.ModEq at this
    rwa [Nat.mod_eq_of_lt b.2, Nat.mod_eq_of_lt b'.2] at this
  rw [Fin.ext ha', Fin.ext hb']

/-- **CRT for sums**: for a `4d`-periodic `g`,
`Σ_{j mod 4d} g(j) = Σ_{a mod 4} Σ_{b mod d} g(da + 4b)`. -/
theorem sum_crt {d : ℕ} (hd : Odd d) (g : ℤ → ℂ) (hg : ∀ x : ℤ, g x = g (x % (4 * d : ℕ))) :
    ∑ j : Fin (4 * d), g j = ∑ a : Fin 4, ∑ b : Fin d, g (d * a + 4 * b) := by
  have hd0 : 0 < d := hd.pos
  rw [← Finset.sum_product']
  let φ : Fin 4 × Fin d → Fin (4 * d) := fun x =>
    ⟨(d * x.1 + 4 * x.2) % (4 * d), Nat.mod_lt _ (by positivity)⟩
  have hinj : Function.Injective φ := fun x y h => crt_injective hd (Fin.ext_iff.mp h)
  have hbij : Function.Bijective φ := by
    rw [Fintype.bijective_iff_injective_and_card]
    exact ⟨hinj, by simp [Fintype.card_fin, Fintype.card_prod]⟩
  refine (Fintype.sum_bijective φ hbij _ _ fun x => ?_).symm
  simp only [φ]
  rw [hg (d * x.1 + 4 * x.2)]
  congr 1

/-- The 2-part of `ĉ_d`: `Σ_{a ∈ (ℤ/4)²} u(a) e((a₁ν₁ + a₂ν₂)/4)`. -/
noncomputable def g2Sum (ν : ℤ × ℤ) : ℂ :=
  ∑ a : Fin 4 × Fin 4, unitOf ((((a.1 : ℕ) : ℤ) : ZMod 4), (((a.2 : ℕ) : ℤ) : ZMod 4)) *
    cexp (2 * π * I * (((a.1 : ℕ) : ℂ) * ν.1 + ((a.2 : ℕ) : ℂ) * ν.2) / 4)

/-- The odd part of `ĉ_d`: `Σ_{b ∈ (ℤ/d)²} (N(b)/d) e((b₁ν₁ + b₂ν₂)/d)`. -/
noncomputable def oddSum (d : ℕ) (ν : ℤ × ℤ) : ℂ :=
  ∑ b : Fin d × Fin d, (jacobiSym (((b.1 : ℕ) : ℤ) ^ 2 + ((b.2 : ℕ) : ℤ) ^ 2) d : ℂ) *
    cexp (2 * π * I * (((b.1 : ℕ) : ℂ) * ν.1 + ((b.2 : ℕ) : ℂ) * ν.2) / d)

theorem cexp_two_pi_I_int_mul (n : ℤ) : cexp (2 * π * I * n) = 1 := by
  rw [show (2 * π * I * n : ℂ) = n * (2 * π * I) by ring]
  exact Complex.exp_int_mul_two_pi_mul_I n

theorem cexp_shift {M : ℕ} (hM : (M : ℂ) ≠ 0) (A : ℂ) (k n : ℤ) :
    cexp (2 * π * I * (A + ((k * M : ℤ) : ℂ) * n) / M) = cexp (2 * π * I * A / M) := by
  rw [show 2 * π * I * (A + ((k * M : ℤ) : ℂ) * n) / M = 2 * π * I * A / M +
      2 * π * I * ((k * n : ℤ) : ℂ) by push_cast; field_simp,
    Complex.exp_add, cexp_two_pi_I_int_mul, mul_one]

theorem intCast_emod_eq (x : ℤ) (M : ℕ) :
    ((x % (M : ℤ) : ℤ) : ℂ) = (x : ℂ) + ((-(x / (M : ℤ)) * M : ℤ) : ℂ) := by
  have := Int.emod_add_ediv_mul x (M : ℤ)
  have h : x % (M : ℤ) = x + (-(x / (M : ℤ)) * M) := by linarith
  rw [h]; push_cast; ring

/-- **Factorization of `ĉ_d`** into the 2-part and the odd part (`d ≡ 1 (mod 4)`). -/
theorem fourierHat_cd_eq {d : ℕ} (hd4 : d % 4 = 1) (ν : ℤ × ℤ) :
    fourierHat (4 * d) (cdChar d) ν = g2Sum ν * oddSum d ν := by
  have hodd : Odd d := Nat.odd_iff.mpr (by omega)
  have hd0 : 0 < d := hodd.pos
  have : NeZero d := ⟨hd0.ne'⟩
  have hdC : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hd0.ne'
  have hMC : ((4 * d : ℕ) : ℂ) ≠ 0 := by push_cast; exact mul_ne_zero (by norm_num) hdC
  set F : ℤ → ℤ → ℂ := fun x y => (jacobiSym (x ^ 2 + y ^ 2) d : ℂ) *
    unitOf ((x : ZMod 4), (y : ZMod 4)) *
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
  have h1 : fourierHat (4 * d) (cdChar d) ν =
      ∑ j1 : Fin (4 * d), ∑ j2 : Fin (4 * d), F j1 j2 := by
    rw [fourierHat, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun j1 _ => Finset.sum_congr rfl fun j2 _ => ?_
    rw [cdChar_intCast (d := d) ((j1 : ℤ), (j2 : ℤ))]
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
  have hd4' : (d : ZMod 4) = 1 := by rw [← ZMod.natCast_mod, hd4]; rfl
  have hJ16 : jacobiSym 16 d = 1 := by
    have h4 : Int.gcd 4 d = 1 := by
      rw [show (4 : ℤ) = ((4 : ℕ) : ℤ) by norm_num, Int.gcd_natCast_natCast]
      exact Nat.Coprime.pow_left 2 ((Nat.coprime_two_left).mpr hodd)
    have := jacobiSym.sq_one' h4
    norm_num at this; exact this
  have h3 : ∀ (a1 a2 : Fin 4) (b1 b2 : Fin d),
      F (d * a1 + 4 * b1) (d * a2 + 4 * b2) =
        (unitOf ((((a1 : ℕ) : ℤ) : ZMod 4), (((a2 : ℕ) : ℤ) : ZMod 4)) *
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
        ((((a1 : ℕ) : ℤ) : ZMod 4), (((a2 : ℕ) : ℤ) : ZMod 4)) := by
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
    rw [hj, hu, he]
    ring
  rw [h1, h2, g2Sum, oddSum, Fintype.sum_prod_type, Fintype.sum_prod_type, Finset.sum_mul]
  refine Finset.sum_congr rfl fun a1 _ => ?_
  rw [Finset.sum_comm, Finset.sum_mul]
  refine Finset.sum_congr rfl fun a2 _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun b1 _ => ?_
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun b2 _ => h3 a1 a2 b1 b2

/-- `i^k` in `ℤ[i]` for `k ∈ ℤ/4`. -/
def iPow (k : ZMod 4) : GaussianInt := (⟨0, 1⟩ : GaussianInt) ^ k.val

theorem cexp_two_pi_I_div_four (m : ℤ) :
    cexp (2 * π * I * m / 4) = ((iPow (m : ZMod 4) : GaussianInt) : ℂ) := by
  have hI : cexp (π / 2 * I) = I := by
    rw [Complex.exp_mul_I, ← ofReal_ofNat, ← ofReal_div, ← ofReal_cos, ← ofReal_sin,
      Real.cos_pi_div_two, Real.sin_pi_div_two]; simp
  have h1 : cexp (2 * π * I * m / 4) = I ^ m := by
    rw [show (2 * π * I * m / 4 : ℂ) = m * (π / 2 * I) by ring, Complex.exp_int_mul, hI]
  have h4 : I ^ (4 : ℤ) = 1 := by
    rw [show (4 : ℤ) = ((4 : ℕ) : ℤ) by norm_num, zpow_natCast, Complex.I_pow_four]
  have h2 : I ^ m = I ^ ((m : ZMod 4).val) := by
    have hm : m = 4 * (m / 4) + ((m : ZMod 4).val : ℤ) := by
      rw [ZMod.val_intCast]; omega
    conv_lhs => rw [hm]
    rw [zpow_add₀ I_ne_zero, zpow_mul, h4, one_zpow, one_mul, zpow_natCast]
  rw [h1, h2, iPow, map_pow]
  congr 1
  simp [GaussianInt.toComplex_def']

/-- The 2-part in `ℤ[i]`. -/
def g2G (n : ZMod 4 × ZMod 4) : GaussianInt :=
  ∑ a : Fin 4 × Fin 4, unitG ((((a.1 : ℕ) : ℤ) : ZMod 4), (((a.2 : ℕ) : ℤ) : ZMod 4)) *
    iPow ((((a.1 : ℕ) : ℤ) : ZMod 4) * n.1 + (((a.2 : ℕ) : ℤ) : ZMod 4) * n.2)

theorem g2Sum_eq (ν : ℤ × ℤ) :
    g2Sum ν = ((g2G ((ν.1 : ZMod 4), (ν.2 : ZMod 4)) : GaussianInt) : ℂ) := by
  rw [g2Sum, g2G, map_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [map_mul, ← unitOf_eq_unitG]
  congr 1
  have := cexp_two_pi_I_div_four (((a.1 : ℕ) : ℤ) * ν.1 + ((a.2 : ℕ) : ℤ) * ν.2)
  push_cast at this ⊢
  exact this

/-- The 2-part table (16 × 16 terms), by `decide`. -/
theorem g2G_table :
    (∀ m1 m2 : ZMod 4, g2G (m1 - m2, m1 + m2) = 4 * (1 + ⟨0, 1⟩) * unitG (m1, m2)) ∧
    (∀ n1 n2 : ZMod 4, (n1 + n2).val % 2 = 1 → g2G (n1, n2) = 0) := by
  decide

/-- **The odd quadratic Gauss sum over `(ℤ/d)²`** (node C2, odd part):
`Σ_{b ∈ (ℤ/d)²} (N(b)/d) e((b₁ν₁ + b₂ν₂)/d) = d (N(ν)/d)`. Numerically VERIFIED for
`d ∈ {5, 13, 21, 3, 7}` (`fourier_check.py`); for prime `d = p` it is `g(χ_p)² χ_p(−1) = p`
(`p ≡ 1 (mod 4)`) or the quadratic Gauss sum of `𝔽_{p²}` (`p ≡ 3 (mod 4)`). -/
def OddGauss (d : ℕ) : Prop :=
  ∀ ν : ℤ × ℤ, oddSum d ν = d * (jacobiSym (ν.1 ^ 2 + ν.2 ^ 2) d : ℂ)

/-- **`CdFourier` from the odd Gauss sum** (the CRT and the 2-part are proved). -/
theorem cdFourier_of_oddGauss {d : ℕ} (hd4 : d % 4 = 1) (hO : OddGauss d) : CdFourier d := by
  have : NeZero d := ⟨by omega⟩
  refine ⟨fun μ => ?_, fun ν hν => ?_⟩
  · rw [fourierHat_cd_eq hd4, g2Sum_eq, hO, cdChar_intCast]
    push_cast
    rw [g2G_table.1, map_mul, map_mul, ← unitOf_eq_unitG]
    have hN : (μ.1 - μ.2) ^ 2 + (μ.1 + μ.2) ^ 2 = 2 * (μ.1 ^ 2 + μ.2 ^ 2) := by ring
    simp only [hN, jacobiSym.mul_left]
    push_cast
    have h4 : GaussianInt.toComplex 4 = 4 := map_ofNat _ 4
    simp [GaussianInt.toComplex_def', h4]
    ring
  · rw [fourierHat_cd_eq hd4, g2Sum_eq]
    have hpar : (((ν.1 : ZMod 4) + (ν.2 : ZMod 4))).val % 2 = 1 := by
      have h := ZMod.val_intCast (n := 4) (ν.1 + ν.2)
      push_cast at h
      obtain ⟨k, hk⟩ := hν
      have : ((((ν.1 : ZMod 4) + (ν.2 : ZMod 4))).val : ℤ) % 2 = 1 := by rw [h]; omega
      omega
    rw [g2G_table.2 _ _ hpar]
    simp

/-- **The two literature Props from three elementary statements**: the Euler product of
`L(ψ_d, s)` (`HeckeEuler`, about `ℤ[i]`), Gauss's theorem at split primes (`GaussSplit`), and the
odd quadratic Gauss sum (`OddGauss`). -/
theorem literature_hecke_fe_of_euler_gauss_oddGauss
    (hE : ∀ d : ℕ, d % 8 = 5 → Squarefree d → HeckeEuler d)
    (hS : ∀ d : ℕ, d % 8 = 5 → Squarefree d → GaussSplit d)
    (hO : ∀ d : ℕ, d % 8 = 5 → Squarefree d → OddGauss d) :
    HeckeContinuation5 ∧ ZInQ.Literature.FunctionalEquation5 :=
  literature_hecke_fe_of_euler_gauss_fourier hE hS fun d h5 hsq =>
    cdFourier_of_oddGauss (by omega) (hO d h5 hsq)

end ZInQ.Contrib.HeckeFE
