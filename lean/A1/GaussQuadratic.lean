/-
Adapted for Lean 4.34.1 from Deicyde/diophantine-z-q at
498e451f0c602c018d511593813d702197048412, Apache-2.0, see LICENSE.
ZInQKernel sources: Contrib/HeckeFE/Basic.
Modified imports and scope. Only declarations for the CM L-series are included.
-/
import A1.Fourier

open Complex Real Set Filter Asymptotics HurwitzZeta

namespace ZInQ.Contrib.HeckeFE
/-! ### `OddGauss` is multiplicative: reduction to odd primes -/

theorem crt_injective2 {m n : ℕ} (hmn : Nat.Coprime m n) :
    Function.Injective fun x : Fin m × Fin n => ((n * x.1 + m * x.2) % (m * n) : ℕ) := by
  rintro ⟨a, b⟩ ⟨a', b'⟩ h
  simp only at h
  have hM : n * a + m * b ≡ n * a' + m * b' [MOD m * n] := h
  have hm' : n * a ≡ n * a' [MOD m] := by
    have := hM.of_mul_right n
    have e1 : n * a + m * b ≡ n * a [MOD m] := by simp [Nat.ModEq]
    have e2 : n * a' + m * b' ≡ n * a' [MOD m] := by simp [Nat.ModEq]
    exact e1.symm.trans (this.trans e2)
  have hn' : m * b ≡ m * b' [MOD n] := by
    have := hM.of_mul_left m
    have e1 : n * a + m * b ≡ m * b [MOD n] := by simp [Nat.ModEq]
    have e2 : n * a' + m * b' ≡ m * b' [MOD n] := by simp [Nat.ModEq]
    exact e1.symm.trans (this.trans e2)
  have ha := Nat.ModEq.cancel_left_of_coprime hmn hm'
  have hb := Nat.ModEq.cancel_left_of_coprime (by rw [Nat.gcd_comm]; exact hmn) hn'
  have ha' : (a : ℕ) = a' := by
    have := ha; unfold Nat.ModEq at this
    rwa [Nat.mod_eq_of_lt a.2, Nat.mod_eq_of_lt a'.2] at this
  have hb' : (b : ℕ) = b' := by
    have := hb; unfold Nat.ModEq at this
    rwa [Nat.mod_eq_of_lt b.2, Nat.mod_eq_of_lt b'.2] at this
  rw [Fin.ext ha', Fin.ext hb']

theorem sum_crt2 {m n : ℕ} (hmn : Nat.Coprime m n) (hm : 0 < m) (hn : 0 < n) (g : ℤ → ℂ)
    (hg : ∀ x : ℤ, g x = g (x % (m * n : ℕ))) :
    ∑ j : Fin (m * n), g j = ∑ a : Fin m, ∑ b : Fin n, g (n * a + m * b) := by
  rw [← Finset.sum_product']
  let φ : Fin m × Fin n → Fin (m * n) := fun x =>
    ⟨(n * x.1 + m * x.2) % (m * n), Nat.mod_lt _ (by positivity)⟩
  have hinj : Function.Injective φ := fun x y h => crt_injective2 hmn (Fin.ext_iff.mp h)
  have hbij : Function.Bijective φ := by
    rw [Fintype.bijective_iff_injective_and_card]
    exact ⟨hinj, by simp [Fintype.card_fin, Fintype.card_prod]⟩
  refine (Fintype.sum_bijective φ hbij _ _ fun x => ?_).symm
  simp only [φ]
  rw [hg (n * x.1 + m * x.2)]
  congr 1

/-- **Multiplicativity of the odd Gauss sum**: `OddGauss m ∧ OddGauss n ⟹ OddGauss (mn)` for
coprime `m, n > 0`. -/
theorem oddGauss_mul {m n : ℕ} (hmn : Nat.Coprime m n) (hm : 0 < m) (hn : 0 < n)
    (hOm : OddGauss m) (hOn : OddGauss n) : OddGauss (m * n) := by
  intro ν
  have : NeZero m := ⟨hm.ne'⟩
  have : NeZero n := ⟨hn.ne'⟩
  have hmC : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
  have hnC : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  have hMC : ((m * n : ℕ) : ℂ) ≠ 0 := by push_cast; exact mul_ne_zero hmC hnC
  set G : ℤ → ℤ → ℂ := fun x y => (jacobiSym (x ^ 2 + y ^ 2) (m * n) : ℂ) *
    cexp (2 * π * I * ((x : ℂ) * ν.1 + (y : ℂ) * ν.2) / ((m * n : ℕ) : ℂ)) with hGdef
  have hmodd : ∀ x : ℤ, x % ((m * n : ℕ) : ℤ) ≡ x [ZMOD ((m * n : ℕ) : ℤ)] := fun x =>
    Int.emod_emod_of_dvd x (dvd_refl _)
  have hperx : ∀ x y : ℤ, G x y = G (x % ((m * n : ℕ) : ℤ)) y := fun x y => by
    simp only [G]
    rw [jacobiSym.mod_left' (((hmodd x).pow 2).add_right _).symm, intCast_emod_eq,
      add_mul, add_right_comm, cexp_shift hMC]
  have hpery : ∀ x y : ℤ, G x y = G x (y % ((m * n : ℕ) : ℤ)) := fun x y => by
    simp only [G]
    rw [jacobiSym.mod_left' (((hmodd y).pow 2).add_left _).symm, intCast_emod_eq,
      add_mul, ← add_assoc, cexp_shift hMC]
  have h1 : oddSum (m * n) ν = ∑ j1 : Fin (m * n), ∑ j2 : Fin (m * n), G j1 j2 := by
    rw [oddSum, Fintype.sum_prod_type]
    rfl
  have h2 : ∑ j1 : Fin (m * n), ∑ j2 : Fin (m * n), G j1 j2 =
      ∑ a1 : Fin m, ∑ b1 : Fin n, ∑ a2 : Fin m, ∑ b2 : Fin n,
        G (n * a1 + m * b1) (n * a2 + m * b2) := by
    have hin : ∀ x : ℤ, ∑ j2 : Fin (m * n), G x j2 =
        ∑ a2 : Fin m, ∑ b2 : Fin n, G x (n * a2 + m * b2) := fun x =>
      sum_crt2 hmn hm hn (G x) fun y => hpery x y
    simp_rw [hin]
    exact sum_crt2 hmn hm hn (fun x => ∑ a2 : Fin m, ∑ b2 : Fin n, G x (n * a2 + m * b2))
      fun x => Finset.sum_congr rfl fun a2 _ => Finset.sum_congr rfl fun b2 _ => hperx x _
  have hgm : Int.gcd (n : ℤ) m = 1 := by
    rw [Int.gcd_natCast_natCast, Nat.gcd_comm]; exact hmn
  have hgn : Int.gcd (m : ℤ) n = 1 := by
    rw [Int.gcd_natCast_natCast]; exact hmn
  have h3 : ∀ (a1 a2 : Fin m) (b1 b2 : Fin n),
      G (n * a1 + m * b1) (n * a2 + m * b2) =
        ((jacobiSym (((a1 : ℕ) : ℤ) ^ 2 + ((a2 : ℕ) : ℤ) ^ 2) m : ℂ) *
          cexp (2 * π * I * (((a1 : ℕ) : ℂ) * ν.1 + ((a2 : ℕ) : ℂ) * ν.2) / m)) *
        ((jacobiSym (((b1 : ℕ) : ℤ) ^ 2 + ((b2 : ℕ) : ℤ) ^ 2) n : ℂ) *
          cexp (2 * π * I * (((b1 : ℕ) : ℂ) * ν.1 + ((b2 : ℕ) : ℂ) * ν.2) / n)) := by
    intro a1 a2 b1 b2
    simp only [G]
    have hjm : jacobiSym (((n : ℤ) * a1 + m * b1) ^ 2 + ((n : ℤ) * a2 + m * b2) ^ 2) m =
        jacobiSym (((a1 : ℕ) : ℤ) ^ 2 + ((a2 : ℕ) : ℤ) ^ 2) m := by
      rw [jacobiSym.mod_left' (b := m)
          (a₂ := (n : ℤ) ^ 2 * (((a1 : ℕ) : ℤ) ^ 2 + ((a2 : ℕ) : ℤ) ^ 2)),
        jacobiSym.mul_left, jacobiSym.sq_one' hgm, one_mul]
      exact Int.modEq_of_dvd ⟨-(2 * n * ((a1 : ℕ) : ℤ) * ((b1 : ℕ) : ℤ) + m * ((b1 : ℕ) : ℤ) ^ 2 +
        2 * n * ((a2 : ℕ) : ℤ) * ((b2 : ℕ) : ℤ) + m * ((b2 : ℕ) : ℤ) ^ 2), by ring⟩
    have hjn : jacobiSym (((n : ℤ) * a1 + m * b1) ^ 2 + ((n : ℤ) * a2 + m * b2) ^ 2) n =
        jacobiSym (((b1 : ℕ) : ℤ) ^ 2 + ((b2 : ℕ) : ℤ) ^ 2) n := by
      rw [jacobiSym.mod_left' (b := n)
          (a₂ := (m : ℤ) ^ 2 * (((b1 : ℕ) : ℤ) ^ 2 + ((b2 : ℕ) : ℤ) ^ 2)),
        jacobiSym.mul_left, jacobiSym.sq_one' hgn, one_mul]
      exact Int.modEq_of_dvd ⟨-(n * ((a1 : ℕ) : ℤ) ^ 2 + 2 * m * ((a1 : ℕ) : ℤ) * ((b1 : ℕ) : ℤ) +
        n * ((a2 : ℕ) : ℤ) ^ 2 + 2 * m * ((a2 : ℕ) : ℤ) * ((b2 : ℕ) : ℤ)), by ring⟩
    have he : cexp (2 * π * I * ((((n : ℤ) * a1 + m * b1 : ℤ) : ℂ) * ν.1 +
        (((n : ℤ) * a2 + m * b2 : ℤ) : ℂ) * ν.2) / ((m * n : ℕ) : ℂ)) =
        cexp (2 * π * I * (((a1 : ℕ) : ℂ) * ν.1 + ((a2 : ℕ) : ℂ) * ν.2) / m) *
        cexp (2 * π * I * (((b1 : ℕ) : ℂ) * ν.1 + ((b2 : ℕ) : ℂ) * ν.2) / n) := by
      rw [← Complex.exp_add]
      congr 1
      push_cast
      field_simp
      ring
    rw [jacobiSym.mul_right, hjm, hjn, he]
    push_cast
    ring
  have h4 : ∑ a1 : Fin m, ∑ b1 : Fin n, ∑ a2 : Fin m, ∑ b2 : Fin n,
      G (n * a1 + m * b1) (n * a2 + m * b2) = oddSum m ν * oddSum n ν := by
    rw [oddSum, oddSum, Fintype.sum_prod_type, Fintype.sum_prod_type, Finset.sum_mul]
    refine Finset.sum_congr rfl fun a1 _ => ?_
    rw [Finset.sum_comm, Finset.sum_mul]
    refine Finset.sum_congr rfl fun a2 _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun b1 _ => ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun b2 _ => h3 a1 a2 b1 b2
  rw [h1, h2, h4, hOm ν, hOn ν, jacobiSym.mul_right]
  push_cast
  ring

theorem oddGauss_one : OddGauss 1 := by
  intro ν
  simp [oddSum, jacobiSym.one_right]

/-- **`OddGauss d` for odd squarefree `d` from the odd primes.** -/
theorem oddGauss_of_prime (hP : ∀ p : ℕ, p.Prime → p ≠ 2 → OddGauss p) :
    ∀ d : ℕ, Odd d → Squarefree d → OddGauss d := by
  intro d
  induction d using Nat.recOnPosPrimePosCoprime with
  | prime_pow p k hp hk =>
    intro hodd hsq
    have hp' : p.Prime := hp
    have hk1 : k = 1 := ((Nat.squarefree_pow_iff hp'.one_lt.ne' hk.ne').mp hsq).2
    subst hk1
    rw [pow_one] at hodd ⊢
    exact hP p hp' (by rintro rfl; exact absurd hodd (by decide))
  | zero => intro h; simp at h
  | one => intro _ _; exact oddGauss_one
  | coprime a b ha hb hab iha ihb =>
    intro hodd hsq
    have hoa : Odd a := (Nat.odd_mul.mp hodd).1
    have hob : Odd b := (Nat.odd_mul.mp hodd).2
    exact oddGauss_mul hab (by omega) (by omega) (iha hoa (Squarefree.of_mul_left hsq))
      (ihb hob (Squarefree.of_mul_right hsq))

/-- **The two literature Props from three elementary statements**: the Euler product of
`L(ψ_d, s)` (`HeckeEuler`, about `ℤ[i]`), Gauss's theorem at split primes (`GaussSplit`), and the
quadratic Gauss sum over `𝔽_p²` for odd primes `p` (`OddGauss p`). -/
theorem literature_hecke_fe_of_euler_gauss_oddGaussPrime
    (hE : ∀ d : ℕ, d % 8 = 5 → Squarefree d → HeckeEuler d)
    (hS : ∀ d : ℕ, d % 8 = 5 → Squarefree d → GaussSplit d)
    (hP : ∀ p : ℕ, p.Prime → p ≠ 2 → OddGauss p) :
    HeckeContinuation5 ∧ ZInQ.Literature.FunctionalEquation5 :=
  literature_hecke_fe_of_euler_gauss_oddGauss hE hS fun d h5 hsq =>
    oddGauss_of_prime hP d (Nat.odd_iff.mpr (by omega)) hsq

/-! ### `GaussSplit d` from `GaussSplit 1` (quadratic twist) -/

/-- `#{(x, y) ∈ 𝔽_p² : y² = x³ − d²x} = p + Σ_x ((x³ − d²x)/p)` for odd `p`. -/
theorem card_cd_affine_eq {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) (d : ℕ) :
    (Nat.card {xy : ZMod p × ZMod p // xy.2 ^ 2 = xy.1 ^ 3 - (d : ZMod p) ^ 2 * xy.1} : ℤ) =
      p + ∑ x : ZMod p, quadraticChar (ZMod p) (x ^ 3 - (d : ZMod p) ^ 2 * x) := by
  classical
  have hc : ringChar (ZMod p) ≠ 2 := by rw [ZMod.ringChar_zmod_n]; exact hp2
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype, Finset.card_filter, Fintype.sum_prod_type]
  push_cast
  have : ∀ x : ZMod p, (∑ y : ZMod p, if y ^ 2 = x ^ 3 - (d : ZMod p) ^ 2 * x then (1 : ℤ) else 0) =
      quadraticChar (ZMod p) (x ^ 3 - (d : ZMod p) ^ 2 * x) + 1 := fun x => by
    rw [← quadraticChar_card_sqrts hc, Set.toFinset_ofPred, Finset.card_filter]
    push_cast; rfl
  simp_rw [this]
  rw [Finset.sum_add_distrib]
  simp [ZMod.card, add_comm]

/-- The quadratic twist: `Σ_x ((x³ − d²x)/p) = (d/p) Σ_x ((x³ − x)/p)` for `p ∤ d`. -/
theorem sum_quadraticChar_twist {p : ℕ} [Fact p.Prime] (d : ℕ) (hpd : (d : ZMod p) ≠ 0) :
    ∑ x : ZMod p, quadraticChar (ZMod p) (x ^ 3 - (d : ZMod p) ^ 2 * x) =
      quadraticChar (ZMod p) d * ∑ x : ZMod p, quadraticChar (ZMod p) (x ^ 3 - x) := by
  rw [Finset.mul_sum, ← Equiv.sum_comp (Equiv.mulLeft₀ (d : ZMod p) hpd)]
  refine Finset.sum_congr rfl fun t _ => ?_
  change quadraticChar (ZMod p) (((d : ZMod p) * t) ^ 3 - (d : ZMod p) ^ 2 * ((d : ZMod p) * t)) = _
  have h : ((d : ZMod p) * t) ^ 3 - (d : ZMod p) ^ 2 * ((d : ZMod p) * t) =
      (d : ZMod p) ^ 2 * ((d : ZMod p) * (t ^ 3 - t)) := by ring
  rw [h, map_mul, quadraticChar_sq_one' hpd, one_mul, map_mul]

/-- `heckeCoeff d p = (p/d) · heckeCoeff 1 p` (the factor `(N α/d)` is constant on the fiber). -/
theorem heckeCoeff_prime_twist (d p : ℕ) :
    heckeCoeff d p = (jacobiSym p d : ℂ) * heckeCoeff 1 p := by
  rw [heckeCoeff, heckeCoeff, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun q hq => ?_
  rw [mem_normFiber.mp hq, jacobiSym.one_right]
  push_cast
  ring

/-- **`GaussSplit d` from the single curve `y² = x³ − x`** (`d ≡ 1 (mod 4)`, odd squarefree). -/
theorem gaussSplit_of_one {d : ℕ} (hd4 : d % 4 = 1) (hsq : Squarefree d) (h1 : GaussSplit 1) :
    GaussSplit d := by
  intro p hp hp4 hpd
  have : Fact p.Prime := ⟨hp⟩
  have hodd : Odd d := Nat.odd_iff.mpr (by omega)
  have hp2 : p ≠ 2 := by rintro rfl; omega
  have h2d : ¬ p ∣ 2 * d := by
    intro h
    rcases (Nat.Prime.dvd_mul hp).mp h with h | h
    · exact hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp h)
    · exact hpd h
  have h21 : ¬ p ∣ 2 * 1 := by
    intro h
    rcases (Nat.Prime.dvd_mul hp).mp h with h | h
    · exact hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp h)
    · exact hp.one_lt.ne' (Nat.dvd_one.mp h)
  have hpdZ : (d : ZMod p) ≠ 0 := by
    rw [Ne, ZMod.natCast_eq_zero_iff]; exact hpd
  -- `a_p(C_d) = (d/p) a_p(C_1)`
  have hcd : ZInQ.Literature.cdCoeff d p = -∑ x : ZMod p,
      quadraticChar (ZMod p) (x ^ 3 - (d : ZMod p) ^ 2 * x) := by
    rw [cdCoeff_eq_LFunction hodd hsq hp.ne_zero,
      ZInQ.Literature.LFunction_cd_apply_prime_eq_sub_card hodd hsq p h2d, card_cd_affine_eq hp2]
    ring
  have hc1 : ZInQ.Literature.cdCoeff 1 p = -∑ x : ZMod p, quadraticChar (ZMod p) (x ^ 3 - x) := by
    rw [cdCoeff_eq_LFunction odd_one squarefree_one hp.ne_zero]
    rw [ZInQ.Literature.LFunction_cd_apply_prime_eq_sub_card odd_one squarefree_one p h21,
      card_cd_affine_eq hp2 1]
    simp only [Nat.cast_one, one_pow, one_mul]
    ring
  have hleg : quadraticChar (ZMod p) d = jacobiSym p d := by
    have := jacobiSym.legendreSym.to_jacobiSym p d
    rw [legendreSym] at this
    push_cast at this
    rw [this, jacobiSym.quadratic_reciprocity_one_mod_four' hodd hp4]
  rw [heckeCoeff_prime_twist, ← h1 p hp hp4 (by
    intro h; exact hp.one_lt.ne' (Nat.dvd_one.mp h)), hcd, hc1,
    sum_quadraticChar_twist d hpdZ, hleg]
  push_cast
  ring

/-- **Final form**: the two literature Props from `HeckeEuler` (about `ℤ[i]`), Gauss's theorem for
the single curve `y² = x³ − x` (`GaussSplit 1`), and the quadratic Gauss sums `OddGauss p`. -/
theorem literature_hecke_fe_final
    (hE : ∀ d : ℕ, d % 8 = 5 → Squarefree d → HeckeEuler d)
    (h1 : GaussSplit 1)
    (hP : ∀ p : ℕ, p.Prime → p ≠ 2 → OddGauss p) :
    HeckeContinuation5 ∧ ZInQ.Literature.FunctionalEquation5 :=
  literature_hecke_fe_of_euler_gauss_oddGaussPrime hE
    (fun d h5 hsq => gaussSplit_of_one (by omega) hsq h1) hP

end ZInQ.Contrib.HeckeFE
