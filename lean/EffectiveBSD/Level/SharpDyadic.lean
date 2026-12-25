/-
Copyright (c) 2026 MINGZE GAO. Released under the Apache 2.0 license.
-/

import EffectiveBSD.Level.Fricke
import EffectiveBSD.Level.Conjugation
import EffectiveBSD.Level.Cyclotomic

/-!
# The dyadic exponent of a StrongAt level is at most eight

Modulo 16 the first coefficient of each odd lower translate is a fixed
scalar times an additive character. A matrix identity normalizes the
square of that scalar to one, contradicting the action of the automorphism
that cubes the sixteenth roots of unity.
-/

noncomputable section

/-!
# Finite arithmetic for the refinement at 2

These congruences are all in ℤ/16ℤ. Every finite computation is
checked by kernel reduction. There is no native evaluation.
-/

namespace EffectiveBSD.Level.Dyadic

abbrev R := ZMod 16

def odd (n : R) : Prop := n^4 = 1

instance (n : R) : Decidable (odd n) := inferInstanceAs (Decidable (n^4 = 1))

theorem odd_iff : ∀ n : R, odd n ↔ 8*n ≠ 0 := by decide +kernel

theorem odd_eight : ∀ n : R, odd n → 8*n = 8 := by decide +kernel

theorem odd_one_add : ∀ n : R, odd (1+2*n) := by decide +kernel

theorem odd_add_even : ∀ n m : R, odd n → odd (n+2*m) := by decide +kernel

theorem odd_inverse : ∀ n : R, odd n → odd (n^3) ∧ 2*n^3 = 2*n := by decide +kernel

theorem odd_form : ∀ n : R, odd n → ∃ b : R, n = 1+2*b := by decide +kernel

theorem shift_step : ∀ a : R, ∃ b : R, 2 = b * (2 - 4*a) := by decide +kernel

theorem shift_q : ∀ a y : R, odd y → (1+4*a*y)*y = y+4*a := by decide +kernel

theorem shift_u : ∀ a y : R, odd y → 2*(1+4*a*y)^3 = 2-8*a := by decide +kernel

theorem odd_square : ∀ a : R, odd a → 8*a^2 = 8 := by decide +kernel

theorem shift_v : ∀ m u : R, odd u →
    2*u-8*m = (u+2*m)*(2-4*(m*u)) := by decide +kernel

theorem odd_nat_iff (n : ℕ) : odd (n:R) ↔ ¬ 2 ∣ n := by
  rw [odd_iff, show (8:R) = ((8:ℕ):R) from rfl,
    ← Nat.cast_mul, ne_eq, ZMod.natCast_eq_zero_iff]
  omega

def pair (a b x y : R) : Prop := (a=x ∧ b=y) ∨ (a=y ∧ b=x)

instance (a b x y : R) : Decidable (pair a b x y) :=
  inferInstanceAs (Decidable ((a=x ∧ b=y) ∨ (a=y ∧ b=x)))

set_option maxHeartbeats 800000 in
theorem inverse_pair : ∀ n t : R, odd n → odd t →
    pair (2+t*n^3) (-2+t*n^3) (n*(t+2)) (n*(t-2)) := by decide +kernel

def phase (m t j : R) : R := j*(1+2*m*j)^3 + t*(1+2*m*j)

set_option maxHeartbeats 1000000 in
theorem normal_pair : ∀ m u : R, odd u →
    let t := u + 2*m
    pair (phase m t (t+2)) (phase m t (t-2)) (2*u+2) (2*u-2) := by decide +kernel

end EffectiveBSD.Level.Dyadic

/-!
# Sixteenth roots and the odd orbit of the translated first coefficient
-/

namespace EffectiveBSD.Level.Dyadic

abbrev e : AddChar R ℂ := ZMod.stdAddChar

theorem e_injective : Function.Injective e := ZMod.injective_stdAddChar

theorem e_ne (x : R) : e x ≠ 0 := by
  have h : e x * e (-x) = 1 := by rw [← AddChar.map_add_eq_mul, add_neg_cancel, AddChar.map_zero_eq_one]
  intro hx
  simp [hx] at h

theorem e_pow (x : R) (n : ℕ) : e x ^ n = e ((n:R)*x) := by
  rw [← nsmul_eq_mul, AddChar.map_nsmul_eq_pow]

theorem primitive_e : IsPrimitiveRoot (e 1) 16 := by
  apply primitive_of_prime_power (k := 3) Nat.prime_two
  · rw [e_pow, Nat.cast_pow, show ((2:ℕ):R)^(3+1)*1 = 0 by decide, AddChar.map_zero_eq_one]
  · rw [e_pow, ← e.map_zero_eq_one, e_injective.ne_iff]
    decide

theorem primitive_e₂ : IsPrimitiveRoot (e 2) 8 := by
  apply primitive_of_prime_power (k := 2) Nat.prime_two
  · rw [e_pow, Nat.cast_pow, show ((2:ℕ):R)^(2+1)*2 = 0 by decide, AddChar.map_zero_eq_one]
  · rw [e_pow, ← e.map_zero_eq_one, e_injective.ne_iff]
    decide

theorem e_of_primitive {z : ℂ} (hz : IsPrimitiveRoot z 8) :
    ∃ u : R, odd u ∧ z = e (2*u) := by
  obtain ⟨a,-,ha⟩ := primitive_e₂.eq_pow_of_pow_eq_one hz.pow_eq_one
  refine ⟨a, ?_, by rw [← ha, e_pow, mul_comm]⟩
  rw [odd_iff]
  intro h
  have he : z^4 = 1 := by
    rw [← ha, e_pow, e_pow]
    rw [show ((4:ℕ):R) * ((a:R)*2) = 8*a by push_cast; ring, h, AddChar.map_zero_eq_one]
  exact (by decide : ¬ (8:ℕ) ∣ 4) (hz.dvd_of_pow_eq_one _ he)

theorem e_eight : e 8 = -1 := by
  have h : (e 8)^2 = 1 := by
    rw [e_pow, show ((2:ℕ):R)*8 = 0 by decide, AddChar.map_zero_eq_one]
  apply (sq_eq_one_iff.mp h).resolve_left
  rw [← e.map_zero_eq_one, e_injective.eq_iff]
  decide

def beta : ℂ := e 2 + e (-2)

theorem beta_ne : beta ≠ 0 := by
  intro h
  have he : e 2 = e (8 + -2) := by
    rw [AddChar.map_add_eq_mul, e_eight, neg_one_mul]
    exact eq_neg_of_add_eq_zero_left h
  exact (by decide : (2:R) ≠ 8 + -2) (e_injective he)

theorem pair_sum {a b x y : R} (h : pair a b x y) : e a + e b = e x + e y := by
  rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · rfl
  · exact add_comm _ _

theorem beta_times {n t : R} (hn : odd n) (ht : odd t) :
    beta * e (t*n^3) = e (n*(t+2)) + e (n*(t-2)) := by
  rw [beta, add_mul, ← AddChar.map_add_eq_mul, ← AddChar.map_add_eq_mul]
  exact pair_sum (inverse_pair _ _ hn ht)

theorem odd_orbit (B : R → ℂ) {m u : R} (hu : odd u)
    (h : ∀ y : R, odd y → B (y+2) = e (2*u-8*m) * B (y+4*m*u)) :
    ∃ C : ℂ, ∀ y : R, odd y → B y = C * e ((u+2*m)*y) := by
  let t := u+2*m
  let v := 2-4*(m*u)
  let C := B 1 / e t
  have step (y : R) (hy : odd y) : B (y+v) = e (t*v) * B y := by
    have h' := h (y+2*(-2*m*u)) (odd_add_even _ _ hy)
    rw [show y+2*(-2*m*u)+2 = y+v by unfold v; ring,
      show y+2*(-2*m*u)+4*m*u = y by ring, shift_v _ _ hu] at h'
    exact h'
  have he (n : ℕ) : B (1+(n:R)*v) = C * e (t*(1+(n:R)*v)) := by
    induction n with
    | zero =>
      rw [Nat.cast_zero, zero_mul, add_zero, mul_one]
      exact (div_mul_cancel₀ _ (e_ne _)).symm
    | succ n ih =>
      have hn : odd (1+(n:R)*v) := by
        rw [show 1+(n:R)*v = 1+2*((n:R)*(1-2*(m*u))) by unfold v; ring]
        exact odd_one_add _
      rw [Nat.cast_succ, add_mul, one_mul, ← add_assoc, step _ hn, ih, mul_add t _ v,
        AddChar.map_add_eq_mul]
      ring
  refine ⟨C, fun y hy => ?_⟩
  obtain ⟨a,ha⟩ := odd_form _ hy
  obtain ⟨b,hb⟩ := shift_step (m*u)
  have hy' : y = 1 + (((a*b).val : ℕ) : R)*v := by
    rw [ZMod.natCast_zmod_val, mul_assoc, show b*v = 2 from hb.symm, mul_comm a, ← ha]
  rw [hy']
  exact he _

end EffectiveBSD.Level.Dyadic

/-!
# Lower translations at a level divisible by 512

Write N = 16 T with T = 32 M. Upper translation by j/16 followed by
lower translation by Ty equals, on the given form, lower translation by
Tay followed by upper translation by j/(16a), with the latter fraction
interpreted using the inverse of a = 1 + 2Mjy modulo 16.
-/

namespace EffectiveBSD.Level.Dyadic

open CongruenceSubgroup UpperHalfPlane Matrix
open OAI.NumberTheory.Transcendence.MixedTate.Modular
open OAI.NumberTheory.RankCircuits.XL.Classic
open scoped MatrixGroups ModularForm

variable {N T M : ℕ} {f : ℍ → ℂ}

theorem step_square (hN : N = T*16) (hT : T = 32*M) : N ∣ T^2 := by
  rw [hN, hT]
  exact ⟨2*M, by ring⟩

private theorem slide_turn_nat (hf : InvAt 2 (Gamma0 N) f)
    (hN : N = T*16) (hT : T = 32*M) (j y k z : ℕ)
    (hj : (j:R) = (1+2*(M:R)*j*y)*k)
    (hy : (y:R) = (1-2*(M:R)*y*k)*z) :
    move T (f ∣[(2:ℤ)] Umat (j/16)) y =
      (move T f z) ∣[(2:ℤ)] Umat (k/16) := by
  let a : ℤ := 1+2*(M:ℤ)*j*y
  let d : ℤ := 1-2*(M:ℤ)*y*k
  obtain ⟨b,hb⟩ : (16:ℤ) ∣ (j:ℤ)-a*k := by
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp
    unfold a
    push_cast
    exact sub_eq_zero.mpr hj
  have hy' : (16:ℤ) ∣ (y:ℤ)-d*z := by
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp
    unfold d
    push_cast
    exact sub_eq_zero.mpr hy
  have hd : (Umat (j/16) * lower ((T:ℤ)*y)).det.val =
      (lower ((T:ℤ)*z) * Umat (k/16)).det.val := by
    simp only [map_mul, Units.val_mul, det_lower, det_U]
  obtain ⟨γ,he,hγ⟩ := factor_qsl (a-b*T*z) b ((T:ℤ)*(y-d*z)) d hd (by
    have hb' : (j:ℚ)-(1+2*(M:ℚ)*j*y)*k = 16*(b:ℚ) := by
      unfold a at hb
      exact_mod_cast hb
    rw [Units.val_mul, Units.val_mul, val_U, val_lower, val_lower, val_U,
      mul_fin_two, mul_fin_two, mul_fin_two, hT]
    unfold a d
    push_cast
    apply congr_two
    · ring
    · linear_combination (1/16) * hb'
    · ring
    · ring)
  have hmem : γ ∈ Gamma0 N := by
    apply Gamma0_mem.mpr
    rw [hγ]
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr
    rw [hN, Nat.cast_mul]
    exact mul_dvd_mul_left _ hy'
  rw [move, move, ← SlashAction.slash_mul, ← SlashAction.slash_mul, he,
    SlashAction.slash_mul, hf.qsl_slash _ hmem]

def slide (f : ℍ → ℂ) (j : R) : ℍ → ℂ := f ∣[(2:ℤ)] Umat (j.val/16)

def turn (T : ℕ) (f : ℍ → ℂ) (y : R) : ℍ → ℂ := move T f y.val

def pitches (T : ℕ) (f : ℍ → ℂ) (y : R) : ℕ → ℂ := notes T f y.val

def B (T : ℕ) (f : ℍ → ℂ) (y : R) : ℂ := pitches T f y 1

theorem slide_turn (hf : InvAt 2 (Gamma0 N) f)
    (hN : N = T*16) (hT : T = 32*M) (j y : R) :
    let a := 1+2*(M:R)*j*y
    turn T (slide f j) y = slide (turn T f (a*y)) (j*a^3) := by
  intro a
  have ha : a^4 = 1 := by
    rw [show a = 1+2*((M:R)*j*y) by unfold a; ring]
    exact odd_one_add _
  have hk : a*(j*a^3) = j := by rw [mul_left_comm, ← pow_succ', ha, mul_one]
  apply slide_turn_nat hf hN hT
  · simp only [ZMod.natCast_zmod_val]
    exact hk.symm
  · simp only [ZMod.natCast_zmod_val]
    calc
      y = y*(a-2*(M:R)*y*(a*(j*a^3))) := by rw [hk]; unfold a; ring
      _ = (1-2*(M:R)*y*(j*a^3))*(a*y) := by ring

theorem turn_add (hf : InvAt 2 (Gamma0 N) f) (hN : N = T*16) (x y : R) :
    turn T (turn T f x) y = turn T f (x+y) := by
  unfold turn
  rw [← move_add]
  exact move_congr hf hN (by simp)

theorem turn_add_form (T : ℕ) (f g : ℍ → ℂ) (x : R) :
    turn T (f+g) x = turn T f x + turn T g x := by
  unfold turn move
  exact SlashAction.add_slash ..

theorem turn_smul (T : ℕ) (f : ℍ → ℂ) (c : ℂ) (x : R) :
    turn T (c • f) x = c • turn T f x :=
  rat_smul_slash (pos_lower _) _ _ _

theorem hasQ_slide {c : ℕ → ℂ} (hf : HasQ 1 f c) (j : R) :
    HasQ 1 (slide f j) (fun n => e ((n:R)*j) * c n) := hf.shift 2 j

variable [NeZero N]

theorem hasQ_turn (F : CuspForm (Gamma0 N) 2) (hd : N ∣ T^2) (x : R) :
    HasQ 1 (turn T F x) (pitches T F x) := hasQ_move F hd _

theorem hasQ_slide_turn (F : CuspForm (Gamma0 N) 2)
    (hN : N = T*16) (hT : T = 32*M) (j y : R) :
    let a := 1+2*(M:R)*j*y
    HasQ 1 (turn T (slide F j) y)
      (fun n => e ((n:R)*(j*a^3)) * pitches T F (a*y) n) := by
  intro a
  rw [slide_turn (invAt F) hN hT]
  exact hasQ_slide (hasQ_turn F (step_square hN hT) (a*y)) (j*a^3)

end EffectiveBSD.Level.Dyadic

/-!
# Even vanishing and the first coefficient at odd lower translates
-/

namespace EffectiveBSD.Level.Dyadic

open CongruenceSubgroup UpperHalfPlane
open OAI.NumberTheory.Transcendence.MixedTate.Modular
open OAI.NumberTheory.RankCircuits.XL.Classic
open scoped MatrixGroups ModularForm

variable {N T M : ℕ} {A : Atlas} {F : CuspForm (Gamma0 N) 2}
    (hA : A.StrongAt N) (h : Score F (fun n => (A.coeff n : ℂ)))
    (hN : N = T*16) (hT : T = 32*M)

include hN in
theorem B_nat (F : CuspForm (Gamma0 N) 2) (n : ℕ) :
    B T F (n:R) = notes T F n 1 := by
  unfold B pitches notes
  rw [move_congr (invAt F) hN (x := (n:R).val) (y := n) (by simp)]

include hN in
theorem B_double (F : CuspForm (Gamma0 N) 2) (n : ℕ) :
    B T F (2*(n:R)) = notes (2*T) F n 1 := by
  rw [show (2*(n:R)) = ((2*n:ℕ):R) by simp, B_nat hN]
  unfold notes move
  push_cast
  rw [show (T:ℤ)*(2*n) = (2*T:ℤ)*n by ring]

variable [NeZero N]

include hN hT h in
theorem B_even {u : R} (hB : B T F 2 = e (2*u)) (x : R) :
    B T F (2*x) = e (2*u*x) := by
  have hN' : N = 2*T*8 := by rw [hN]; ring
  have ht : 8^2 ∣ 2*T := ⟨M, by rw [hT]; ring⟩
  have he := notes_pow h hN' ht (by decide) x.val
  rw [← B_double hN F, ← B_double hN F, Nat.cast_one, mul_one, hB,
    ZMod.natCast_zmod_val, e_pow, ZMod.natCast_zmod_val, mul_comm x] at he
  exact he

omit [NeZero N] in
include hA hN in
theorem even_coeff (n : ℕ) (hn : ¬ odd (n:R)) : A.coeff n = 0 := by
  have h2 : 2^2 ∣ N := by rw [hN]; exact dvd_mul_of_dvd_right (by decide : 2^2 ∣ 16) _
  exact vanishing hA ⟨2,Nat.prime_two⟩ h2 n (Classical.byContradiction fun h' => hn ((odd_nat_iff n).mpr h'))

include hA hN hT h in
theorem pitches_even (x : R) (n : ℕ) (hn : ¬ odd (n:R)) : pitches T F x n = 0 := by
  have hF : HasQ 1 F (fun k => (A.coeff k:ℂ)) := h
  have hs : slide F 8 = (-1:ℂ) • (F : ℍ → ℂ) := by
    refine (hasQ_slide hF 8).ext (hF.smul _) (fun k => ?_)
    by_cases hk : odd (k:R)
    · rw [mul_comm (k:R), odd_eight _ hk, e_eight]
    · rw [even_coeff hA hN k hk, Int.cast_zero, mul_zero, mul_zero]
  have ht := slide_turn (invAt F) hN hT 8 x
  have ha : (1:R)+2*M*8*x = 1 := by
    rw [mul_right_comm (2:R), show (2:R)*8 = 0 by decide, zero_mul, zero_mul, add_zero]
  dsimp only at ht
  rw [ha, one_pow, one_mul, mul_one, hs, turn_smul] at ht
  have hm := hasQ_turn F (step_square hN hT) x
  have he := hasQ_slide hm 8
  rw [← ht] at he
  have h0 := he.unique (hm.smul (-1)) one_pos n
  have hn' : 8*(n:R) = 0 := Classical.byContradiction fun h' => hn ((odd_iff _).mpr h')
  rw [mul_comm (n:R), hn', AddChar.map_zero_eq_one, one_mul, neg_one_mul] at h0
  have hz := sub_eq_zero.mpr h0
  rw [sub_neg_eq_add, ← two_mul] at hz
  exact (mul_eq_zero.mp hz).resolve_left (by norm_num)

include h hN hT in
theorem pitches_odd (x : R) (n : ℕ) (hn : odd (n:R)) :
    pitches T F x n = (A.coeff n : ℂ) * B T F (x*(n:R)^3) := by
  have hp : 0 < n := by
    by_contra! hzero
    exact (odd_nat_iff n).mp hn (by rw [Nat.eq_zero_of_le_zero hzero]; exact dvd_zero _)
  let y := (n:R)^2*x
  have he := notes_square h (step_square hN hT) hp y.val
  have h1 : ((n^2*y.val : ℕ):R) = (x.val:R) := by
    push_cast
    rw [ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]
    unfold y
    rw [← mul_assoc, ← pow_add, show (n:R)^(2+2) = 1 from hn, one_mul]
  have h2 : ((n*y.val : ℕ):R) = ((x*(n:R)^3).val:R) := by
    push_cast
    rw [ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]
    unfold y
    ring
  unfold notes at he
  rw [move_congr (invAt F) hN h1, move_congr (invAt F) hN h2] at he
  exact he

include hA hN hT h in
theorem turn_two {u : R} (hB : B T F 2 = e (2*u)) :
    turn T F 2 = slide F (2*u) := by
  have hF : HasQ 1 F (fun k => (A.coeff k:ℂ)) := h
  refine (hasQ_turn F (step_square hN hT) 2).ext (hasQ_slide hF _) (fun n => ?_)
  by_cases hn : odd (n:R)
  · rw [pitches_odd h hN hT _ n hn, (odd_inverse _ hn).2,
      B_even h hN hT hB, mul_comm (A.coeff n:ℂ), mul_comm (n:R)]
  · rw [pitches_even hA h hN hT _ n hn, even_coeff hA hN n hn, Int.cast_zero, mul_zero]

include hA hN hT h in
theorem odd_first {u : R} (hu : odd u) (hB : B T F 2 = e (2*u)) :
    ∃ C : ℂ, ∀ y : R, odd y → B T F y = C * e ((u+2*M)*y) := by
  apply odd_orbit _ hu
  intro y hy
  have hh := hasQ_slide_turn F hN hT (2*u) y
  dsimp only at hh
  rw [← turn_two hA h hN hT hB, turn_add (invAt F) hN, add_comm (2:R) y] at hh
  have he := (hasQ_turn F (step_square hN hT) (y+2)).unique hh one_pos 1
  have hstep : (2*u)*(1+4*((M:R)*u)*y)^3 = 2*u-8*M := by
    rw [mul_right_comm, shift_u _ _ hy]
    rw [sub_mul, show 8*((M:R)*u)*u = (8*u^2)*(M:R) by ring, odd_square _ hu]
  rw [Nat.cast_one, one_mul,
    show (1:R)+2*M*(2*u)*y = 1+4*((M:R)*u)*y by ring, hstep,
    shift_q _ _ hy, ← mul_assoc 4 (M:R) u] at he
  exact he

include hA hN hT h in
theorem turn_one {u C} (hu : odd u)
    (hB : ∀ y : R, odd y → B T F y = C * e ((u+2*M)*y)) :
    let t := u+2*(M:R)
    beta • turn T F 1 = C • (slide F (t+2) + slide F (t-2)) := by
  intro t
  have hF : HasQ 1 F (fun k => (A.coeff k:ℂ)) := h
  refine ((hasQ_turn F (step_square hN hT) 1).smul _).ext
    (((hasQ_slide hF _).add (hasQ_slide hF _)).smul _) (fun n => ?_)
  by_cases hn : odd (n:R)
  · have ht : odd t := odd_add_even _ _ hu
    rw [pitches_odd h hN hT _ n hn, one_mul, hB _ (odd_inverse _ hn).1]
    rw [← add_mul, ← beta_times hn ht]
    unfold t
    ring
  · rw [pitches_even hA h hN hT _ n hn, even_coeff hA hN n hn]
    simp

end EffectiveBSD.Level.Dyadic

/-!
# The obstruction to 512 dividing a StrongAt level
-/

namespace EffectiveBSD.Level.Dyadic

open CongruenceSubgroup UpperHalfPlane
open OAI.NumberTheory.Transcendence.MixedTate.Modular
open OAI.NumberTheory.Transcendence.MixedTate.Elliptic
open OAI.NumberTheory.RankCircuits.XL.Classic
open scoped MatrixGroups ModularForm

variable {N T M : ℕ} {A : Atlas}

section Forms
variable [NeZero N] {F : CuspForm (Gamma0 N) 2}
    (hA : A.StrongAt N) (h : Score F (fun n => (A.coeff n : ℂ)))
    (hN : N = T*16) (hT : T = 32*M)

include hA h hN hT in
theorem normalized {u : R} {C : ℂ} (hu : odd u) (hB : B T F 2 = e (2*u))
    (hC : ∀ y : R, odd y → B T F y = C * e ((u+2*M)*y)) : C^2 = 1 := by
  let t := u+2*(M:R)
  have hi := congrArg (fun g : ℍ → ℂ => turn T g 1) (turn_one hA h hN hT hu hC)
  rw [turn_smul, turn_add (invAt F) hN, show (1:R)+1 = 2 by decide,
    turn_smul, turn_add_form] at hi
  have hl := (hasQ_turn F (step_square hN hT) 2).smul beta
  rw [hi] at hl
  have hr := ((hasQ_slide_turn F hN hT (t+2) 1).add
    (hasQ_slide_turn F hN hT (t-2) 1)).smul C
  have he := hl.unique hr one_pos 1
  simp only [Nat.cast_one, one_mul, mul_one] at he
  have hj (j : R) :
      e (j*(1+2*M*j)^3) * pitches T F (1+2*M*j) 1 = C * e (phase M t j) := by
    have ho : odd (1+2*(M:R)*j) := by rw [mul_assoc]; exact odd_one_add _
    change e _ * B T F _ = _
    rw [hC _ ho, phase, AddChar.map_add_eq_mul]
    unfold t
    ring
  have hs : e (phase M t (t+2)) + e (phase M t (t-2)) = beta * e (2*u) := by
    rw [pair_sum (normal_pair M u hu), beta, add_mul, ← AddChar.map_add_eq_mul,
      ← AddChar.map_add_eq_mul, add_comm (2:R), add_comm (-2:R), sub_eq_add_neg]
  change beta * B T F 2 = _ at he
  rw [hB, hj, hj, ← mul_add, hs, ← mul_assoc, ← sq] at he
  exact (mul_left_eq_self₀.mp he.symm).resolve_right (mul_ne_zero beta_ne (e_ne _))

include h hN hT in
theorem odd_impossible [QGalois] {C : ℂ} {t : R} (ht : odd t)
    (hC : ∀ y : R, odd y → B T F y = C * e (t*y)) (hc : C^2 = 1) : False := by
  obtain ⟨σ,hσ⟩ := primitive_automorphism (by decide : 0 < 16) primitive_e
    (by decide : Nat.Coprime 3 16)
  obtain ⟨v,hv⟩ := cyclo_exists σ N
  have hpow (j : R) : e j ^ N = 1 := by
    rw [e_pow, hN, Nat.cast_mul, show ((16:ℕ):R) = 0 by decide,
      mul_zero, zero_mul, AddChar.map_zero_eq_one]
  have h3 : (((v:ZMod N).val:ℕ):R) = 3 := by
    have h' := (hv _ (hpow 1)).symm.trans hσ
    rw [e_pow, e_pow, mul_one, mul_one] at h'
    exact e_injective h'
  have he := lower_conjugate h (step_square hN hT) σ v hv
  have hfix : σ C = C := by
    rcases sq_eq_one_iff.mp hc with h'|h' <;> simp [h']
  have hc' : C ≠ 0 := by
    intro h'
    simp [h'] at hc
  rw [← B_nat hN F 1, ← B_nat hN F (v:ZMod N).val, Nat.cast_one, h3,
    hC _ (by decide : odd 1), hC _ (by decide : odd 3), mul_one,
    map_mul, hfix, hv _ (hpow _), e_pow, h3,
    show (3:R)*(t*3) = 8*t+t by ring, odd_eight _ ht, AddChar.map_add_eq_mul,
    e_eight, neg_one_mul, mul_neg] at he
  have hz := sub_eq_zero.mpr he
  rw [sub_neg_eq_add, ← two_mul] at hz
  exact mul_ne_zero (by norm_num) (mul_ne_zero hc' (e_ne _)) hz

end Forms

theorem no_512 [QGalois] (hA : A.StrongAt N) : ¬ 512 ∣ N := by
  intro hd
  obtain ⟨M,hM⟩ := hd
  let T := 32*M
  let _ : NeZero N := ⟨hA.pos.ne'⟩
  obtain ⟨F,h,he⟩ := hA.cusp
  have hN : N = T*16 := by rw [hM]; unfold T; ring
  have hN' : N = 2*T*8 := by rw [hN]; ring
  have hB : IsPrimitiveRoot (B T F 2) 8 := by
    have hb := B_double hN F 1
    rw [Nat.cast_one, mul_one] at hb
    rw [hb]
    exact lower_primitive hA h he ⟨2,Nat.prime_two⟩ 2 hN'
      (show 8^2 ∣ 2*T from ⟨M, by unfold T; ring⟩)
  obtain ⟨u,hu,hB'⟩ := e_of_primitive hB
  obtain ⟨C,hC⟩ := odd_first hA h hN (show T = 32*M from rfl) hu hB'
  exact odd_impossible h hN (show T = 32*M from rfl) (odd_add_even _ _ hu) hC
    (normalized hA h hN rfl hu hB' hC)

end EffectiveBSD.Level.Dyadic
