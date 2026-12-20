/-
Copyright (c) 2026 MINGZE GAO. Released under the Apache 2.0 license.
-/
/-
The finite part of the character uses only a table on two residues modulo
four and a product of Legendre symbols over the odd squarefree denominator.
-/
import A3.Approx
import A1.FourierThree
import A1.Twist

open ZInQ.Contrib.HeckeFE ZInQ.Contrib.HeckeAll

namespace EffectiveBSD.A3

theorem prim_dvd : PrimrecRel (fun p n : ℕ => p ∣ n) :=
  (Primrec.eq.comp (Primrec.nat_mod.comp Primrec.snd Primrec.fst) (Primrec.const 0)).of_eq
    (fun _ => Nat.dvd_iff_mod_eq_zero.symm)

theorem prim_prime : PrimrecPred Nat.Prime := by
  have hr : PrimrecRel (fun m p : ℕ => ¬m ∣ p ∨ m = 1) :=
    PrimrecPred.or (PrimrecRel.not prim_dvd) (Primrec.eq.comp .fst (.const 1))
  refine ((Primrec.nat_le.comp (.const 2) Primrec.id).and
    (hr.forall_lt.comp .id .id)).of_eq ?_
  intro p
  rw [Nat.prime_def_lt]
  simp only [imp_iff_not_or, id_eq]

def residueSquare (a p : ℕ) : Prop := ∃ x < p, (x * x) % p = a % p

instance (a p : ℕ) : Decidable (residueSquare a p) := by unfold residueSquare; infer_instance

theorem prim_residueSquare : PrimrecRel residueSquare := by
  have hr : PrimrecRel (fun (x : ℕ) (q : ℕ × ℕ) => x * x % q.2 = q.1 % q.2) :=
    Primrec.eq.comp
      (Primrec.nat_mod.comp (Primrec.nat_mul.comp .fst .fst) (Primrec.snd.comp .snd))
      (Primrec.nat_mod.comp (Primrec.fst.comp .snd) (Primrec.snd.comp .snd))
  exact (hr.exists_mem_list.comp (Primrec.list_range.comp Primrec.snd) Primrec.id).of_eq
    (fun q => by simp [residueSquare])

theorem residueSquare_iff {p : ℕ} [Fact p.Prime] (a : ℕ) :
    residueSquare a p ↔ IsSquare (a : ZMod p) := by
  constructor
  · rintro ⟨x, _, hx⟩
    refine ⟨(x : ZMod p), ?_⟩
    rw [← Nat.cast_mul]
    exact (ZMod.natCast_eq_natCast_iff' _ _ _).mpr hx.symm
  · rintro ⟨x, hx⟩
    refine ⟨x.val, x.val_lt, (ZMod.natCast_eq_natCast_iff' _ _ _).mp ?_⟩
    rw [Nat.cast_mul, ZMod.natCast_zmod_val, hx]

def symbolStep (a p : ℕ) : CQ :=
  if p ∣ a then CQ.ofNat 0
  else if residueSquare a p then CQ.ofNat 1 else CQ.neg (CQ.ofNat 1)

theorem comp_symbolStep : Computable₂ symbolStep :=
  (Primrec.ite (prim_dvd.comp Primrec.snd Primrec.fst) (.const (CQ.ofNat 0))
    (Primrec.ite prim_residueSquare (.const (CQ.ofNat 1))
      (.const (CQ.neg (CQ.ofNat 1))))).to_comp

theorem val_symbolStep (a p : ℕ) [Fact p.Prime] :
    CQ.val (symbolStep a p) = (jacobiSym a p : ℂ) := by
  rw [← jacobiSym.legendreSym.to_jacobiSym, symbolStep]
  by_cases h0 : p ∣ a
  · have h : legendreSym p a = 0 := (legendreSym.eq_zero_iff _ _).mpr
      (by simpa using (ZMod.natCast_eq_zero_iff a p).mpr h0)
    simp [h0, h]
  have hne : (a : ZMod p) ≠ 0 := mt (ZMod.natCast_eq_zero_iff _ _).mp h0
  by_cases hs : residueSquare a p
  · have h : legendreSym p a = 1 := (legendreSym.eq_one_iff' p hne).mpr
      ((residueSquare_iff _).mp hs)
    simp [h0, hs, h]
  · have h : legendreSym p a = -1 := (legendreSym.eq_neg_one_iff' p).mpr
      (mt (residueSquare_iff _).mpr hs)
    simp [h0, hs, h]

def symbolFactor (x : (ℕ × ℕ) × ℕ) : CQ :=
  if Nat.Prime x.2 ∧ x.2 ∣ x.1.2 then symbolStep x.1.1 x.2 else CQ.ofNat 1

theorem prim_symbolPred :
    PrimrecPred (fun x : (ℕ × ℕ) × ℕ => Nat.Prime x.2 ∧ x.2 ∣ x.1.2) :=
  (prim_prime.comp .snd).and (prim_dvd.comp .snd (Primrec.snd.comp .fst))

theorem comp_symbolFactor : Computable symbolFactor :=
  nite (p := fun x : (ℕ × ℕ) × ℕ => Nat.Prime x.2 ∧ x.2 ∣ x.1.2)
    prim_symbolPred.decide.to_comp (comp_symbolStep.comp (Computable.fst.comp .fst) .snd)
    (.const (CQ.ofNat 1))

def symbolCodePair (x : ℕ × ℕ) : CQ :=
  CQ.fold CQ.mul (CQ.ofNat 1) (fun p => symbolFactor (x,p)) (x.2 + 1)

theorem comp_symbolCodePair : Computable symbolCodePair :=
  CQ.comp_fold (f := symbolFactor) (n := fun x : ℕ × ℕ => x.2+1)
    (init := CQ.ofNat 1) CQ.comp_mul comp_symbolFactor (nadd .snd (.const 1))

def symbolCode (a b : ℕ) := symbolCodePair (a,b)

theorem comp_symbolCode : Computable₂ symbolCode := comp_symbolCodePair.to₂

theorem val_symbolCode (a : ℕ) {b : ℕ} (hb : Squarefree b) :
    CQ.val (symbolCode a b) = (jacobiSym a b : ℂ) := by
  have hset : (Finset.range (b+1)).filter (fun p => Nat.Prime p ∧ p ∣ b) = b.primeFactors := by
    ext p
    rw [Finset.mem_filter, Finset.mem_range, Nat.mem_primeFactors_of_ne_zero hb.ne_zero]
    exact ⟨fun h => h.2, fun hp => ⟨Nat.lt_succ_of_le (Nat.le_of_dvd
      (Nat.pos_of_ne_zero hb.ne_zero) hp.2), hp⟩⟩
  rw [symbolCode, symbolCodePair, CQ.val_prod, jacobiSym_factorization _ hb.ne_zero, Finsupp.prod,
    Nat.support_factorization, Int.cast_prod, ← hset, Finset.prod_filter]
  refine Finset.prod_congr rfl (fun p _ => ?_)
  unfold symbolFactor
  split_ifs with hp
  · have : Fact p.Prime := ⟨hp.1⟩
    rw [val_symbolStep, Nat.factorization_eq_one_of_squarefree hb hp.1 hp.2, pow_one]
  · simp

def unitCode (t : ZMod 4 × ZMod 4) : CQ :=
  if t = (1,0) ∨ t = (3,2) then CQ.ofNat 1
  else if t = (3,0) ∨ t = (1,2) then CQ.neg (CQ.ofNat 1)
  else if t = (0,3) ∨ t = (2,1) then CQ.imag
  else if t = (0,1) ∨ t = (2,3) then CQ.neg CQ.imag
  else CQ.ofNat 0

theorem val_unitCode (t : ZMod 4 × ZMod 4) : CQ.val (unitCode t) = unitOf t := by
  unfold unitCode unitOf
  split_ifs <;> simp

def evenCode (t : ZMod 4 × ZMod 4) : CQ :=
  if (t.1.val ^ 2 + t.2.val ^ 2) % 8 = 5 then CQ.neg (unitCode t) else unitCode t

theorem val_evenCode (t : ZMod 4 × ZMod 4) : CQ.val (evenCode t) = evenUnitOf t := by
  unfold evenCode evenUnitOf evenUnitG
  split_ifs <;> simp [val_unitCode, unitOf_eq_unitG]

def indexFour (n : ℕ) : Fin 4 := ⟨n % 4, by omega⟩

theorem comp_indexFour : Computable indexFour :=
  (Primrec.fin_val_iff.mp (Primrec.nat_mod.comp Primrec.id (Primrec.const 4))).to_comp

variable {α : Type} [Primcodable α]

theorem approx_table (T : ZMod 4 × ZMod 4 → CQ) {i j : α → ℕ}
    (hi : Computable i) (hj : Computable j) :
    Approx (fun x => CQ.val (T ((i x : ZMod 4), (j x : ZMod 4)))) := by
  let G := fun q : Fin 4 × Fin 4 => T (((q.1 : ℕ) : ZMod 4), ((q.2 : ℕ) : ZMod 4))
  refine (Approx.of_code ((Primrec.dom_finite G).to_comp.comp
    ((comp_indexFour.comp hi).pair (comp_indexFour.comp hj)))).of_eq ?_
  intro x
  simp [G, indexFour, ZMod.natCast_mod]

end EffectiveBSD.A3
