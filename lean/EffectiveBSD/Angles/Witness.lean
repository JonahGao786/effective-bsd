/-
Copyright (c) 2026 MINGZE GAO. Released under the Apache 2.0 license.
-/
/-
Uniform recovery of the actual rational side lengths from an angle decision
algorithm. The certificate check has no rank or torsion input.
-/
import EffectiveBSD.Angles.Code

namespace EffectiveBSD.Angles

open RationalPoints QCode

abbrev Sides := QCode × QCode × QCode

def positiveQ (q : QCode) : Bool := decide (q.2.1 < q.1)

theorem prim_positiveQ : Primrec positiveQ :=
  (Primrec.nat_lt.comp (Primrec.fst.comp .snd) .fst).decide

theorem positiveQ_iff (q : QCode) : positiveQ q = true ↔ 0 < val q := by
  have h : 0 < (den q:ℚ) := by exact_mod_cast den_pos q
  rw [positiveQ, decide_eq_true_eq, val, lt_div_iff₀ h, zero_mul, sub_pos]
  norm_cast

def checkSides (x : Input) (p : Sides) : Bool :=
  let a := lit x.1
  let b := lit x.2.1
  let n := lit x.2.2
  let u := p.1
  let v := p.2.1
  let w := p.2.2
  positiveQ u && (positiveQ v && (positiveQ w &&
    (eqb (mul u v) (mul (add a b) n) &&
     eqb (mul w w) (sub (add (mul u u) (mul v v)) (mul (mul (lit 2) (sub b a)) n)))))

theorem prim_checkSides : Primrec₂ checkSides := by
  apply Primrec₂.mk
  have hlit : Primrec lit := Primrec.id.pair (.const (0,0))
  have ha : Primrec fun x : Input × Sides => lit x.1.1 := hlit.comp (Primrec.fst.comp .fst)
  have hb : Primrec fun x : Input × Sides => lit x.1.2.1 :=
    hlit.comp (Primrec.fst.comp (Primrec.snd.comp .fst))
  have hn : Primrec fun x : Input × Sides => lit x.1.2.2 :=
    hlit.comp (Primrec.snd.comp (Primrec.snd.comp .fst))
  have hu : Primrec fun x : Input × Sides => x.2.1 := Primrec.fst.comp .snd
  have hv : Primrec fun x : Input × Sides => x.2.2.1 := Primrec.fst.comp (Primrec.snd.comp .snd)
  have hw : Primrec fun x : Input × Sides => x.2.2.2 := Primrec.snd.comp (Primrec.snd.comp .snd)
  have hprod := prim_eqb.comp (prim_mul.comp hu hv) (prim_mul.comp (prim_add.comp ha hb) hn)
  have hlaw := prim_eqb.comp (prim_mul.comp hw hw)
    (prim_sub.comp (prim_add.comp (prim_mul.comp hu hu) (prim_mul.comp hv hv))
      (prim_mul.comp (prim_mul.comp (.const (lit 2)) (prim_sub.comp hb ha)) hn))
  exact Primrec.and.comp (prim_positiveQ.comp hu)
    (Primrec.and.comp (prim_positiveQ.comp hv)
      (Primrec.and.comp (prim_positiveQ.comp hw) (Primrec.and.comp hprod hlaw)))

theorem checkSides_iff (x : Input) (p : Sides) :
    checkSides x p = true ↔ Triangle x.1 x.2.1 x.2.2 (val p.1) (val p.2.1) (val p.2.2) := by
  simp [checkSides, positiveQ_iff]
  constructor
  · rintro ⟨hu,hv,hw,hp,hl⟩
    exact ⟨hu,hv,hw,hp,by simpa [sq] using hl⟩
  · intro h
    exact ⟨h.hu,h.hv,h.hw,h.product,by simpa [sq] using h.law⟩

def decodeSides (i : ℕ) : Sides :=
  (Encodable.decode i : Option Sides).getD (lit 0, lit 0, lit 0)

theorem prim_decodeSides : Primrec decodeSides :=
  Primrec.option_getD.comp Primrec.decode (.const _)

theorem decodeSides_encode (p : Sides) :
    decodeSides (Encodable.encode p) = p := by
  simp only [decodeSides, Encodable.encodek, Option.getD_some]

def Decides (f : Input → Bool) : Prop :=
  ∀ x, f x = true ↔ Congruent x.1 x.2.1 x.2.2

def searchRow (f : Input → Bool) (x : Input) (i : ℕ) : Bool :=
  cond (f x) (checkSides x (decodeSides i)) true

variable {f : Input → Bool}

theorem has_witness (hf : Decides f) (x : Input) : ∃ i, searchRow f x i = true := by
  cases h : f x with
  | false => exact ⟨0,by simp [searchRow,h]⟩
  | true =>
    obtain ⟨_,_,_,u,v,w,ht⟩ := (hf x).mp h
    refine ⟨Encodable.encode ((ofRat u,ofRat v,ofRat w) : Sides), ?_⟩
    rw [searchRow,h,Bool.cond_true,decodeSides_encode,checkSides_iff]
    simpa only [val_ofRat] using ht


/-- Return no data on a negative instance and actual rational sides on a positive one. -/
def witness (hf : Decides f) (x : Input) : Option Sides :=
  cond (f x) (some (decodeSides (Nat.find (has_witness hf x)))) none

theorem computable_witness (hf : Decides f) (hc : Computable f) :
    Computable (witness hf) := by
  have hp : Computable₂ (searchRow f) :=
    Computable.cond (hc.comp .fst)
      (prim_checkSides.to_comp.comp .fst (prim_decodeSides.to_comp.comp .snd)) (.const true)
  have hs : Computable (fun x => Nat.find (has_witness hf x)) :=
    Computable.find (P := fun x i => searchRow f x i = true)
      (ComputablePred.computable_iff.mpr ⟨fun x => searchRow f x.1 x.2,hp,rfl⟩) (has_witness hf)
  exact hc.cond (Computable.option_some.comp (prim_decodeSides.to_comp.comp hs)) (.const none)

theorem witness_iff (hf : Decides f) (x : Input) :
    (witness hf x).isSome = true ↔ Congruent x.1 x.2.1 x.2.2 := by
  rw [← hf x]
  unfold witness
  cases f x <;> rfl

private theorem row_spec (x : Input) (i : ℕ) {p : Sides} (ht : searchRow f x i = true)
    (hp : cond (f x) (some (decodeSides i)) none = some p) :
    Triangle x.1 x.2.1 x.2.2 (val p.1) (val p.2.1) (val p.2.2) := by
  cases h : f x with
  | false => simp [h] at hp
  | true =>
    simp only [searchRow,h,Bool.cond_true] at ht
    simp only [h,Bool.cond_true,Option.some.injEq] at hp
    apply (checkSides_iff x p).mp
    rw [← hp]
    exact ht

theorem witness_spec (hf : Decides f) (x : Input) {p : Sides} (hp : witness hf x = some p) :
    Triangle x.1 x.2.1 x.2.2 (val p.1) (val p.2.1) (val p.2.2) :=
  row_spec (f := f) x (Nat.find (has_witness hf x)) (Nat.find_spec (has_witness hf x)) hp

end EffectiveBSD.Angles
