/-
Copyright (c) 2026 MINGZE GAO. Released under the Apache 2.0 license.
-/
import EffectiveBSD.RationalPoints.PointArithmetic
import Mathlib.Data.Finset.Card

/-!
# Torsion discovery by pruning a finite list

Each pass removes points whose doubles are missing. A surviving point has
a long enough doubling orbit in the original list to force a repetition.
This keeps every group operation on the original bounded-size codes.
-/

namespace EffectiveBSD.RationalPoints.Torsion

section Lists

variable {α β : Type} [Primcodable α] [Primcodable β]
  {f : α → List β} {g : α → β → Bool}

theorem prim_any (hf : Primrec f) (hg : Primrec₂ g) :
    Primrec (fun a => (f a).any (g a)) := by
  have hs : Primrec₂ (fun (a : α) (z : β × Bool) => g a z.1 || z.2) :=
    Primrec₂.mk (Primrec.or.comp (hg.comp .fst (Primrec.fst.comp .snd)) (Primrec.snd.comp .snd))
  refine (Primrec.list_foldr hf (.const false) hs).of_eq ?_
  intro a
  induction f a <;> simp [*]

theorem prim_filter (hf : Primrec f) (hg : Primrec₂ g) :
    Primrec (fun a => (f a).filter (g a)) := by
  have hs : Primrec₂ (fun (a : α) (x : β) => bif g a x then some x else none) :=
    Primrec₂.mk (Primrec.cond (hg.comp .fst .snd) (Primrec.option_some.comp .snd) (.const none))
  refine (Primrec.listFilterMap hf hs).of_eq ?_
  intro a
  induction f a with
  | nil => rfl
  | cons b l ih =>
    simp only [Bool.cond_eq_ite] at ih ⊢
    cases h : g a b <;> simp [h, ih]

end Lists

def covers (m : Model) (l : List PCode) (P : Points m) : Prop :=
  ∃ p ∈ l, Represents m p P

def sound (m : Model) (l : List PCode) : Prop :=
  ∀ p ∈ l, Represents m p (readPoint m p)

def prune (m : Model) (l : List PCode) : List PCode :=
  l.filter fun p => l.any (eqCode (addCode m (p,p)))

theorem prim_prune : Primrec₂ prune := by
  apply Primrec₂.mk
  have hd : Primrec (fun z : (Model × List PCode) × PCode => addCode z.1.1 (z.2,z.2)) :=
    prim_addCode.comp (Primrec.fst.comp .fst) (Primrec.snd.pair .snd)
  have hp : Primrec₂ (fun (z : Model × List PCode) p =>
      z.2.any (eqCode (addCode z.1 (p,p)))) :=
    Primrec₂.mk (prim_any (Primrec.snd.comp .fst)
      (Primrec₂.mk (prim_eqCode.comp (hd.comp .fst) .snd)))
  exact prim_filter .snd hp

theorem sound.prune {m : Model} {l : List PCode} (hs : sound m l) :
    sound m (prune m l) := by
  intro p hp
  exact hs p (List.mem_filter.mp hp).1

theorem covers_prune {m : Model} {l : List PCode} (hs : sound m l) (P : Points m) :
    covers m (prune m l) P ↔ covers m l P ∧ covers m l ((2 : ℕ) • P) := by
  rw [two_nsmul]
  constructor
  · rintro ⟨p,hp,h⟩
    obtain ⟨hpl,ht⟩ := List.mem_filter.mp hp
    obtain ⟨q,hq,he⟩ := List.any_eq_true.mp ht
    refine ⟨⟨p,hpl,h⟩,q,hq,?_⟩
    have he' := (eqCode_iff (h.add h) (hs q hq)).mp he
    rw [he']
    exact hs q hq
  · rintro ⟨⟨p,hp,h⟩,q,hq,h'⟩
    exact ⟨p, List.mem_filter.mpr ⟨hp,
      List.any_eq_true.mpr ⟨q,hq,(eqCode_iff (h.add h) h').mpr rfl⟩⟩, h⟩

def rounds (z : Model × List PCode) : ℕ → List PCode
  | 0 => z.2
  | n+1 => prune z.1 (rounds z n)

theorem prim_rounds : Primrec₂ rounds := by
  have hs : Primrec₂ fun (z : Model × List PCode) (t : ℕ × List PCode) =>
      prune z.1 t.2 :=
    Primrec₂.mk (prim_prune.comp (Primrec.fst.comp .fst) (Primrec.snd.comp .snd))
  refine (Primrec.nat_rec .snd hs).of_eq ?_
  intro z n
  induction n with
  | zero => rfl
  | succ n ih => exact congrArg (prune z.1) ih

theorem sound.rounds {m : Model} {l : List PCode} (hs : sound m l) (n : ℕ) :
    sound m (rounds (m,l) n) := by
  induction n with
  | zero => exact hs
  | succ n ih => exact ih.prune

theorem covers_rounds {m : Model} {l : List PCode} (hs : sound m l) (n : ℕ) (P : Points m) :
    covers m (rounds (m,l) n) P ↔ ∀ i ≤ n, covers m l (((2 : ℕ)^i) • P) := by
  induction n generalizing P with
  | zero => simp [rounds]
  | succ n ih =>
    rw [rounds, covers_prune (hs.rounds n), ih, ih]
    constructor
    · rintro ⟨h,h'⟩ (_ | i) hi
      · exact h 0 (Nat.zero_le _)
      · rw [pow_succ, mul_nsmul']
        exact h' i (Nat.le_of_succ_le_succ hi)
    · intro h
      refine ⟨fun i hi => h i (Nat.le_succ_of_le hi), ?_⟩
      intro i hi
      rw [← mul_nsmul', ← pow_succ]
      exact h _ (Nat.succ_le_succ hi)

private theorem collision {m : Model} {P : Points m} {i j : ℕ}
    (hij : i < j) (h : ((2 : ℕ)^i) • P = ((2 : ℕ)^j) • P) :
    ∃ n : ℕ, 0 < n ∧ n • P = 0 := by
  have hlt : (2 : ℕ)^i < 2^j := Nat.pow_lt_pow_right (by decide) hij
  refine ⟨2^j - 2^i, Nat.sub_pos_of_lt hlt, ?_⟩
  rw [sub_nsmul P hlt.le, h, add_neg_cancel]

theorem survivors_torsion {m : Model} {l : List PCode} (hs : sound m l) {P : Points m}
    (h : covers m (rounds (m,l) l.length) P) :
    ∃ n : ℕ, 0 < n ∧ n • P = 0 := by
  classical
  let f : ℕ → Points m := fun i => ((2 : ℕ)^i) • P
  let t := (l.map (readPoint m)).toFinset
  have hc : t.card < (Finset.range (l.length+1)).card := by
    rw [Finset.card_range]
    exact Nat.lt_succ_of_le ((List.toFinset_card_le _).trans_eq (List.length_map _))
  have hf (i : ℕ) (hi : i ∈ Finset.range (l.length+1)) : f i ∈ t := by
    obtain ⟨p,hp,hr⟩ := (covers_rounds hs _ P).mp h i
      (Nat.le_of_lt_succ (Finset.mem_range.mp hi))
    exact List.mem_toFinset.mpr (List.mem_map.mpr ⟨p,hp,hr.read⟩)
  obtain ⟨i,_,j,_,hne,he⟩ := Finset.exists_ne_map_eq_of_card_lt_of_maps_to (f := f) hc (fun i hi => hf i hi)
  rcases lt_or_gt_of_ne hne with hij | hij
  · exact collision hij he
  · exact collision hij he.symm

def insertFresh (p : PCode) (l : List PCode) : List PCode :=
  bif l.any (eqCode p) then l else p :: l

def unique (l : List PCode) : List PCode := l.foldr insertFresh []

theorem prim_insertFresh : Primrec₂ insertFresh :=
  Primrec₂.mk (Primrec.cond
    (prim_any .snd (Primrec₂.mk (prim_eqCode.comp (Primrec.fst.comp .fst) .snd)))
    .snd (Primrec.list_cons.comp .fst .snd))

theorem prim_unique : Primrec unique :=
  Primrec.list_foldr (h := fun (_ : List PCode) (z : PCode × List PCode) => insertFresh z.1 z.2)
    .id (.const []) (Primrec₂.mk
    (prim_insertFresh.comp (Primrec.fst.comp .snd) (Primrec.snd.comp .snd)))

theorem unique_subset {l : List PCode} : unique l ⊆ l := by
  induction l with
  | nil => exact fun _ h => h
  | cons p l ih =>
    change insertFresh p (unique l) ⊆ p :: l
    cases h : (unique l).any (eqCode p) with
    | true =>
      rw [insertFresh,h,Bool.cond_true]
      exact fun _ hp => List.mem_cons_of_mem _ (ih hp)
    | false =>
      rw [insertFresh,h,Bool.cond_false]
      exact List.cons_subset_cons _ ih

theorem sound.unique {m : Model} {l : List PCode} (hs : sound m l) :
    sound m (unique l) := fun p hp => hs p (unique_subset hp)

theorem covers_iff_mem {m : Model} {l : List PCode} (hs : sound m l) (P : Points m) :
    covers m l P ↔ P ∈ l.map (readPoint m) := by
  rw [List.mem_map]
  constructor
  · rintro ⟨p,hp,h⟩
    exact ⟨p,hp,h.read⟩
  · rintro ⟨p,hp,rfl⟩
    exact ⟨p,hp,hs p hp⟩

theorem any_eqCode_iff {m : Model} {p : PCode} {l : List PCode}
    (hp : Represents m p (readPoint m p)) (hs : sound m l) :
    l.any (eqCode p) = true ↔ readPoint m p ∈ l.map (readPoint m) := by
  rw [List.any_eq_true,List.mem_map]
  exact ⟨fun ⟨q,hq,he⟩ => ⟨q,hq,((eqCode_iff hp (hs q hq)).mp he).symm⟩,
    fun ⟨q,hq,he⟩ => ⟨q,hq,(eqCode_iff hp (hs q hq)).mpr he.symm⟩⟩

theorem unique_spec {m : Model} {l : List PCode} (hs : sound m l) :
    ((unique l).map (readPoint m)).Nodup ∧
      ∀ P : Points m, P ∈ (unique l).map (readPoint m) ↔ P ∈ l.map (readPoint m) := by
  induction l with
  | nil => exact ⟨List.nodup_nil, fun _ => Iff.rfl⟩
  | cons p l ih =>
    have hl : sound m l := fun q hq => hs q (List.mem_cons_of_mem _ hq)
    have hp := hs p List.mem_cons_self
    obtain ⟨hn,he⟩ := ih hl
    have hmem := any_eqCode_iff hp hl.unique
    have hu : unique (p::l) = insertFresh p (unique l) := rfl
    rw [hu, insertFresh]
    cases h : (unique l).any (eqCode p) with
    | true =>
      rw [Bool.cond_true]
      refine ⟨hn, fun P => ?_⟩
      rw [List.map_cons,List.mem_cons,← he]
      exact ⟨Or.inr, fun h' => h'.elim (fun e => e ▸ hmem.mp h) id⟩
    | false =>
      rw [Bool.cond_false,List.map_cons,List.nodup_cons,List.map_cons]
      have hnmem : readPoint m p ∉ (unique l).map (readPoint m) :=
        fun hp' => Bool.eq_false_iff.mp h (hmem.mpr hp')
      exact ⟨⟨hnmem,hn⟩,fun P => by rw [List.mem_cons,List.mem_cons,he]⟩

theorem covers_unique {m : Model} {l : List PCode} (hs : sound m l) (P : Points m) :
    covers m (unique l) P ↔ covers m l P := by
  rw [covers_iff_mem hs.unique,covers_iff_mem hs]
  exact (unique_spec hs).2 P

end EffectiveBSD.RationalPoints.Torsion
