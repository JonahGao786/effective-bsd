/-
Copyright (c) 2026 MINGZE GAO. Released under the Apache 2.0 license.
-/
import EffectiveBSD.GoodEuler.CorrectionCost

/-! A decidable sufficient condition for semistable reduction at all primes. -/

namespace EffectiveBSD.GoodEuler

open RationalPoints ZCode

namespace ZModel

def c₄ (c : ZModel) : ZCode := sub (mul (b₂ c) (b₂ c)) (mul (lit 24) (b₄ c))

@[simp] theorem val_c₄ (c : ZModel) : val (c₄ c) = (integerCurve c).c₄ := by
  simp [c₄, WeierstrassCurve.c₄, pow_two]

theorem prim_c₄ : Primrec c₄ :=
  prim_sub.comp (prim_mul.comp prim_b₂ prim_b₂) (prim_mul.comp (.const _) prim_b₄)

end ZModel

def rawSemistable (m : Model) : Bool :=
  (omittedList m).foldr (fun p b => !divides p (ZModel.c₄ (integralize m)) && b) true

theorem prim_rawSemistable : Primrec rawSemistable := by
  have hm : Primrec₂ fun (m : Model) (z : ℕ × Bool) =>
      !divides z.1 (ZModel.c₄ (integralize m)) && z.2 :=
    Primrec₂.mk (Primrec.and.comp (Primrec.not.comp
      (prim_divides.comp (Primrec.fst.comp .snd)
        (ZModel.prim_c₄.comp (prim_integralize.comp .fst)))) (Primrec.snd.comp .snd))
  refine (Primrec.list_foldr prim_omittedList (.const true) hm).of_eq ?_
  intro m
  unfold rawSemistable
  dsimp only

private theorem semi_fold (m : Model) (l : List ℕ) :
    l.foldr (fun p b => !divides p (ZModel.c₄ (integralize m)) && b) true = true ↔
      ∀ p ∈ l, ¬ (p : ℤ) ∣ (integerCurve (integralize m)).c₄ := by
  induction l with
  | nil => simp
  | cons p l ih => simp [ih, ← Bool.not_eq_true, divides_iff]

theorem rawSemistable_iff (m : Model) [(curve m).IsElliptic] :
    rawSemistable m = true ↔ ∀ p : ℕ, p.Prime → p ∣ rawSize m →
      ¬ (p : ℤ) ∣ (integerCurve (integralize m)).c₄ := by
  simp only [rawSemistable, semi_fold, mem_omittedList, excluded_iff_dvd_rawSize,
    and_imp]

end EffectiveBSD.GoodEuler
