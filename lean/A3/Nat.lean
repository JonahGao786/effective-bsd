/-
Copyright (c) 2026 MINGZE GAO. Released under the Apache 2.0 license.
-/
/-
Natural arithmetic and uniform minimization for rational approximations.
-/
import Mathlib.Computability.Partrec
import Mathlib.Data.Nat.Factorial.Basic

namespace EffectiveBSD.A3

variable {α β : Type} [Primcodable α] [Primcodable β] {f g : α → ℕ}

theorem nadd (hf : Computable f) (hg : Computable g) : Computable (fun x => f x + g x) :=
  Primrec.nat_add.to_comp.comp hf hg

theorem nsub (hf : Computable f) (hg : Computable g) : Computable (fun x => f x - g x) :=
  Primrec.nat_sub.to_comp.comp hf hg

theorem nmul (hf : Computable f) (hg : Computable g) : Computable (fun x => f x * g x) :=
  Primrec.nat_mul.to_comp.comp hf hg

theorem ndiv (hf : Computable f) (hg : Computable g) : Computable (fun x => f x / g x) :=
  Primrec.nat_div.to_comp.comp hf hg

theorem nmod (hf : Computable f) (hg : Computable g) : Computable (fun x => f x % g x) :=
  Primrec.nat_mod.to_comp.comp hf hg

theorem npow (hf : Computable f) (hg : Computable g) : Computable (fun x => f x ^ g x) := by
  have h : Primrec₂ (fun m n : ℕ => m ^ n) := Primrec₂.unpaired'.1 Nat.Primrec.pow
  exact h.to_comp.comp hf hg

theorem nle (hf : Computable f) (hg : Computable g) :
    Computable (fun x => decide (f x ≤ g x)) :=
  Primrec.nat_le.decide.to_comp.comp hf hg

theorem nlt (hf : Computable f) (hg : Computable g) :
    Computable (fun x => decide (f x < g x)) :=
  Primrec.nat_lt.decide.to_comp.comp hf hg

theorem neqNat (hf : Computable f) (hg : Computable g) :
    Computable (fun x => decide (f x = g x)) :=
  Primrec.eq.decide.to_comp.comp hf hg

theorem nite {p : α → Prop} [DecidablePred p] {u v : α → β}
    (hp : Computable (fun x => decide (p x))) (hu : Computable u) (hv : Computable v) :
    Computable (fun x => if p x then u x else v x) := by
  refine (Computable.cond hp hu hv).of_eq ?_
  intro x
  by_cases h : p x <;> simp [h]

theorem nfac (hf : Computable f) : Computable (fun x => (f x).factorial) := by
  have hrec : Computable₂ (fun (_ : α) (q : ℕ × ℕ) => (q.1 + 1) * q.2) :=
    nmul (nadd (Computable.fst.comp .snd) (.const 1)) (Computable.snd.comp .snd)
  refine (Computable.nat_rec hf (.const 1) hrec).of_eq (fun x => ?_)
  induction f x with
  | zero => rfl
  | succ n ih => simp only [Nat.factorial_succ, ih]

/-- A total computable selector when each row has a successful stage. -/
theorem select_bool {p : α → ℕ → Bool} (hp : Computable₂ p)
    (h : ∀ x, ∃ n, p x n = true) :
    ∃ t : α → ℕ, Computable t ∧ ∀ x, p x (t x) = true := by
  let s : α → ℕ → Option ℕ := fun x n => cond (p x n) (some n) none
  have hs : Computable₂ s :=
    Computable.cond hp (Computable.option_some.comp .snd) (.const none)
  have hd : ∀ x, (Nat.rfindOpt (s x)).Dom := by
    intro x
    obtain ⟨n, hn⟩ := h x
    exact Nat.rfindOpt_dom.mpr ⟨n, n, by simp [s, hn]⟩
  refine ⟨fun x => (Nat.rfindOpt (s x)).get (hd x),
    (Partrec.rfindOpt hs).of_eq_tot (fun x => ⟨hd x, rfl⟩), fun x => ?_⟩
  obtain ⟨i, hi⟩ := Nat.rfindOpt_spec (f := s x)
    (a := (Nat.rfindOpt (s x)).get (hd x)) ⟨hd x, rfl⟩
  cases he : p x i with
  | false => simp [s, he] at hi
  | true =>
    have hEq : i = (Nat.rfindOpt (s x)).get (hd x) := by simpa [s, he] using hi
    rw [hEq] at he
    exact he

end EffectiveBSD.A3
