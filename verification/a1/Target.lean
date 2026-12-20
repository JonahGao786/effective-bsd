import Init

/- An independently written, closed proposition using only core Lean. -/
def A1Expected : Prop :=
  ∀ {n : Nat}, n % 8 = 5 ∨ n % 8 = 6 ∨ n % 8 = 7 →
    ∃ a b c : Rat, 0 < a ∧ 0 < b ∧ 0 < c ∧
      a ^ 2 + b ^ 2 = c ^ 2 ∧ a * b = 2 * (n : Rat)
