import Mathlib

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3

/-! The abc conjecture in its classical form: for every ε > 0 there is a constant K such that
c ≤ K · rad(abc)^(1+ε) for all positive coprime integers a and b with a + b = c. The constant is not specified.
Proved in the source as `coprimeLeRadical` (project 15, in `Main.lean`). -/

namespace AbcConjecture

open UniqueFactorizationMonoid

def Statement : Prop :=
    ∀ ε : ℝ, 0 < ε → ∃ K : ℝ, ∀ a b c : ℕ, 0 < a → 0 < b → a + b = c → Nat.Coprime a b →
      (c : ℝ) ≤ K * (radical (a * b * c) : ℕ) ^ (1 + ε)

end AbcConjecture
