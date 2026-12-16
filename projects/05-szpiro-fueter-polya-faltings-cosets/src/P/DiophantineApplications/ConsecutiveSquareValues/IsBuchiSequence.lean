module
public import P.DiophantineApplications.ConsecutiveSquareValues.CorollariesCondition

@[expose] public section

namespace Corollaries

def IsBuchiSequence (M : ℕ) (x : ℤ) (u : ℕ → ℤ) : Prop :=
  (∀ i < M, IsSquare (u i)) ∧ u 1 - u 0 = 2 * x + 1 ∧
    ∀ i : ℕ, i + 2 < M → u (i + 2) - 2 * u (i + 1) + u i = 2

def CorollariesCondition_512 : Prop :=
  ∃ M₀ : ℕ, ∀ M : ℕ, M₀ ≤ M → ∀ x y : ℤ, y = x ^ 2 ↔ ∃ u : ℕ → ℤ, IsBuchiSequence M x u ∧ u 0 = y

def CorollariesCondition_617 : Prop := CorollariesCondition_39 → CorollariesCondition_512

def CorollariesCondition_509 : Prop :=
  ∃ M : ℕ, ∀ x y z : ℤ, x * y = z ↔ ∃ u v w : ℕ → ℤ, IsBuchiSequence M (x + y) u ∧
    IsBuchiSequence M x v ∧ IsBuchiSequence M y w ∧ u 0 = v 0 + w 0 + 2 * z

def CorollariesCondition_676 : Prop := CorollariesCondition_39 → CorollariesCondition_509

def CorollariesCondition_521 : Prop := CorollariesCondition_512 → CorollariesCondition_509

end Corollaries
