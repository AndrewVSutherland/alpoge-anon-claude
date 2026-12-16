module

public import Mathlib.NumberTheory.LSeries.DirichletContinuation

@[expose] public section

namespace ZeroFreeHalfPlane

def NeZeroDirichletCharacterCondition_2 : Prop :=
  ∀ (N : ℕ) [NeZero N] (χ : DirichletCharacter ℂ N) (s : ℂ), 1 / 2 < s.re → (χ ≠ 1 ∨ s ≠ 1) →
    χ.LFunction s ≠ 0

def NeZeroDirichletCharacterCondition : Prop :=
  ∀ (N : ℕ) [NeZero N] (χ : DirichletCharacter ℂ N) (s : ℂ), 0 < s.re → s.re < 1 →
    χ.LFunction s = 0 → s.re = 1 / 2

end ZeroFreeHalfPlane
