module
public import P.EffectiveHeightBounds.LinearRecurrences.ComputableCondition

@[expose] public section

noncomputable section
namespace Arithmetic.Roth.Subspace
open NumberField

def PositivityThresholdWith (N : ℕ → ℕ → ℕ) : Prop :=
  ∀ (k H : ℕ) (a : Fin k → ℤ) (u : ℕ → ℤ), IsSimpleRecurrence k H a u →
    (∀ᶠ m in Filter.atTop, 0 ≤ u m) → ∀ m, N k H ≤ m → 0 ≤ u m

def PositivityFiniteWith (N : ℕ → ℕ → ℕ) : Prop :=
  ∀ (k H : ℕ) (a : Fin k → ℤ) (u : ℕ → ℤ), IsSimpleRecurrence k H a u →
    (∀ m ≤ N k H, 0 ≤ u m) → ∀ m, 0 ≤ u m

def LiftPositivityCondition (A : ℕ → ℕ → ℕ → ℕ → ℕ) (C : ℕ → ℕ → ℕ) : Prop :=
  ComputableCondition_9 A → ComputableCondition_8 C →
    PositivityThresholdWith (rangeFactorial_5 A C) ∧ PositivityFiniteWith (rangeFactorial_3 A C)

def ComputablePositivityThresholdWith : Prop :=
  ComputableComputableCondition_5 → ∀ C : ℕ × ℕ → ℕ, Computable C → ComputableCondition_8 (fun n d => C (n, d)) →
    ∃ N N' : ℕ → ℕ → ℕ, Computable₂ N ∧ Computable₂ N' ∧ PositivityThresholdWith N ∧
      PositivityFiniteWith N'

end Arithmetic.Roth.Subspace
