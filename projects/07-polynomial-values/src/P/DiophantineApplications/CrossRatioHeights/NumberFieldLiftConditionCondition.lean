module
public import P.DiophantineApplications.CrossRatioHeights.Choice

@[expose] public section

noncomputable section

namespace Arithmetic.PreperiodicPoints

open NumberField Height IsDedekindDomain Real Module MvPolynomial

def NumberFieldLiftConditionCondition : Prop :=
  ∀ δ : ℕ, 2 ≤ δ → ∃ C : ℝ, ∀ j : ℕ, 1 ≤ j → ∀ (F : Type) [Field F] [NumberField F] (f : MvPolynomialIsHomogeneousAlgebraic_2 F δ)
    (x : Fin (δ ^ j) → Fin 2 → F), FormCondition x → (∀ i, f.LiftCondition_2 (x i)) →
      heightOneSpectrumValuation_5 x ≤ C * ((δ ^ j : ℕ) : ℝ) * j * f.size

end Arithmetic.PreperiodicPoints
