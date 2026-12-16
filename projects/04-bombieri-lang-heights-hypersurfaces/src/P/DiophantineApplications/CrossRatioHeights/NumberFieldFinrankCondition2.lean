module
public import P.DiophantineApplications.CrossRatioHeights.Choice

@[expose] public section

noncomputable section

namespace Arithmetic.PreperiodicPoints

open NumberField Height IsDedekindDomain Real Module MvPolynomial

def NumberFieldFinrankCondition : Prop :=
  (∀ δ, 2 ≤ δ → ∀ d, ∃ B : ℕ, ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = d →
    ∀ f : MvPolynomialIsHomogeneousAlgebraic_2 F δ, f.SubMatrixLowRelEqCases → f.ProjectivizationLiftCondition B) → NumberFieldFinrankCondition_242

end Arithmetic.PreperiodicPoints
