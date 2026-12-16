module
public import P.DiophantineApplications.CrossRatioHeights.MvPolynomialNumberFieldCondition
public import Mathlib.Computability.Partrec

@[expose] public section

namespace Arithmetic.PreperiodicPoints.ExplicitInequalitiesImpl

def ComputableRangeCondition_2 : Prop := ∀ B : ℕ → ℕ → ℕ, Computable₂ B → Computable₂ (rangeInProof_13 B)

end Arithmetic.PreperiodicPoints.ExplicitInequalitiesImpl
