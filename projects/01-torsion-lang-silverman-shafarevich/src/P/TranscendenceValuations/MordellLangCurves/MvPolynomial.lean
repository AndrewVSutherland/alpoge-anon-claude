import P.TranscendenceValuations.MordellLangCurves.Curves

namespace ValuationHeightToolkit
open FunctionFieldHeights

def FullImpl : Prop := ∀ (N d : ℕ) (f : MvPolynomialIsHomogeneousAlgebraic N d), 2 ≤ d → ∀ x : Fin (N + 1) → AlgebraicClosureCarrier, x ≠ 0 →
  ∀ W : Set (MvPolynomial (Fin (N + 1)) AlgebraicClosureCarrier), IsHomogeneousCondition_6 W → IsHomogeneousCondition_5 (f.evalInProof_9 x W)

end ValuationHeightToolkit
