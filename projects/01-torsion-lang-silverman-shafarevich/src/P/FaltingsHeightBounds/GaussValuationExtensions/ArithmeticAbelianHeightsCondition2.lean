module
public import P.FaltingsHeightBounds.GaussValuationExtensions.IntermediateFieldAlgebraicClosure
public import P.FaltingsHeightBounds.GaussValuationExtensions.ArithmeticAbelianHeightsCondition

@[expose] public section

noncomputable section
namespace Arithmetic.AbelianHeights.Dual
open Neron

def TopFormModelRegularCondition_2 : Prop := NumberFieldCondition_15 fun L K _ _ _ _ _ _ _ _ ψ => ∀ (g : ℕ) (m : TopFormModel L K g), m.Regular →
  ValuationSubringRegularOnCondition (ψ m.coeff) (fun j => ψ (m.coord j)) → m.eReal ≠ ⊥

def ArithmeticAbelianHeightsCondition_354 : Prop := CharZeroMatrixCondition → CharZeroAlgebraMapCondition → TopFormModelCoordCondition → NumberFieldCondition_8 → IntermediateFieldFiniteDimensional_4 → TopFormModelRegularCondition_2

def ArithmeticAbelianHeightsCondition_326 : Prop := TopFormModelCoordCondition → RelIndexCondition_2 → ContinuousSurjectiveCondition → NumberFieldAbelianVarietyCondition → MatrixDerivationCondition → TopFormModelRegularCondition_2 → NumberFieldTopFormModelCondition_5 →
  ∀ R C C', IntermediateFieldNumberField R C → ERealFinrankCondition C' → IntermediateFieldAlgebraicClosure_14

end Arithmetic.AbelianHeights.Dual
