module
public import P.FaltingsHeightBounds.SmoothPlaceValuations.ArithmeticAbelianHeightsCondition

@[expose] public section

noncomputable section
namespace Arithmetic.AbelianHeights.SmoothPlaces.TopFormModelCoeffCondition
open NumberField Neron Dual

def TopFormModelSubalgebraCondition : Prop := DualDualConeConditionFreeRingData → NumberFieldCondition_15 fun L K _ _ _ _ _ _ _ _ ψ => ∀ (g : ℕ) (m : TopFormModel L K g)
  (O : Subalgebra (𝓞 L) K), ValuationSubringRegularOnCondition (ψ m.coeff) (fun j => ψ (m.coord j)) → IsSmoothPlace L O →
    (∀ c : L, algebraMap L K c ∈ O) → RegularOn L (O : Set K) (m.algebraMapCoeff L K)

end Arithmetic.AbelianHeights.SmoothPlaces.TopFormModelCoeffCondition
