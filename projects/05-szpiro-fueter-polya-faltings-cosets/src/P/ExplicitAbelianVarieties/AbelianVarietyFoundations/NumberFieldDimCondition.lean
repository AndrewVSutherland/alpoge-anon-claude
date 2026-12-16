import Mathlib.NumberTheory.NumberField.Discriminant.Defs
import P.ExplicitAbelianVarieties.AbelianVarietyFoundations.SpecPrimeSpectrum
import P.ExplicitAbelianVarieties.AbelianVarietyFoundations.PrimrecGtPow

open ExplicitBounds.DimCondition
namespace ExplicitAbelianVarieties

open NumberField in
def NumberFieldDimCondition_5 (b n : ℕ) (P : ∀ {g}, AddSubgroup (Fin g → ℂ) → Prop) : Prop :=
  ∀ (K : intermediateFieldInProof_5) [NumberField K] (A : OverSpecGrpData K) (σ : K →+* ℂ) (U : _)
    (t : Fin (topologicalKrullDimUnbotD A) → _) (u : _ →+ AdditiveOverSpecCarrier A σ),
    Module.finrank ℚ K ≤ b → topologicalKrullDimUnbotD A ≤ b → Module.finrank ℚ K ≤ n ∧ (discr K).natAbs ≤ n →
    (∀ (w : heightOneSpectrum_2 K) (E : CharZeroIsAlgClosedCondition_7 w), n < E.p → RangePointsCondition A w) →
      IntermediateFieldOpensSurjSpecData (U := U) t u → P u.ker

end ExplicitAbelianVarieties
