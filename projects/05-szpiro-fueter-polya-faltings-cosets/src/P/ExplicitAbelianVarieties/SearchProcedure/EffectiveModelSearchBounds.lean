import P.ExplicitAbelianVarieties.SearchProcedure.FoundationsLemmas
import P.ExplicitAbelianVarieties.SearchProcedure.ExplicitConstantsForm2
import P.ExplicitAbelianVarieties.SearchProcedure.AbelianVariety

open ExplicitBounds ExplicitBounds.NatRecIntEquivNatTheory ExplicitBounds.ThetaFunctions
open CategoryTheory AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj NumberField
    Height Module
  Matrix IsDedekindDomain ExplicitAbelianVarieties AckCondition AbelianVarietyEnumeration

def AbelianVarietyEncoding.factorialRange_3 (e : ℕ → ℕ) (C : ℕ → ℕ → ℕ) (b n : ℕ) : ℕ :=
  (b + 1) * AckCondition.rangeFactorialFactorial b n (towerConstFactorial b n (factorialRange e C b))

namespace AbelianSetting

open AbelianVarietyEncoding (factorialRange_3)

def CMFieldPropertiesRangeSumCondition : Prop := AbelianVarietyFactsAndExamples ∧ ∀ e C, (IsWeightedHomogeneousLogHeightTheory.MvPolynomialCardCondition_3 e C → CharZeroIntermediateFieldCondition_2 (rangeSum e C) ∧
  TorsionImpl (torsionBoundImpl e C) ∧ CountImpl (factorialRange_3 e C) ∧ GroundBasisCondition (fun T => explicitConstantsForm_4 T e C) Exists ∧
    GroundBasisCondition (fun T δ => explicitConstantsForm_3 T δ e C) ExistsUnique) ∧ (GroundBasisCondition (fun T => explicitConstantsForm_4 T e C) fun _ =>
      True) ∧
    (Computable e → Computable₂ C →
      Computable (rangeSum e C) ∧ Computable₂ (torsionBoundImpl e C) ∧
        Computable₂ (factorialRange_3 e C))

end AbelianSetting
