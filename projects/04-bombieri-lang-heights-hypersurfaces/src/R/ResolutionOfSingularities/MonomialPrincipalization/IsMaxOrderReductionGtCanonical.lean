import Mathlib
import R.ResolutionOfSingularities.MarkedBlowupSequences.StrictNormalCrossingsRestrictToClopen
import R.ResolutionOfSingularities.MarkedBlowupSequences.OrderReductionProperties
import R.ResolutionOfSingularities.MarkedBlowupSequences.DimensionRecursion
import R.ResolutionOfSingularities.MarkedBlowupSequences.CanonicalPrincipalization
import R.ResolutionOfSingularities.MonomialPrincipalization.GeometryHypotheses
import R.ResolutionOfSingularities.MonomialPrincipalization.MonomialCenterHypotheses
import R.ResolutionOfSingularities.MonomialPrincipalization.IsMaxOrderReductionCanonicalAlgorithmRules
import R.ResolutionOfSingularities.MonomialPrincipalization.OrderReductionHypotheses
import R.ResolutionOfSingularities.MonomialPrincipalization.StrictTransformAndMonomialCaseHypotheses
import R.ResolutionOfSingularities.MonomialPrincipalization.StrictTransformComponents
import R.ResolutionOfSingularities.MonomialPrincipalization.TransformedBoundaryComponents
import R.ResolutionOfSingularities.MarkedBlowupSequences.MarkedSequenceOfBlowups

universe u

open CategoryTheory AlgebraicGeometry

noncomputable section

namespace FunctorialResolution

theorem MonomialStrictTransformComponents.monomialStrictTransformComponents : MonomialStrictTransformComponents.SectionsConesFramesSeparatesData.{u} where
  transformed_components := intersectionComponents_transformedBoundary_of_isBlowupAlongIdealSheaf
  strictTransform_components := exists_eq_closure_of_isIrreducibleComponentOf_strictTransform

theorem principalizationGeometryHypotheses : PrincipalizationGeometryHypotheses.{u} :=
  geometricHypotheses_of_orderReductionHypotheses
    (OrderReductionHypotheses_3.of_strictTransformHypotheses
      (StrictTransformCase.strictTransformHypotheses_of_residualHypotheses
        (MonomialStrictTransformComponents.strictTransformHypotheses_of_transformedComponents
          MonomialStrictTransformComponents.monomialStrictTransformComponents)))

theorem isMaxOrderReductionGtCanonical_2
    (hres : StrictTransformIsBlowupOfClosedSubscheme.{u})
    (n : ℕ) (A B : PrincipalizationAssignment.{u})
    (hspec : IsOrderReduction (fun d => d ≤ n) A B) :
    IsMaxOrderReduction (fun d => d ≤ n) ((canonicalAlgorithmRules hres).maxOrderFamily A) A :=
  MonomialStrictTransformComponents.isMaxOrderReduction_canonicalAlgorithmRules
    MonomialStrictTransformComponents.monomialStrictTransformComponents hres n A B hspec

end FunctorialResolution

end
