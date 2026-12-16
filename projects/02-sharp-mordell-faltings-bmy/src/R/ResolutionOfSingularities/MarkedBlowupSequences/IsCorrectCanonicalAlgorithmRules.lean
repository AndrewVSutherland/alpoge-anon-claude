import Mathlib
import R.ResolutionOfSingularities.MarkedBlowupSequences.StrictNormalCrossingsRestrictToClopen
import R.ResolutionOfSingularities.MarkedBlowupSequences.DimensionRecursion
import R.ResolutionOfSingularities.MarkedBlowupSequences.DivisorReductionHypotheses
import R.ResolutionOfSingularities.MarkedBlowupSequences.CanonicalDivisorReduction
import R.ResolutionOfSingularities.MarkedBlowupSequences.CanonicalPrincipalization
import R.ResolutionOfSingularities.MonomialPrincipalization.GeometryHypotheses
import R.ResolutionOfSingularities.MonomialPrincipalization.IsMaxOrderReductionGtCanonical
import R.ResolutionOfSingularities.MonomialPrincipalization.MaxOrderReduction
import R.ResolutionOfSingularities.OrderReduction.IsOrderReductionOrderFamilyOfStrictTransformIsBlowup
import R.ResolutionOfSingularities.MonomialPrincipalization.IsoInvariance
import R.ResolutionOfSingularities.MarkedBlowupSequences.MarkedSequenceOfBlowups

universe u

open CategoryTheory AlgebraicGeometry

namespace FunctorialResolution

theorem canonicalAlgorithmRulesReduces
    (hres : StrictTransformIsBlowupOfClosedSubscheme.{u})
    (hdivImpl : DivisorReduction.DivisorReductionHypotheses hres)
    (hG : PrincipalizationGeometryHypotheses.{u}) :
    (canonicalAlgorithmRules hres).ReducesInductivelyOnDimension where
  divisorSpec := isBoundaryDivisorReduction_divisorFamily_canonicalAlgorithmRules hres hdivImpl
  divisorShift := isBoundaryPositionInvariant_divisorFamily_canonicalAlgorithmRules hres hdivImpl
  maxOrderSpec := fun n A L hspec =>
    MaxOrderReduction.isMaxOrderReduction_canonicalAlgorithmRules hG hres n A L hspec
  orderSpec := CompMemFilterConsTheory.isOrderReduction_orderFamily_of_strictTransformIsBlowup hres

theorem isCorrect_canonicalAlgorithmRules
    (hres : StrictTransformIsBlowupOfClosedSubscheme.{u}) :
    (canonicalAlgorithmRules hres).ReducesInductivelyOnDimension :=
  canonicalAlgorithmRulesReduces hres
    (divisorReductionDivisorReduction hres)
    principalizationGeometryHypotheses.{u}

end FunctorialResolution
