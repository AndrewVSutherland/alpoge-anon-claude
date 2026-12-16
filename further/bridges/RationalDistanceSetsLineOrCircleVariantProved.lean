import Statements.RationalDistanceSetsLineOrCircleVariant
import P.DiophantineApplications.CurveDerivativeSizes.DegreeBound

namespace RationalDistanceSetsLineOrCircleVariantProof

theorem jump_agree : @RationalDistanceSetsLineOrCircleVariant.jump = @Arithmetic.V.EffectiveForm.jump := rfl

theorem IsRationalDistanceSet_agree :
    @RationalDistanceSetsLineOrCircleVariant.IsRationalDistanceSet = @Corollaries.IsRationalDistanceSet := rfl

theorem RationalDistanceLineOrCircle_agree : @RationalDistanceSetsLineOrCircleVariant.RationalDistanceLineOrCircle = @Corollaries.RationalDistanceSets.RationalDistanceLineOrCircle := rfl

theorem degreeBound_agree : @RationalDistanceSetsLineOrCircleVariant.degreeBound = @Arithmetic.CurveBounds.degreeBound := rfl

theorem theoremProved : RationalDistanceSetsLineOrCircleVariant.Statement := by
  unfold RationalDistanceSetsLineOrCircleVariant.Statement
  rw [RationalDistanceLineOrCircle_agree, degreeBound_agree]
  exact Arithmetic.CurveBounds.rationalDistance_lineOrCircle

end RationalDistanceSetsLineOrCircleVariantProof
