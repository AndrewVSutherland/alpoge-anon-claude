import Statements.RationalDistanceSetsNearLineOrCircleVariant
import P.DiophantineApplications.CurveDerivativeSizes.DegreeBound

namespace RationalDistanceSetsNearLineOrCircleVariantProof

theorem jump_agree : @RationalDistanceSetsNearLineOrCircleVariant.jump = @Arithmetic.V.EffectiveForm.jump := rfl

theorem IsRationalDistanceSet_agree :
    @RationalDistanceSetsNearLineOrCircleVariant.IsRationalDistanceSet = @Corollaries.IsRationalDistanceSet := rfl

theorem RationalDistanceNearLineOrCircle_agree : @RationalDistanceSetsNearLineOrCircleVariant.RationalDistanceNearLineOrCircle = @Corollaries.IsSquareCosphericalTheory.RationalDistanceNearLineOrCircle := rfl

theorem degreeBound_agree : @RationalDistanceSetsNearLineOrCircleVariant.degreeBound = @Arithmetic.CurveBounds.degreeBound := rfl

theorem theoremProved : RationalDistanceSetsNearLineOrCircleVariant.Statement := by
  unfold RationalDistanceSetsNearLineOrCircleVariant.Statement
  rw [RationalDistanceNearLineOrCircle_agree, degreeBound_agree]
  exact Arithmetic.CurveBounds.rationalDistance_nearLineOrCircle

end RationalDistanceSetsNearLineOrCircleVariantProof
