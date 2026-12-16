import Statements.RationalDistanceSetsGeneralPositionVariant
import P.DiophantineApplications.CurveDerivativeSizes.DegreeBound

namespace RationalDistanceSetsGeneralPositionVariantProof

theorem jump_agree : @RationalDistanceSetsGeneralPositionVariant.jump = @Arithmetic.V.EffectiveForm.jump := rfl

theorem IsRationalDistanceSet_agree :
    @RationalDistanceSetsGeneralPositionVariant.IsRationalDistanceSet = @Corollaries.IsRationalDistanceSet := rfl

theorem RationalDistanceGeneralPosition_agree : @RationalDistanceSetsGeneralPositionVariant.RationalDistanceGeneralPosition = @Corollaries.IsSquareCosphericalTheory.RationalDistanceGeneralPosition := rfl

theorem degreeBound_agree : @RationalDistanceSetsGeneralPositionVariant.degreeBound = @Arithmetic.CurveBounds.degreeBound := rfl

theorem theoremProved : RationalDistanceSetsGeneralPositionVariant.Statement := by
  unfold RationalDistanceSetsGeneralPositionVariant.Statement
  rw [RationalDistanceGeneralPosition_agree, degreeBound_agree]
  exact Arithmetic.CurveBounds.rationalDistance_generalPosition

end RationalDistanceSetsGeneralPositionVariantProof
