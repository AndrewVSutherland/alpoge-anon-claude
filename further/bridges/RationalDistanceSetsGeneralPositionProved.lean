import Statements.RationalDistanceSetsGeneralPosition
import P.DiophantineApplications.CurveAndDistanceBounds.UniformBounds

namespace RationalDistanceSetsGeneralPositionProof

theorem IsRationalDistanceSet_agree :
    @RationalDistanceSetsGeneralPosition.IsRationalDistanceSet = @Corollaries.IsRationalDistanceSet := rfl

theorem RationalDistanceGeneralPosition_agree : @RationalDistanceSetsGeneralPosition.RationalDistanceGeneralPosition = @Corollaries.IsSquareCosphericalTheory.RationalDistanceGeneralPosition := rfl

theorem theoremProved : RationalDistanceSetsGeneralPosition.Statement :=
  (congrFun RationalDistanceGeneralPosition_agree (ack 12 5)).mpr Arithmetic.CurveAndDistanceBounds.rationalDistance_generalPosition

end RationalDistanceSetsGeneralPositionProof
