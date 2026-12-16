import Statements.RationalDistanceSetsLineOrCircle
import P.DiophantineApplications.CurveAndDistanceBounds.UniformBounds

namespace RationalDistanceSetsLineOrCircleProof

theorem IsRationalDistanceSet_agree :
    @RationalDistanceSetsLineOrCircle.IsRationalDistanceSet = @Corollaries.IsRationalDistanceSet := rfl

theorem RationalDistanceLineOrCircle_agree : @RationalDistanceSetsLineOrCircle.RationalDistanceLineOrCircle = @Corollaries.RationalDistanceSets.RationalDistanceLineOrCircle := rfl

theorem theoremProved : RationalDistanceSetsLineOrCircle.Statement :=
  (congrFun RationalDistanceLineOrCircle_agree (ack 12 5)).mpr Arithmetic.CurveAndDistanceBounds.rationalDistance_lineOrCircle

end RationalDistanceSetsLineOrCircleProof
