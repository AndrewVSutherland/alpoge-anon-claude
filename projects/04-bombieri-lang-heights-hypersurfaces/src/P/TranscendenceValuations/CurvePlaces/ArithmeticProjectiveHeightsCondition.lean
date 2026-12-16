import P.TranscendenceValuations.CurvePlaces.PointsUniformCondition
import P.TranscendenceValuations.CurvePlaces.LevelWith

set_option autoImplicit false
namespace UniformPoints.Y
def ArithmeticProjectiveHeightsCondition : Prop := IsTranscendenceBasisAtTopTheory.GeneralTypeAdjoinCondition → Arithmetic.ProjectiveHeights.Level → StdSubgroupCondition
end UniformPoints.Y
