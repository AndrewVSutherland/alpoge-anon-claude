import P.PointedCurveHeights.DiscFormComparison.CellsHCring
import P.PointedCurveHeights.DiscFormComparison.LocalSubringOfPrime
import P.PointedCurveHeights.DiscFormComparison.SubalgebraHopen
import P.PointedCurveHeights.DiscFormComparison.MemBallZeroIffHs
import P.PointedCurveHeights.DiscFormComparison.Arithmetic
import P.PointedCurveHeights.DiscFormComparison.ProjectiveVarietiesMap
import P.PointedCurveHeights.PointedCurveNormalForms.FramePre
import P.PointedCurveHeights.DiscFormComparison.HahnSeriesCoeff
import P.PointedCurveHeights.DiscFormComparison.AvoidsCenters
import P.PointedCurveHeights.DiscFormComparison.HdiscHclear
import P.PointedCurveHeights.DiscFormComparison.PullConvergent
import P.PointedCurveHeights.DiscFormComparison.OfIdAlgebraMap
import P.PointedCurveHeights.DiscFormComparison.InfinitePlaceMult
import P.PointedCurveHeights.DiscFormComparison.HrFinrank
import P.PointedCurveHeights.DiscFormComparison.HdiscHspan

namespace Arithmetic.MilnorWood.MarkedCurves.ValuationSubringSubfieldDerivation

theorem filterInProof_2 : BirationalData where
  convergentInProof_3 := hahnSeriesCoeff
  clear := avoidsCenters
  convergentInProof_2 := hdiscHclear
  convergentInProof_5 := pullConvergent_2
  convergentInProof := ofIdAlgebraMap
  convergentInProof_4 := infinitePlaceMult_10
  convergentInProof_6 := hrInProof
  convergentInProof_7 := hdiscHspan

theorem factorialConditionMonicCondition : ArithmeticGeneratorsCondition_9 ∧ ArithmeticGeneratorsCondition_4 :=
  filterInProof_2.top GenusImpl.NormalForms.framePre (DiscFormComparison.cellsHCring GenusImpl.NormalForms.framePre) DiscFormComparison.localSubringOfPrime DiscFormComparison.subalgebraHopen
    DiscFormComparison.memBallZeroIffHs DiscFormComparison.arithmeticInProof_97 DiscFormComparison.projectiveVarietiesMap

end Arithmetic.MilnorWood.MarkedCurves.ValuationSubringSubfieldDerivation
