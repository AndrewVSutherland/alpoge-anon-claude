import P.PointedCurveHeights.ExplicitDiscriminantFamilies.PowEqOne
import P.PointedCurveHeights.ExplicitDiscriminantFamilies.FinsuppMembershipMonic
import P.PointedCurveHeights.ExplicitDiscriminantFamilies.MaxLog
import P.PointedCurveHeights.ExplicitDiscriminantFamilies.BGtDiscr
import P.PointedCurveHeights.ExplicitDiscriminantFamilies.IsNonarchimedeanFinitePlace
import P.PointedCurveHeights.ExplicitDiscriminantFamilies.LogPowUnboundedOfOneLt
import P.PointedCurveHeights.ExplicitDiscriminantFamilies.LeOfMulLeMulLeft
import P.PointedCurveHeights.ExplicitDiscriminantFamilies.HBOneLePow
import P.PointedCurveHeights.ExplicitDiscriminantFamilies.HrootsIoi
import P.PointedCurveHeights.ExplicitDiscriminantFamilies.SqSqrtHsize
import P.PointedCurveHeights.ExplicitDiscriminantFamilies.LeAddLeft
import P.PointedCurveHeights.ExplicitDiscriminantFamilies.DiscrHeight
import P.PointedCurveHeights.ExplicitDiscriminantFamilies.IsAlgClosedExistsPowNatEq
import P.PointedCurveHeights.ExplicitDiscriminantFamilies.Hdisc

namespace Arithmetic.MilnorWood.CosSinDistCondition

theorem filterInProof_2 : BirationalData where
  rootSetInProof_4 := isAlgClosedExistsPowNatEq_4
  ioiCondition_2 := hBOneLePow
  arithmeticCondition_141 := leAddLeft
  rootSetInProof_3 := sqSqrtHsize
  arithmeticCondition_87 := finsuppMembershipMonic
  arithmeticCondition_144 := isNonarchimedeanFinitePlace
  arithmeticCondition_80 := maxLog_4
  arithmeticCondition_137 := bGtDiscr
  rootSetInProof_2 := discrHeight
  arithmeticCondition_98 := logPowUnboundedOfOneLt
  rootSetInProof_5 := hrootsIoi
  arithmeticCondition_60 := leOfMulLeMulLeft
  arithmeticCondition_113 := hdiscInProof

end Arithmetic.MilnorWood.CosSinDistCondition
