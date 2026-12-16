import P.MilnorWoodMethod.BoundedCocycles.Filter
import P.MilnorWoodMethod.NormalCrossingCharts.BGtLoc
import P.MilnorWoodMethod.RotationNumberBounds.HcontContinuous
import P.MilnorWoodMethod.RotationNumberBounds.BGtMeromorphicAt
import P.MilnorWoodMethod.RotationNumberBounds.TraceBound
import P.MilnorWoodMethod.RotationNumberBounds.BGtHconn
import P.MilnorWoodMethod.RotationNumberBounds.HgaugeHconn
import P.MilnorWoodMethod.RotationNumberBounds.BGtShrink
import P.MilnorWoodMethod.RotationNumberBounds.BGtHlength
import P.MilnorWoodMethod.RotationNumberBounds.BGtFrame
import P.MilnorWoodMethod.RotationNumberBounds.BGtHmaps
import P.MilnorWoodMethod.RotationNumberBounds.PreSurj
import P.MilnorWoodMethod.RotationNumberBounds.HconvHdisc
import P.MilnorWoodMethod.RotationNumberBounds.ContinuousIffContinuousAtIsOpen
import P.MilnorWoodMethod.RotationNumberBounds.HsurjSurj
import P.MilnorWoodMethod.RotationNumberBounds.BGtAnalyticAt
import P.MilnorWoodMethod.RotationNumberBounds.MeromorphicAtMapNhdsSubtypeVal
import P.MilnorWoodMethod.RotationNumberBounds.HballMetric
import P.MilnorWoodMethod.RotationNumberBounds.LogBoundSpace
import P.MilnorWoodMethod.RotationNumberBounds.BGtCommon

namespace Arithmetic.MilnorWood.CoeffCondition

theorem filterInProof_2 : BirationalData where
  logBound_18 := hcontContinuous_4
  orderInProof := bGtMeromorphicAt
  orderInProof_16 := traceBound_5
  orderInProof_25 := bGtHconn_3
  orderInProof_13 := hgaugeHconn
  orderInProof_28 := bGtShrink_2
  orderCondition := bGtHlength
  orderInProof_20 := bGtFrame_2
  orderInProof_27 := bGtHmaps
  orderInProof_18 := preSurj
  nestedInProof_9 := hconvHdisc
  nestedInProof_8 := continuousIffContinuousAtIsOpen
  orderInProof_6 := hsurjSurj
  orderInProof_5 := bGtAnalyticAt
  orderInProof_12 := bGt_6
  orderInProof_10 := hballMetric_4
  orderInProof_21 := logBoundSpace
  orderInProof_29 := bGtCommon_2

theorem factorialConditionMonicCondition (bGt : ModelCondition) : LevelBoundValuationIdentityOrderData :=
  orderNormFinrank bGt Order.filterInProof_2 (CoversAndRothBounds.bGtHconn bGt) (CoversAndRothBounds.bGtMean bGt
    (CoversAndRothBounds.connectedMvPolynomial bGt.locInProof_2.subalgebraBall bGt.sliceInProof_3 CoversAndRothBounds.memClosureIffNhdsNotNonemptyIffEq)) filterInProof_2

end Arithmetic.MilnorWood.CoeffCondition
