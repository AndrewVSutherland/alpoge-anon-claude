import P.PointedCurveHeights.MarkedCurveCells.HcommFractionRing
import P.PointedCurveHeights.MarkedCurveCells.CoreHrange
import P.PointedCurveHeights.MarkedCurveCells.CoreIsUnit
import P.PointedCurveHeights.MarkedCurveCells.CoreLinear
import P.PointedCurveHeights.MarkedCurveCells.CoreCell
import P.PointedCurveHeights.MarkedCurveCells.CoreBGt
import P.PointedCurveHeights.MarkedCurveCells.HtableHgood
import P.PointedCurveHeights.MarkedCurveCells.AlgebraMapInjective
import P.PointedCurveHeights.MarkedCurveCells.CoreBGt2
import P.PointedCurveHeights.MarkedCurveCells.CoreTable
import P.PointedCurveHeights.MarkedCurveCells.AlgebraicClosureLt
import P.PointedCurveHeights.MarkedCurveCells.CoreCells
import P.PointedCurveHeights.MarkedCurveCells.CoreHcoverAdm
import P.PointedCurveHeights.MarkedCurveCells.ValueIdentityHp
import P.PointedCurveHeights.MarkedCurveCells.CoreValues
import P.PointedCurveHeights.MarkedCurveCells.CoreCell2
import P.PointedCurveHeights.PointedCurveCells.HeightTransfer
import P.PointedCurveHeights.MarkedCurveCells.RangeIccCard
import P.PointedCurveHeights.MarkedCurveCells.InferIn
import P.PointedCurveHeights.MarkedCurveCells.HsurjMvPolynomial

namespace Arithmetic.MilnorWood.MarkedCurves.ProofTable

theorem filterInProof_2 : BirationalData where
  freeRingFilterCondition := valueIdentityHp
  tableInProof_4 := algebraMapInjective_3
  linear := algebraicClosureLt
  tableInProof := coreCells
  tableInProof_5 := coreIsUnit
  tableInProof_2 := coreInProof_80
  tableInProof_15 := hsurjMvPolynomial_2
  transfer := heightTransfer_3
  tableInProof_8 := coreValues
  tableInProof_7 := coreHrange
  tableInProof_9 := coreLinear
  existsMvPolynomialAeval_3 := rangeIccCard
  table := coreCell_2
  tableInProof_10 := coreTable
  tableInProof_16 := coreCell
  tableInProof_13 := coreHcoverAdm
  tableInProof_3 := htableHgood
  tableInProof_6 := coreBGt
  tableInProof_14 := coreBGt_2
  tableInProof_12 := inferIn

end Arithmetic.MilnorWood.MarkedCurves.ProofTable
