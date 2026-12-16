import P.PointedCurveHeights.PointedCurveNormalForms.FramePre
import P.PointedCurveHeights.PointedCurveCells.HsCard
import P.PointedCurveHeights.PointedCurveCells.RootIffStrictValuation
import P.PointedCurveHeights.PointedCurveCells.AtTopHrange
import P.PointedCurveHeights.PointedCurveCells.CellsHrange
import P.PointedCurveHeights.PointedCurveCells.MvPolynomialFIdentity
import P.PointedCurveHeights.PointedCurveCells.HCGenus
import P.PointedCurveHeights.PointedCurveCells.RingSeminormMapOne
import P.PointedCurveHeights.PointedCurveCells.ArithmeticGenus2
import P.PointedCurveHeights.PointedCurveCells.IdealMvPolynomial
import P.PointedCurveHeights.PointedCurveCells.ArithmeticGenus
import P.PointedCurveHeights.PointedCurveCells.HWposCoeffCondition
import P.PointedCurveHeights.PointedCurveCells.HzeroHcard
import P.PointedCurveHeights.PointedCurveCells.HcellHrest
import P.PointedCurveHeights.PointedCurveCells.RangeIccCard
import P.PointedCurveHeights.PointedCurveCells.IdealMvPolynomial2
import P.PointedCurveHeights.PointedCurveCells.CoeffConditionMatrix

namespace Arithmetic.MilnorWood.GenusImpl.PointedCurveCells

theorem filterInProof_2 : BirationalData where
  cellsInProof_7 := ringSeminormMapOne
  searchInProof_2 := hsCard_2
  atTopInProof_3 := mvPolynomialFIdentity
  cellsInProof_19 := arithmeticGenus_3
  cellsInProof_17 := arithmeticGenus_4
  zero := coeffConditionMatrix
  towerConstantsLamIdentity := hzeroHcard
  trunc := hcellHrest
  cellsInProof_9 := idealMvPolynomial_32
  cellsInProof_10 := hWposCoeffCondition
  cellsInProof_8 := hCGenus
  cellsInProof_11 := rootIffStrictValuation
  cellsInProof_21 := idealMvPolynomial_31
  cellsInProof_23 := atTopHrange
  cellsInProof_24 := cellsHrange
  existsMvPolynomialAeval_3 := rangeIccCard

theorem existsMvPolynomialAeval_3 : PrimeCharPCondition_20 := filterInProof_2.top NormalForms.framePre.rootIff NormalForms.framePre

end Arithmetic.MilnorWood.GenusImpl.PointedCurveCells
