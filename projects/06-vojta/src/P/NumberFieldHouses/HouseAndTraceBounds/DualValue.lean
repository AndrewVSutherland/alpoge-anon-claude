import P.NumberFieldHouses.HouseAndTraceBounds.CodeDenominatorFiniteCodeData
import P.NumberFieldHouses.HouseAndTraceBounds.FinrankFinrankPos3
import P.NumberFieldHouses.HouseAndTraceBounds.ValueNonnegFinrank
import P.NumberFieldHouses.HouseAndTraceBounds.ArithmeticAllDegreesForm4
import P.NumberFieldHouses.HouseAndTraceBounds.FinrankFinrankPos
import P.NumberFieldHouses.HouseAndTraceBounds.ArithmeticAllDegreesForm2
import P.NumberFieldHouses.HouseAndTraceBounds.HouseKey
import P.NumberFieldHouses.HouseAndTraceBounds.House
import P.NumberFieldHouses.HouseAndTraceBounds.FinrankFinrankPos2
import P.NumberFieldHouses.HouseAndTraceBounds.MvPolynomial2
import P.NumberFieldHouses.HouseAndTraceBounds.ArithmeticAllDegreesForm6
import P.NumberFieldHouses.HouseAndTraceBounds.HsizeFinrankBound
import P.NumberFieldHouses.HouseAndTraceBounds.SingleHkMatrixCast
import P.NumberFieldHouses.HouseAndTraceBounds.IndicatorIdentityFinrank
import P.NumberFieldHouses.HouseAndTraceBounds.ExpHP
import P.NumberFieldHouses.HouseAndTraceBounds.PowersetHouse
import P.NumberFieldHouses.HouseAndTraceBounds.HbFrame
import P.NumberFieldHouses.HouseAndTraceBounds.LiftFinsupp
import P.NumberFieldHouses.HouseAndTraceBounds.HdiffPos
import P.NumberFieldHouses.HouseAndTraceBounds.BasisFinrankTraceIdentity
import P.NumberFieldHouses.HouseAndTraceBounds.ArithmeticAllDegreesForm7
import P.NumberFieldHouses.HouseAndTraceBounds.MvPolynomial
import P.NumberFieldHouses.HouseAndTraceBounds.EqZeroOrPosAbsurd
import P.NumberFieldHouses.HouseAndTraceBounds.ArithmeticAllDegreesForm5
import P.NumberFieldHouses.HouseAndTraceBounds.HsurjMvPolynomial
import P.NumberFieldHouses.HouseAndTraceBounds.HsurjHdiff
import P.NumberFieldHouses.HouseAndTraceBounds.SizeLog
import P.NumberFieldHouses.HouseAndTraceBounds.EqZeroOrPosAbsurd2
import P.NumberFieldHouses.HouseAndTraceBounds.ArithmeticAllDegreesForm3
import P.NumberFieldHouses.HouseAndTraceBounds.ArithmeticAllDegreesForm8
import P.NumberFieldHouses.HouseAndTraceBounds.ArithmeticAllDegreesForm12
import P.NumberFieldHouses.HouseAndTraceBounds.MvPolynomialSubIff
import P.NumberFieldHouses.HouseAndTraceBounds.ArithmeticAllDegreesForm10
import P.NumberFieldHouses.HouseAndTraceBounds.EqZeroOrPosLow
import P.NumberFieldHouses.HouseAndTraceBounds.HleadMonomialCondition
import P.NumberFieldHouses.HouseAndTraceBounds.ArithmeticAllDegreesForm11
import P.NumberFieldHouses.HouseAndTraceBounds.ArithmeticAllDegreesForm9
import P.NumberFieldHouses.HouseAndTraceBounds.HcondHlift
import P.NumberFieldHouses.HouseAndTraceBounds.HIToSquareBlockProp
import P.NumberFieldHouses.HouseAndTraceBounds.ArithmeticAllDegreesForm
import P.NumberFieldHouses.HouseAndTraceBounds.UnfoldOneBound

namespace Arithmetic.AllDegreesForm

theorem codeInlDerivative : CodeDenominatorFiniteCodeData where
  code := finrankFinrankPos_11
  inlDerivative := valueNonnegFinrank arithmeticAllDegreesForm_25 finrankFinrankPos_10 arithmeticAllDegreesForm_20 houseKey (houseInProof finrankFinrankPos_8)
  denominator := mvPolynomialInProof_241
  finite := arithmeticAllDegreesForm_24
  infinite := hsizeFinrankBound
  kernel := singleHkMatrixCast
  matrixCard := indicatorIdentityFinrank
  dualInProof_3 := expHP
  extend := hsHr
  value := hbFrame
  generators := liftFinsuppInProof
  mvPolynomialNorm := hdiffPos basisFinrankTraceIdentity arithmeticAllDegreesForm_21 mvPolynomialInProof_293
  conductor := eqZeroOrPosAbsurd
  maximal := arithmeticAllDegreesForm_26
  codeInProof := hsurjMvPolynomial
  power := hsurjHdiff
  symbol := sizeLog
  codeInProof_2 := eqZeroOrPosAbsurd_3
  supportMemIdeal := arithmeticAllDegreesForm_23
  codeInProof_3 := arithmeticAllDegreesForm_39
  normal := arithmeticAllDegreesForm_33
  inverse := mvPolynomialSubIff
  parameter := arithmeticAllDegreesForm_36
  small := eqZeroOrPosLow
  monomial := hleadMonomialCondition
  shift := arithmeticAllDegreesForm_31
  order := arithmeticAllDegreesForm_45
  flag := hcondHlift
  hkConstantCoeff := germInProof_2
  presentation := arithmeticAllDegreesForm_22
  data := unfoldOneBound

theorem dualValue : NumberFieldIndicatorIdentity := dualValue_2 codeInlDerivative

end Arithmetic.AllDegreesForm
