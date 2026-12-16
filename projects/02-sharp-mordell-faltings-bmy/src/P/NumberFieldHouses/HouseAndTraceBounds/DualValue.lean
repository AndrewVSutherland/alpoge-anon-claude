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
import P.NumberFieldHouses.HouseAndTraceBounds.ArithmeticAllDegreesForm5
import P.NumberFieldHouses.HouseAndTraceBounds.HsurjMvPolynomial
import P.NumberFieldHouses.HouseAndTraceBounds.HsurjHdiff
import P.NumberFieldHouses.HouseAndTraceBounds.SizeLog
import P.NumberFieldHouses.HouseAndTraceBounds.EqZeroOrPosAbsurd2
import P.NumberFieldHouses.HouseAndTraceBounds.ArithmeticAllDegreesForm3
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
  maximal := arithmeticAllDegreesForm_26
  codeInProof := hsurjMvPolynomial
  power := hsurjHdiff
  symbol := sizeLog
  codeInProof_2 := eqZeroOrPosAbsurd_3
  supportMemIdeal := arithmeticAllDegreesForm_23
  hkConstantCoeff := germInProof_2
  presentation := arithmeticAllDegreesForm_22
  data := unfoldOneBound

theorem dualValue : NumberFieldIndicatorIdentity := dualValue_2 codeInlDerivative

end Arithmetic.AllDegreesForm
