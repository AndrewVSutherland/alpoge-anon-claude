import P.NumberFieldHouses.SlopeTwoReduction.BirationalData2
import P.NumberFieldHouses.HouseAndTraceBounds.EqZeroOrPosAbsurd
import P.NumberFieldHouses.SlopeTwoReduction.AevalCEqIntCast
import P.NumberFieldHouses.SlopeTwoReduction.RingOfIntegersBasis
import P.NumberFieldHouses.SlopeTwoReduction.MvPolynomialMvPolynomial
import P.NumberFieldHouses.SlopeTwoReduction.HcomapEqArithmetic
import P.NumberFieldHouses.SlopeTwoReduction.FinrankFinrankPos3
import P.NumberFieldHouses.SlopeTwoReduction.ArithmeticAllDegreesForm4
import P.NumberFieldHouses.SlopeTwoReduction.HfinCompHu
import P.NumberFieldHouses.SlopeTwoReduction.HpreimageSubSize
import P.NumberFieldHouses.SlopeTwoReduction.LogHLdef
import P.NumberFieldHouses.SlopeTwoReduction.LamUse
import P.NumberFieldHouses.SlopeTwoReduction.SubfieldIdentity
import P.NumberFieldHouses.SlopeTwoReduction.CardHlocNoeth

namespace Arithmetic.Flat
open Arithmetic.AllDegreesForm

theorem conductorElement : ConductorElementArchElementData where
  ring := aevalCEqIntCast
  hValueEqZero_4 := ringOfIntegersBasis_2
  conductor := eqZeroOrPosAbsurd
  mvPolynomialNorm := mvPolynomialMvPolynomial_3
  element := hcomapEqArithmetic
  arch := finrankFinrankPos_29
  place := arithmeticAllDegreesForm_64
  inlDerivative := hfinCompHu
  elementInProof := hpreimageSubSize
  values := logHLdef
  identity := lamUse
  grpOver := subfieldIdentity_21
  formula := cardHlocNoeth

end Arithmetic.Flat
