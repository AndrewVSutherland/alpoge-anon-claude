import P.NumberFieldHouses.SlopeTwoReduction.OrderCount
import P.NumberFieldHouses.SlopeTwoReduction.FinrankFinrankPos2
import P.NumberFieldHouses.SlopeTwoReduction.MvPolynomial2
import P.NumberFieldHouses.SlopeTwoReduction.InlUse
import P.NumberFieldHouses.SlopeTwoReduction.MvPolynomialDvdAeval
import P.NumberFieldHouses.SlopeTwoReduction.HnormSize
import P.NumberFieldHouses.SlopeTwoReduction.HformPushNeg
import P.NumberFieldHouses.WeightedWittVectors.SupportImage
import P.NumberFieldHouses.SlopeTwoReduction.ArithmeticAllDegreesForm5
import P.NumberFieldHouses.SlopeTwoReduction.HLdefSubmoduleZMod2
import P.NumberFieldHouses.SlopeTwoReduction.HrFinrankExp
import P.NumberFieldHouses.SlopeTwoReduction.IntValuationEqExpNegMultiplicity
import P.NumberFieldHouses.SlopeTwoReduction.MinOneLePow
import P.NumberFieldHouses.SlopeTwoReduction.PushNegHLdef
import P.NumberFieldHouses.SlopeTwoReduction.LtTwoPowSelfPowAdd
import P.AbcPolynomialMethod.AbcNullCertificates.ComputableFactorial
import P.NumberFieldHouses.HouseAndTraceBounds.HnormValuePos
import P.NumberFieldHouses.HouseAndTraceBounds.HnormUnits
import P.NumberFieldHouses.HouseAndTraceBounds.HuFractionalIdeal

namespace Arithmetic.Flat.One
open Arithmetic.AllDegreesForm

theorem filterInProof_2 : BirationalData where
  line := finrankFinrankPos_33
  extend := renameMvPolynomial_2
  first := inlUse
  second := hkSubfield
  values := hnormSize
  formula := hformPushNeg
  eqOrNeValuationSubring := supportImage
  base := arithmeticAllDegreesForm_17
  finite := hLdefSubmoduleZMod
  infinite := hrFinrankExp
  sumsImpl := hjDsimp
  cover := hordBoundHsize
  slope := pushNegHLdef

theorem slopeOneExplicit_3 (maxInProof_9 : ArithmeticFlatCondition_2) (h : ConductorElementArchElementData) (finrankCastPos : SlopeTwoReduction.SubmonoidConditionCondition_2) :
    SlopeOneExplicit :=
  slopeOneExplicit ltTwoPowSelfPowAdd (slopeOneWithGtOrder h filterInProof_2 finrankCastPos hnormUnits hnormValuePos huFractionalIdeal
    (BinaryForms.MonicCondition.factorialInProof_40 3) (fun n hn => le_trans (by omega) (Nat.le_mul_of_pos_right (12000 * n)
      (pow_pos (by unfold E.WidthExponentTheory.maxInProof_5; omega) 2))) maxInProof_9)

end Arithmetic.Flat.One
