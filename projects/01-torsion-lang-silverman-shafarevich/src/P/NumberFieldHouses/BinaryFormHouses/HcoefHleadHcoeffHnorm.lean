import P.NumberFieldHouses.BinaryFormHouses.ArithmeticAllDegreesForm
import P.NumberFieldHouses.SlopeTwoReduction.FinrankBoundValueNonneg
import P.NumberFieldHouses.SlopeTwoReduction.FinrankFinrankPos
import P.NumberFieldHouses.BinaryFormHouses.FinrankFinrankPos
import P.NumberFieldHouses.BinaryFormHouses.InfinitePlaceMax
import P.NumberFieldHouses.BinaryFormHouses.HrLog
import P.NumberFieldHouses.BinaryFormHouses.Arithmetic
import P.NumberFieldHouses.BinaryFormHouses.LogBoundLeMaxLeft
import P.NumberFieldHouses.BinaryFormHouses.HnormFractionalIdeal
import P.NumberFieldHouses.BinaryFormHouses.HcoeffHnorm
import P.NumberFieldHouses.BinaryFormHouses.HcoefHlead
import P.NumberFieldHouses.BinaryFormHouses.CastNonnegHr
import P.NumberFieldHouses.BinaryFormHouses.HySumAddDistrib
import P.NumberFieldHouses.BinaryFormHouses.Polynomial
import P.NumberFieldHouses.BinaryFormHouses.Arithmetic2
import P.NumberFieldHouses.BinaryFormHouses.CastNonnegCoefficientNorm
import P.NumberFieldHouses.BinaryFormHouses.MaxHouse
import P.NumberFieldHouses.BinaryFormHouses.ExpBound
import P.NumberFieldHouses.BinaryFormHouses.UnfoldFinsumCongr
import P.NumberFieldHouses.BinaryFormHouses.UnfoldMaxIdentity
import P.NumberFieldHouses.IdealNormBounds.FinrankCastPos
import P.NumberFieldHouses.IdealNormBounds.Ideal

noncomputable section
namespace Arithmetic.AllDegreesForm.BinaryForms.DataImpl
open Arithmetic.AllDegreesForm

theorem hcoefHleadHcoeffHnorm (hBEImpl : NumberFieldFractionalIdealCondition) (hSR : NumberFieldInfinitePlaceCondition) : NumberFieldMvPolynomialCondition_14 :=
  arithmeticAllDegreesForm_38 (finrankFinrankPos_13 finrankBoundValueNonneg)
    (hcoefHlead finrankBoundValueNonneg finrankFinrankPos_5
      (hcoeffHnorm_2 (infinitePlaceMax hBEImpl (Arithmetic.BinaryForms.hySumAddDistrib Arithmetic.F.finrankCastPos_2) finrankBoundValueNonneg) finrankBoundValueNonneg
        Arithmetic.BinaryForms.finrankSmall Arithmetic.BinaryForms.arithmeticInProof_47 Arithmetic.BinaryForms.castNonnegCoefficientNorm
        Arithmetic.BinaryForms.maxHouse_2 Arithmetic.BinaryForms.idealSpan_10 Arithmetic.BinaryForms.unfoldFinsumCongr
        (Arithmetic.BinaryForms.unfoldMaxIdentity Arithmetic.BinaryForms.arithmeticInProof_47))
      (hrLog hBEImpl finrankBoundValueNonneg finrankFinrankPos_5) (arithmeticInProof_133 hBEImpl Arithmetic.F.group_ideal_powers_with_radical_bound finrankBoundValueNonneg finrankFinrankPos_5)
      (logBoundLeMaxLeft hSR finrankBoundValueNonneg) (hnormFractionalIdeal hBEImpl hSR finrankBoundValueNonneg))
    (castNonnegHr finrankBoundValueNonneg finrankFinrankPos_5)

end Arithmetic.AllDegreesForm.BinaryForms.DataImpl
