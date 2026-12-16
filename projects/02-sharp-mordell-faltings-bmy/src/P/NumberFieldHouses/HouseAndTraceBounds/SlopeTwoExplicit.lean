import P.NumberFieldHouses.HouseAndTraceBounds.SlopeTwoWithAllDegreesForm
import P.NumberFieldHouses.SlopeTwoReduction.ConductorElement
import P.NumberFieldHouses.SlopeTwoReduction.Filter
import P.NumberFieldHouses.HouseAndTraceBounds.FinrankFinrankPos4

namespace Arithmetic.Flat
open Arithmetic.AllDegreesForm

theorem arithmeticFlat_4 : ArithmeticFlatCondition_2 :=
  frameUpperLower aevalCEqIntCast (mvPolynomialMvPolynomial_3 ringOfIntegersBasis_2 eqZeroOrPosAbsurd) finrankFinrankPos_18

theorem slopeTwoWithAllDegreesForm_2 : SlopeTwoWith SlopeTwoReduction.cellArithmeticFlat (AllDegreesForm.KeepKeepData.maxConstantFamily 2) :=
  (slopeTwoWithAllDegreesForm arithmeticFlat_4 conductorElement SlopeTwoReduction.filterInProof_2).1

theorem slopeTwoExplicit : SlopeTwoExplicit := (slopeTwoWithAllDegreesForm arithmeticFlat_4 conductorElement SlopeTwoReduction.filterInProof_2).2

end Arithmetic.Flat
