import P.NumberFieldHouses.RestrictionOfScalars.BoundedDegreeResRed
import P.NumberFieldHouses.SlopeTwoReduction.CellArithmeticFlat
import P.NumberFieldHouses.HouseAndTraceBounds.DualValue
import P.GaussianGeometryMethod.TransferHypothesisProofs.Filter
import P.NumberFieldHouses.HouseAndTraceBounds.HnormValuePos
import P.NumberFieldHouses.HouseAndTraceBounds.HnormUnits
import P.NumberFieldHouses.HouseAndTraceBounds.HuFractionalIdeal

namespace Arithmetic.Flat
open Arithmetic.AllDegreesForm Arithmetic.AllDegreesForm.GaussianGeometryMethod

theorem frameUpperLower (ring : ArithmeticAllDegreesFormCondition_7) (mvPolynomialNorm : NumberFieldDifferentIdealCondition) (frame : NumberFieldFinrankCondition_75) : ArithmeticFlatCondition_2 :=
  boundedDegreeResRed ring mvPolynomialNorm frame
    (upperLower succNormBound isLtLeDef logGramSchmidt clogLePowClog) dualValue
    BoundedDegreeImpl.evalEqPow BoundedDegreeImpl.filterInProof_2

theorem slopeTwoWithAllDegreesForm (maxInProof_9 : ArithmeticFlatCondition_2) (h : ConductorElementArchElementData) (s : SlopeTwoReduction.BirationalData) :
    SlopeTwoWith SlopeTwoReduction.cellArithmeticFlat (AllDegreesForm.KeepKeepData.maxConstantFamily 2) ∧ SlopeTwoExplicit :=
  have named := SlopeTwoReduction.slopeTwoWithGtPow h s hnormUnits hnormValuePos huFractionalIdeal (B := arithmeticFlat_3 2) (by decide)
    fun a ha => maxInProof_9 2 a two_pos ha
  ⟨named, SlopeTwoReduction.slopeTwoExplicit named⟩

end Arithmetic.Flat
