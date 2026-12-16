import Statements.PolynomialValues
import P.DiophantineApplications.SectorPacking.FueterPolyaAndPolynomialValues

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3

namespace PolynomialValuesProofA

theorem polynomialValuesEqRoot_2 : @PolynomialValues.Arithmetic.Deduction.BinaryValues.evaluation = @_root_.Arithmetic.Deduction.BinaryValues.ev := rfl
theorem polynomialValuesEqRoot : @PolynomialValues.Arithmetic.Deduction.BinaryValues.integerEvaluation = @_root_.Arithmetic.Deduction.BinaryValues.val := rfl
theorem abcInequalityRelativeEqRoot : @PolynomialValues.Arithmetic.Deduction.BinaryValues.LandauFew = @_root_.Arithmetic.Deduction.BinaryValues.LandauFew := rfl
theorem abcInequalityRelativeEqRoot_2 : @PolynomialValues.Arithmetic.Deduction.BinaryValues.FewIfBelow = @_root_.Arithmetic.Deduction.BinaryValues.FewIfBelow := rfl

theorem statement_eq_proof_type : PolynomialValues.FewValues = (_root_.Arithmetic.Deduction.BinaryValues.FewIfBelow) := rfl

theorem theoremProved : PolynomialValues.FewValues := Eq.mpr statement_eq_proof_type _root_.Arithmetic.Deduction.BinaryValues.fewIfBelow

end PolynomialValuesProofA
