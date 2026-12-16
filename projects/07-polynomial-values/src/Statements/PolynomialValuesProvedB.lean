import Statements.PolynomialValues
import P.DiophantineApplications.SectorPacking.PolynomialValuesSectors

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3

namespace PolynomialValuesProofB

theorem polynomialValuesEqRoot_2 : @PolynomialValues.Arithmetic.Deduction.SectorPacking.SectorPacking = @_root_.Arithmetic.Deduction.SectorPacking.SectorPacking := rfl
theorem polynomialValuesEqRoot : @PolynomialValues.Arithmetic.Deduction.AnySector.sector = @_root_.Arithmetic.Deduction.AnySector.sector := rfl
theorem abcInequalityRelativeEqRoot : @PolynomialValues.Arithmetic.Deduction.AnySector.DegreeTwo = @_root_.Arithmetic.Deduction.AnySector.DegreeTwo := rfl

theorem statement_eq_proof_type : PolynomialValues.Sectors = (_root_.Arithmetic.Deduction.AnySector.DegreeTwo ∧ _root_.Arithmetic.Deduction.SectorPacking.SectorPacking) := rfl

theorem theoremProved : PolynomialValues.Sectors := Eq.mpr statement_eq_proof_type (⟨_root_.Arithmetic.Deduction.AnySector.degreeTwo, _root_.Arithmetic.Deduction.SectorPacking.sectorPacking⟩ : _root_.Arithmetic.Deduction.AnySector.DegreeTwo ∧ _root_.Arithmetic.Deduction.SectorPacking.SectorPacking)

end PolynomialValuesProofB
