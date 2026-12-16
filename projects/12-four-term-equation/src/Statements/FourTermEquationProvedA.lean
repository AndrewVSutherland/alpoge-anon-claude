import Statements.FourTermEquation
import P.DiophantineApplications.PlaneOcticHeights.FourTermBoundsAndFermatCurves

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3

namespace FourTermEquationProofA

theorem polynomialValuesEqRoot_2 : @FourTermEquation.Arithmetic.LevelSeven.NumberFieldForm.count = @_root_.Arithmetic.LevelSeven.Field.count := rfl
theorem polynomialValuesEqRoot : @FourTermEquation.Arithmetic.PlaneOctic.HeightLe = @_root_.Arithmetic.PlaneOctic.HeightLe := rfl
theorem abcInequalityRelativeEqRoot : @FourTermEquation.Arithmetic.PlaneOctic.OffLines = @_root_.Arithmetic.PlaneOctic.OffLines := rfl

theorem statement_eq_proof_type : FourTermEquation.Bound = (_root_.Arithmetic.PlaneOctic.OffLines) := rfl

theorem theoremProved : FourTermEquation.Bound := Eq.mpr statement_eq_proof_type _root_.Arithmetic.PlaneOctic.offLines

end FourTermEquationProofA
