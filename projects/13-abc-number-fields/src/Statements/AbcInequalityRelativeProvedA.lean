import Statements.AbcInequalityRelative
import P.NumberFieldAbc.FixedDegreeInequality.AbcInequalityRelativeRelativeForm

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3

namespace AbcInequalityRelativeProofA

theorem polynomialValuesEqRoot_2 : @AbcInequalityRelative.AbcStatement.absoluteLogHeight = @_root_.AbcStatement.ht := rfl
theorem polynomialValuesEqRoot : @AbcInequalityRelative.AbcStatement.logarithmicRadical = @_root_.AbcStatement.logarithmicRadical := rfl
theorem abcInequalityRelativeEqRoot : @AbcInequalityRelative.Arithmetic.RelativeForm.RelativeAt = @_root_.Arithmetic.RelativeForm.RelativeAt := rfl
theorem abcInequalityRelativeEqRoot_2 : @AbcInequalityRelative.Arithmetic.FixedDegree.AbcRelativeFixedDegree = @_root_.Arithmetic.FixedDegree.AbcRelativeFixedDegree := rfl

theorem statement_eq_proof_type : AbcInequalityRelative.RelativeForm = (_root_.Arithmetic.FixedDegree.AbcRelativeFixedDegree) := rfl

theorem theoremProved : AbcInequalityRelative.RelativeForm := Eq.mpr statement_eq_proof_type _root_.Arithmetic.FixedDegree.relativeForm

end AbcInequalityRelativeProofA
