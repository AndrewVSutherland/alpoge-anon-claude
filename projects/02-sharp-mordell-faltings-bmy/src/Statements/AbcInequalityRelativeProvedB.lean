import Statements.AbcInequalityRelative
import P.NumberFieldHouses.HouseAndTraceBounds.SlopeOneExplicit

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3

namespace AbcInequalityRelativeProofB

theorem polynomialValuesEqRoot_2 : @AbcInequalityRelative.AbcStatement.absoluteLogHeight = @_root_.AbcStatement.ht := rfl
theorem polynomialValuesEqRoot : @AbcInequalityRelative.AbcStatement.logarithmicRadical = @_root_.AbcStatement.logarithmicRadical := rfl
theorem abcInequalityRelativeEqRoot : @AbcInequalityRelative.Arithmetic.ConstantSlope.AllFieldsAt = @_root_.Arithmetic.Flat.AllFieldsAt := rfl
theorem abcInequalityRelativeEqRoot_2 : @AbcInequalityRelative.Arithmetic.ConstantSlope.SlopeTwoWith = @_root_.Arithmetic.Flat.SlopeTwoWith := rfl
theorem abcInequalityRelativeEqRoot_4 : @AbcInequalityRelative.Arithmetic.ConstantSlope.SlopeOneWith = @_root_.Arithmetic.Flat.SlopeOneWith := rfl
theorem abcInequalityRelativeEqRoot_5 : @AbcInequalityRelative.Arithmetic.ConstantSlope.SlopeTwoExplicit = @_root_.Arithmetic.Flat.SlopeTwoExplicit := rfl
theorem abcInequalityRelativeEqRoot_3 : @AbcInequalityRelative.Arithmetic.ConstantSlope.SlopeOneExplicit = @_root_.Arithmetic.Flat.SlopeOneExplicit := rfl

theorem statement_eq_proof_type : AbcInequalityRelative.AllDegrees = (_root_.Arithmetic.Flat.SlopeTwoExplicit ∧ _root_.Arithmetic.Flat.SlopeOneExplicit) := rfl

theorem theoremProved : AbcInequalityRelative.AllDegrees := Eq.mpr statement_eq_proof_type (⟨_root_.Arithmetic.Flat.slopeTwoExplicit, _root_.Arithmetic.Flat.slopeOneExplicit⟩ : _root_.Arithmetic.Flat.SlopeTwoExplicit ∧ _root_.Arithmetic.Flat.SlopeOneExplicit)

end AbcInequalityRelativeProofB
