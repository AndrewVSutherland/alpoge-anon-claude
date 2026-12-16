import Statements.EffectiveMordellSharp
import P.NumberFieldHouses.EffectiveCurveHeights.Plane

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3

namespace EffectiveMordellSharpProofA

theorem polynomialValuesEqRoot_2 : @EffectiveMordellSharp.AbcStatement.absoluteLogHeight = @_root_.AbcStatement.ht := rfl
theorem polynomialValuesEqRoot : @EffectiveMordellSharp.Arithmetic.D.Smooth = @_root_.Arithmetic.D.Smooth := rfl
theorem abcInequalityRelativeEqRoot : @EffectiveMordellSharp.Arithmetic.D.SuperellipticCondition = @_root_.Arithmetic.D.SuperellipticCondition := rfl
theorem abcInequalityRelativeEqRoot_2 : @EffectiveMordellSharp.Arithmetic.D.hP = @_root_.Arithmetic.D.hP := rfl
theorem abcInequalityRelativeEqRoot_4 : @EffectiveMordellSharp.Arithmetic.D.hU = @_root_.Arithmetic.D.hU := rfl
theorem abcInequalityRelativeEqRoot_5 : @EffectiveMordellSharp.Arithmetic.CurveHeights.Superelliptic = @_root_.Arithmetic.CurveHeights.Superelliptic := rfl
theorem abcInequalityRelativeEqRoot_3 : @EffectiveMordellSharp.Arithmetic.CurveHeights.SmoothPlane = @_root_.Arithmetic.CurveHeights.SmoothPlane := rfl

theorem statement_eq_proof_type : EffectiveMordellSharp.Special = (_root_.Arithmetic.CurveHeights.SmoothPlane ∧ _root_.Arithmetic.CurveHeights.Superelliptic) := rfl

theorem theoremProved : EffectiveMordellSharp.Special := Eq.mpr statement_eq_proof_type (⟨_root_.Arithmetic.CurveHeights.smoothPlane, _root_.Arithmetic.CurveHeights.superelliptic⟩ : _root_.Arithmetic.CurveHeights.SmoothPlane ∧ _root_.Arithmetic.CurveHeights.Superelliptic)

end EffectiveMordellSharpProofA
