import Statements.EffectiveMordellSharp
import P.NumberFieldHouses.IntegralPointsAllDegrees.Siegel2

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3

namespace EffectiveMordellSharpProofB

theorem polynomialValuesEqRoot_2 : @EffectiveMordellSharp.AbcStatement.absoluteLogHeight = @_root_.AbcStatement.ht := rfl
theorem polynomialValuesEqRoot : @EffectiveMordellSharp.Arithmetic.PlaneModel.Place = @_root_.Arithmetic.PlaneModel.Place := rfl
theorem abcInequalityRelativeEqRoot : @EffectiveMordellSharp.Arithmetic.PlaneModel.Genus = @_root_.Arithmetic.PlaneModel.Genus := rfl
theorem abcInequalityRelativeEqRoot_2 : @EffectiveMordellSharp.Arithmetic.PlaneModel.HasLargeHeight = @_root_.Arithmetic.PlaneModel.HasLargeHeight := rfl
theorem abcInequalityRelativeEqRoot_4 : @EffectiveMordellSharp.Arithmetic.IntegralPoints.Type' = @_root_.Arithmetic.IntegralPoints.Type' := rfl
theorem abcInequalityRelativeEqRoot_5 : @EffectiveMordellSharp.Arithmetic.IntegralPoints.AllDegrees.fieldTerm = @_root_.Arithmetic.IntegralPoints.AllDegrees.fieldTerm := rfl
theorem abcInequalityRelativeEqRoot_3 : @EffectiveMordellSharp.Arithmetic.IntegralPoints.AllDegrees.Mordell = @_root_.Arithmetic.IntegralPoints.AllDegrees.Mordell := rfl
theorem effectiveMordellSharpEqRoot : @EffectiveMordellSharp.Arithmetic.IntegralPoints.AllDegrees.Siegel = @_root_.Arithmetic.IntegralPoints.AllDegrees.Siegel := rfl

theorem statement_eq_proof_type : EffectiveMordellSharp.AllDegrees = (_root_.Arithmetic.IntegralPoints.AllDegrees.Mordell ∧ _root_.Arithmetic.IntegralPoints.AllDegrees.Siegel) := rfl

theorem theoremProved : EffectiveMordellSharp.AllDegrees := Eq.mpr statement_eq_proof_type (⟨_root_.Arithmetic.IntegralPoints.AllDegrees.mordell, _root_.Arithmetic.IntegralPoints.AllDegrees.siegel⟩ : _root_.Arithmetic.IntegralPoints.AllDegrees.Mordell ∧ _root_.Arithmetic.IntegralPoints.AllDegrees.Siegel)

end EffectiveMordellSharpProofB
