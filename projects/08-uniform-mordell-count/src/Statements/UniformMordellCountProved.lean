import Statements.UniformMordellCountDefinitions
import P.PointedCurveHeights.CurvesDiscsAndForms.UniformModelStrongBound

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3

noncomputable section

namespace UniformMordellCountProof

theorem bound : @UniformMordellCount.Arithmetic.CurveBounds.degreeBound = @_root_.Arithmetic.CurveBounds.degreeBound := rfl

theorem statement_eq_proof_type : UniformMordellCount.Statement ↔ (type_of% @_root_.Arithmetic.SmoothCurve.uniformPoints_degreeBound) := by
  unfold UniformMordellCount.Statement
  rw [bound]
  exact UniformMordellCountJumpTheory.points _

theorem theoremProved : UniformMordellCount.Statement := statement_eq_proof_type.mpr _root_.Arithmetic.SmoothCurve.uniformPoints_degreeBound

end UniformMordellCountProof

end
