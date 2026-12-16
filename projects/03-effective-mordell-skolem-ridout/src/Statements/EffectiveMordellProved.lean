import Statements.EffectiveMordellDefinitions
import P.NumberFieldHouses.EffectiveCurveHeights.Plane
import P.PointedCurveHeights.CurvesDiscsAndForms.EffectiveShafarevich

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3

noncomputable section

namespace EffectiveMordellProof

theorem effectiveMordellIffRoot : EffectiveMordell.Arithmetic.SmoothCurve.PlaneGenus ↔ _root_.Arithmetic.SmoothCurve.PlaneGenus :=
  forall_congr' fun G => iff_congr Iff.rfl (and_congr Iff.rfl (PlaneEffectiveMordellTheory.model G))

theorem statement_eq_proof_type : EffectiveMordell.Statement ↔
    ((type_of% @_root_.Arithmetic.CurveHeights.plane) ∧ (type_of% @_root_.Arithmetic.SmoothCurve.planeGenus)) :=
  and_congr (Iff.of_eq PlaneEffectiveMordellTheory.definitions_agree.2.2.2.2.2.1) effectiveMordellIffRoot

theorem theoremProved : EffectiveMordell.Statement :=
  statement_eq_proof_type.mpr ⟨_root_.Arithmetic.CurveHeights.plane, _root_.Arithmetic.SmoothCurve.planeGenus⟩

theorem row : EffectiveMordell.JointStatement := PlaneEffectiveMordellTheory.row theoremProved

end EffectiveMordellProof

end
