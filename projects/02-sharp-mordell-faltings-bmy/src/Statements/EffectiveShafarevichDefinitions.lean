import Statements.EffectiveShafarevich
import P.PointedCurveHeights.CurvesDiscsAndForms.SmallModel

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 1600000

noncomputable section
namespace CurveReductionHasPlaneModelTheory

abbrev toC {F : Type} [Field F] (C : EffectiveShafarevich.Arithmetic.SmoothCurve F) : _root_.Arithmetic.SmoothCurve F :=
  @_root_.Arithmetic.SmoothCurve.mk F _ C.X C.hom C.smooth C.proper C.integral

abbrev effectiveShafarevichArithmetic {F : Type} [Field F] (C : _root_.Arithmetic.SmoothCurve F) : EffectiveShafarevich.Arithmetic.SmoothCurve F :=
  @EffectiveShafarevich.Arithmetic.SmoothCurve.mk F _ C.X C.hom C.smooth C.proper C.integral

theorem inverse {F : Type} [Field F] : (∀ C : EffectiveShafarevich.Arithmetic.SmoothCurve F, effectiveShafarevichArithmetic (toC C) = C) ∧
    ∀ C : _root_.Arithmetic.SmoothCurve F, toC (effectiveShafarevichArithmetic C) = C := ⟨fun _ => rfl, fun _ => rfl⟩

theorem definitions_agree :
    @EffectiveShafarevich.AbcStatement.absoluteLogHeight = @_root_.AbcStatement.ht ∧
    @EffectiveShafarevich.Arithmetic.CurveReduction.HasPlaneModel = @_root_.Arithmetic.CurveReduction.HasPlaneModel ∧
    @EffectiveShafarevich.Arithmetic.CurveReduction.conductorSize = @_root_.Arithmetic.CurveReduction.conductorSize ∧
    @EffectiveShafarevich.Arithmetic.SmoothCurve.formsOn = @_root_.Arithmetic.SmoothCurve.formsOn ∧
    @EffectiveShafarevich.Arithmetic.SmoothCurve.constants = @_root_.Arithmetic.SmoothCurve.constants ∧
    @EffectiveShafarevich.Arithmetic.SmoothCurve.localRing = @_root_.Arithmetic.SmoothCurve.localRing :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem small (A : ℕ → ℕ) : EffectiveShafarevich.Arithmetic.SmoothCurve.SmallModel A ↔ _root_.Arithmetic.SmoothCurve.SmallModel A := by
  constructor
  · intro h F _ _ C S hg hS
    exact h F (effectiveShafarevichArithmetic C) S hg hS
  · intro h F _ _ C S hg hS
    exact h F (toC C) S hg hS

theorem iff : EffectiveShafarevich.Statement ↔ _root_.Arithmetic.SmoothCurve.SmallModel (fun b => ack 28 (b + 5)) := small _

end CurveReductionHasPlaneModelTheory
end
