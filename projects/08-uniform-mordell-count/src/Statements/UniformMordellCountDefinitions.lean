import Statements.UniformMordellCount
import P.EffectiveFaltingsCosets.EffectiveSpecialisation.Bounded
import P.PointedCurveHeights.CurvesDiscsAndForms.SmoothCurve

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3

noncomputable section

namespace UniformMordellCountJumpTheory

theorem definitions_agree :
    @UniformMordellCount.Arithmetic.VojtaInequality.EffectiveForm.jump = @_root_.Arithmetic.V.EffectiveForm.jump ∧
    @UniformMordellCount.Arithmetic.SmoothCurve.formsOn = @_root_.Arithmetic.SmoothCurve.formsOn ∧
    @UniformMordellCount.Arithmetic.SmoothCurve.constants = @_root_.Arithmetic.SmoothCurve.constants ∧
    @UniformMordellCount.Arithmetic.SmoothCurve.localRing = @_root_.Arithmetic.SmoothCurve.localRing :=
  ⟨rfl, rfl, rfl, rfl⟩

abbrev rootArithmetic_3 {F : Type} [Field F] (C : UniformMordellCount.Arithmetic.SmoothCurve F) : _root_.Arithmetic.SmoothCurve F :=
  @_root_.Arithmetic.SmoothCurve.mk F _ C.X C.hom C.smooth C.proper C.integral

abbrev rootSharpMordellConjecture_4 {F : Type} [Field F] (C : _root_.Arithmetic.SmoothCurve F) : UniformMordellCount.Arithmetic.SmoothCurve F :=
  @UniformMordellCount.Arithmetic.SmoothCurve.mk F _ C.X C.hom C.smooth C.proper C.integral

theorem inverse {F : Type} [Field F] :
    (∀ C : UniformMordellCount.Arithmetic.SmoothCurve F, rootSharpMordellConjecture_4 (rootArithmetic_3 C) = C ∧ (rootArithmetic_3 C).genus = C.genus) ∧
    ∀ C : _root_.Arithmetic.SmoothCurve F, rootArithmetic_3 (rootSharpMordellConjecture_4 C) = C :=
  ⟨fun _ => ⟨rfl, rfl⟩, fun _ => rfl⟩

theorem points (G : ℕ → ℕ) :
    UniformMordellCount.Arithmetic.SmoothCurve.UniformPoints G ↔ _root_.Arithmetic.SmoothCurve.UniformPoints G :=
  ⟨fun h F i1Impl i2Impl C => @h F i1Impl i2Impl (rootSharpMordellConjecture_4 C), fun h F i1Impl i2Impl C => @h F i1Impl i2Impl (rootArithmetic_3 C)⟩

end UniformMordellCountJumpTheory

end
