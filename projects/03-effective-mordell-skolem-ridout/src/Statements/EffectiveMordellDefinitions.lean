import Statements.EffectiveMordell
import P.NumberFieldHouses.EffectiveCurveHeights.SmoothPlane
import P.PointedCurveHeights.CurvesDiscsAndForms.SmoothCurve

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3

noncomputable section

namespace PlaneEffectiveMordellTheory

theorem definitions_agree :
    @EffectiveMordell.AbcStatement.absoluteLogHeight = @_root_.AbcStatement.ht ∧
    @EffectiveMordell.Arithmetic.PlaneModel.AlgebraicNumbers = @_root_.Arithmetic.PlaneModel.AlgebraicNumbers ∧
    @EffectiveMordell.Arithmetic.PlaneModel.Place = @_root_.Arithmetic.PlaneModel.Place ∧
    @EffectiveMordell.Arithmetic.PlaneModel.Genus = @_root_.Arithmetic.PlaneModel.Genus ∧
    @EffectiveMordell.Arithmetic.PlaneModel.HasLargeHeight = @_root_.Arithmetic.PlaneModel.HasLargeHeight ∧
    @EffectiveMordell.Arithmetic.CurveHeights.Plane = @_root_.Arithmetic.CurveHeights.Plane ∧
    @EffectiveMordell.Arithmetic.SmoothCurve.formsOn = @_root_.Arithmetic.SmoothCurve.formsOn ∧
    @EffectiveMordell.Arithmetic.SmoothCurve.constants = @_root_.Arithmetic.SmoothCurve.constants ∧
    @EffectiveMordell.Arithmetic.SmoothCurve.localRing = @_root_.Arithmetic.SmoothCurve.localRing :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

abbrev rootArithmetic_3 {F : Type} [Field F] (C : EffectiveMordell.Arithmetic.SmoothCurve F) : _root_.Arithmetic.SmoothCurve F :=
  @_root_.Arithmetic.SmoothCurve.mk F _ C.X C.hom C.smooth C.proper C.integral

abbrev rootSharpMordellConjecture_4 {F : Type} [Field F] (C : _root_.Arithmetic.SmoothCurve F) : EffectiveMordell.Arithmetic.SmoothCurve F :=
  @EffectiveMordell.Arithmetic.SmoothCurve.mk F _ C.X C.hom C.smooth C.proper C.integral

theorem inverse {F : Type} [Field F] :
    (∀ C : EffectiveMordell.Arithmetic.SmoothCurve F, rootSharpMordellConjecture_4 (rootArithmetic_3 C) = C ∧ (rootArithmetic_3 C).genus = C.genus) ∧
    ∀ C : _root_.Arithmetic.SmoothCurve F, rootArithmetic_3 (rootSharpMordellConjecture_4 C) = C :=
  ⟨fun _ => ⟨rfl, rfl⟩, fun _ => rfl⟩

open MvPolynomial IntermediateField Arithmetic.PlaneModel in
theorem model (G : MvPolynomial (Fin 2) AlgebraicNumbers) :
    (∃ (C : EffectiveMordell.Arithmetic.SmoothCurve AlgebraicNumbers) (x y : C.field),
      Transcendental AlgebraicNumbers x ∧ AlgebraicNumbers⟮x, y⟯ = ⊤ ∧ aeval ![x, y] G = 0 ∧ 2 ≤ C.genus) ↔
    ∃ (C : _root_.Arithmetic.SmoothCurve AlgebraicNumbers) (x y : C.field),
      Transcendental AlgebraicNumbers x ∧ AlgebraicNumbers⟮x, y⟯ = ⊤ ∧ aeval ![x, y] G = 0 ∧ 2 ≤ C.genus :=
  ⟨fun ⟨C, x, y, h⟩ => ⟨rootArithmetic_3 C, x, y, h⟩, fun ⟨C, x, y, h⟩ => ⟨rootSharpMordellConjecture_4 C, x, y, h⟩⟩

theorem row (h : EffectiveMordell.Statement) : EffectiveMordell.JointStatement :=
  fun d δ K i1Impl i2Impl i G H hd hδ hG => @h.1 d δ K i1Impl i2Impl i G H hd hδ ((h.2 _).2 hG)

end PlaneEffectiveMordellTheory

end
