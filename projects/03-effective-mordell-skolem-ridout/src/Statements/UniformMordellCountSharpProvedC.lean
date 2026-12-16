import Statements.UniformMordellCountSharp
import P.PointedCurveHeights.CurvesAndFunctionFields.UniformMordellCountSharpCount

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3

noncomputable section

namespace UniformMordellCountSharpProofC

theorem definitions_agree :
    @UniformMordellCountSharp.Arithmetic.SmoothCurve.formsOn = @_root_.Arithmetic.SmoothCurve.formsOn ∧
    @UniformMordellCountSharp.Arithmetic.SmoothCurve.constants = @_root_.Arithmetic.SmoothCurve.constants ∧
    @UniformMordellCountSharp.Arithmetic.SmoothCurve.localRing = @_root_.Arithmetic.SmoothCurve.localRing :=
  ⟨rfl, rfl, rfl⟩

abbrev rootArithmetic_3 {F : Type} [Field F] (C : UniformMordellCountSharp.Arithmetic.SmoothCurve F) : _root_.Arithmetic.SmoothCurve F :=
  @_root_.Arithmetic.SmoothCurve.mk F _ C.X C.hom C.smooth C.proper C.integral

abbrev rootSharpMordellConjecture_4 {F : Type} [Field F] (C : _root_.Arithmetic.SmoothCurve F) : UniformMordellCountSharp.Arithmetic.SmoothCurve F :=
  @UniformMordellCountSharp.Arithmetic.SmoothCurve.mk F _ C.X C.hom C.smooth C.proper C.integral

theorem inverse {F : Type} [Field F] :
    (∀ C : UniformMordellCountSharp.Arithmetic.SmoothCurve F, rootSharpMordellConjecture_4 (rootArithmetic_3 C) = C ∧ (rootArithmetic_3 C).genus = C.genus) ∧
    ∀ C : _root_.Arithmetic.SmoothCurve F, rootArithmetic_3 (rootSharpMordellConjecture_4 C) = C :=
  ⟨fun _ => ⟨rfl, rfl⟩, fun _ => rfl⟩

theorem points (G : ℕ → ℕ) :
    UniformMordellCountSharp.Arithmetic.SmoothCurve.UniformPoints G ↔ _root_.Arithmetic.SmoothCurve.UniformPoints G :=
  ⟨fun h F i1Impl i2Impl C => @h F i1Impl i2Impl (rootSharpMordellConjecture_4 C), fun h F i1Impl i2Impl C => @h F i1Impl i2Impl (rootArithmetic_3 C)⟩

theorem statement_eq_proof_type : UniformMordellCountSharp.Count ↔ (type_of% @_root_.Arithmetic.SmoothCurve.uniformPoints_ack) :=
  points _

theorem theoremProved : UniformMordellCountSharp.Count := statement_eq_proof_type.mpr _root_.Arithmetic.SmoothCurve.uniformPoints_ack

end UniformMordellCountSharpProofC

end
