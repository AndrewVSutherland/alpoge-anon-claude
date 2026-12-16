import Statements.UniformMordellCountSharp
import P.PointedCurveHeights.CurvesDiscsAndForms.UniformModelStrongBound

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3

noncomputable section

namespace UniformMordellCountSharpProofM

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

theorem uniformMordellCountSharpEqRoot :
    @UniformMordellCountSharp.AbcStatement.absoluteLogHeight = @_root_.AbcStatement.ht ∧
    @UniformMordellCountSharp.Corollaries.Curves.DegreeLe = @_root_.Corollaries.Curves.DegreeLe ∧
    @UniformMordellCountSharp.Corollaries.Curves.height = @_root_.Corollaries.Curves.height ∧
    @UniformMordellCountSharp.Arithmetic.CurveBounds.strongBound = @_root_.Arithmetic.CurveBounds.strongBound :=
  ⟨rfl, rfl, rfl, rfl⟩

theorem uniformMordellCountSharpIffRoot {k K : Type} [Field k] [Field K] [Algebra k K] (G : Polynomial (Polynomial k)) (t y : K) :
    UniformMordellCountSharp.Corollaries.Curves.IsModel G t y ↔ _root_.Corollaries.Curves.IsModel G t y :=
  ⟨fun h => ⟨h.1, h.2, h.3, h.4, h.5⟩, fun h => ⟨h.1, h.2, h.3, h.4, h.5⟩⟩

theorem model (G : ℕ → ℕ) :
    UniformMordellCountSharp.Arithmetic.SmoothCurve.UniformModel G ↔ _root_.Arithmetic.SmoothCurve.UniformModel G :=
  ⟨fun h F i1Impl i2Impl C hg hc =>
    (@h F i1Impl i2Impl (rootSharpMordellConjecture_4 C) hg hc).elim fun P a => a.elim fun t b => b.elim fun y c =>
      ⟨P, t, y, (uniformMordellCountSharpIffRoot P t y).mp c.1, c.2⟩,
   fun h F i1Impl i2Impl C hg hc =>
    (@h F i1Impl i2Impl (rootArithmetic_3 C) hg hc).elim fun P a => a.elim fun t b => b.elim fun y c =>
      ⟨P, t, y, (uniformMordellCountSharpIffRoot P t y).mpr c.1, c.2⟩⟩

theorem statement_eq_proof_type : UniformMordellCountSharp.Model ↔ (type_of% @_root_.Arithmetic.SmoothCurve.uniformModel_strongBound) := by
  unfold UniformMordellCountSharp.Model
  rw [uniformMordellCountSharpEqRoot.2.2.2]
  exact model _

theorem theoremProved : UniformMordellCountSharp.Model := statement_eq_proof_type.mpr _root_.Arithmetic.SmoothCurve.uniformModel_strongBound

end UniformMordellCountSharpProofM

end
