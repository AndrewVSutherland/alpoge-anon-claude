import Statements.AbelianVarietyEndomorphismRings
import P.EffectiveAbelianVarieties.UniformTorsionBounds.TorsionConjecture

namespace AbelianVarietyEndomorphismRingsProof

theorem Algebraic_agree : @AbelianVarietyEndomorphismRings.Algebraic = @_root_.AbelianSetting.Algebraic := rfl

theorem Ground_agree : @AbelianVarietyEndomorphismRings.Ground = @_root_.AbelianSetting.Ground := rfl

theorem specMap_agree : @AbelianVarietyEndomorphismRings.specMap = @_root_.AbelianSetting.specMap := rfl

theorem bound_agree : @AbelianVarietyEndomorphismRings.bound = @_root_.TorsionPoints.bound := rfl

theorem Small_agree : @AbelianVarietyEndomorphismRings.Small = @_root_.TorsionPoints.Small := rfl

theorem traceDiscr_agree : @AbelianVarietyEndomorphismRings.traceDiscr = @_root_.TorsionPoints.traceDiscr := rfl

theorem Order_agree : @AbelianVarietyEndomorphismRings.Order = @_root_.TorsionPoints.Order := rfl

theorem Matrix2g_agree : @AbelianVarietyEndomorphismRings.Matrix2g = @_root_.TorsionPoints.Matrix2g := rfl

theorem HasEndRing_agree : @AbelianVarietyEndomorphismRings.HasEndRing = @_root_.TorsionPoints.HasEndRing := rfl

/-- The copied structure `AbelianVariety` and the project's: the two conversions, mutually inverse. -/
noncomputable def toRoot {F : Type} [Field F] (A : AbelianVarietyEndomorphismRings.AbelianVariety F) :
    _root_.AbelianSetting.AbelianVariety F where
  toGrp := A.toGrp
  proper := A.proper
  integral := A.integral

noncomputable def ofRoot {F : Type} [Field F] (A : _root_.AbelianSetting.AbelianVariety F) :
    AbelianVarietyEndomorphismRings.AbelianVariety F where
  toGrp := A.toGrp
  proper := A.proper
  integral := A.integral

theorem inverse {F : Type} [Field F] :
    (∀ A : AbelianVarietyEndomorphismRings.AbelianVariety F, ofRoot (toRoot A) = A) ∧
      ∀ A : _root_.AbelianSetting.AbelianVariety F, toRoot (ofRoot A) = A :=
  ⟨fun _ => rfl, fun _ => rfl⟩

theorem dimension_agree {K : AbelianVarietyEndomorphismRings.Ground} (A : AbelianVarietyEndomorphismRings.AbelianVariety K) :
    A.dimension = (toRoot A).dimension := rfl

theorem geometricGrp_agree {K : AbelianVarietyEndomorphismRings.Ground} (A : AbelianVarietyEndomorphismRings.AbelianVariety K) :
    AbelianVarietyEndomorphismRings.geometricGrp A = _root_.TorsionPoints.geometricGrp (toRoot A) := rfl

theorem UniformEndRings_iff : AbelianVarietyEndomorphismRings.UniformEndRings ↔ _root_.TorsionPoints.UniformEndRings :=
  ⟨fun h g d => let ⟨S, h1, h2, h3⟩ := h g d; ⟨S, h1, h2, fun K _ A => h3 K (ofRoot A)⟩,
    fun h g d => let ⟨S, h1, h2, h3⟩ := h g d; ⟨S, h1, h2, fun K _ A => h3 K (toRoot A)⟩⟩

theorem theoremProved : AbelianVarietyEndomorphismRings.Statement :=
  UniformEndRings_iff.2 _root_.TorsionPoints.uniformEndRings

end AbelianVarietyEndomorphismRingsProof
