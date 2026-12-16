import Statements.AbelianVarietyPeriodData
import P.EffectiveAbelianVarieties.UniformTorsionBounds.TorsionConjecture

namespace AbelianVarietyPeriodDataProof

theorem Algebraic_agree : @AbelianVarietyPeriodData.Algebraic = @_root_.AbelianSetting.Algebraic := rfl

theorem Ground_agree : @AbelianVarietyPeriodData.Ground = @_root_.AbelianSetting.Ground := rfl

theorem specMap_agree : @AbelianVarietyPeriodData.specMap = @_root_.AbelianSetting.specMap := rfl

theorem value_agree : @AbelianVarietyPeriodData.value = @_root_.AbelianSetting.value := rfl

theorem bound_agree : @AbelianVarietyPeriodData.bound = @_root_.TorsionPoints.bound := rfl

theorem Small_agree : @AbelianVarietyPeriodData.Small = @_root_.TorsionPoints.Small := rfl

theorem lieHull_agree : @AbelianVarietyPeriodData.lieHull = @_root_.TorsionPoints.lieHull := rfl

theorem IsRiemannForm_agree : @AbelianVarietyPeriodData.IsRiemannForm = @_root_.TorsionPoints.IsRiemannForm := rfl

theorem Datum_agree : @AbelianVarietyPeriodData.Datum = @_root_.TorsionPoints.Datum := rfl

theorem IsPeriodBasis_agree : @AbelianVarietyPeriodData.IsPeriodBasis = @_root_.TorsionPoints.IsPeriodBasis := rfl

theorem Matrix2g_agree : @AbelianVarietyPeriodData.Matrix2g = @_root_.TorsionPoints.Matrix2g := rfl

/-- The copied structure `AbelianVariety` and the project's: the two conversions, mutually inverse. -/
noncomputable def toRoot {F : Type} [Field F] (A : AbelianVarietyPeriodData.AbelianVariety F) :
    _root_.AbelianSetting.AbelianVariety F where
  toGrp := A.toGrp
  proper := A.proper
  integral := A.integral

noncomputable def ofRoot {F : Type} [Field F] (A : _root_.AbelianSetting.AbelianVariety F) :
    AbelianVarietyPeriodData.AbelianVariety F where
  toGrp := A.toGrp
  proper := A.proper
  integral := A.integral

theorem inverse {F : Type} [Field F] :
    (∀ A : AbelianVarietyPeriodData.AbelianVariety F, ofRoot (toRoot A) = A) ∧
      ∀ A : _root_.AbelianSetting.AbelianVariety F, toRoot (ofRoot A) = A :=
  ⟨fun _ => rfl, fun _ => rfl⟩

theorem Point_agree {R : Type} [CommRing R] {F : Type} [Field F] (A : AbelianVarietyPeriodData.AbelianVariety F)
    (i : F →+* R) : A.Point i = (toRoot A).Point i := rfl

theorem dimension_agree {K : AbelianVarietyPeriodData.Ground} (A : AbelianVarietyPeriodData.AbelianVariety K) :
    A.dimension = (toRoot A).dimension := rfl

theorem IsPeriodLattice_agree {K : AbelianVarietyPeriodData.Ground} (A : AbelianVarietyPeriodData.AbelianVariety K)
    (σ : K →+* ℂ) (Λ : AddSubgroup (Fin A.dimension → ℂ)) :
    A.IsPeriodLattice σ Λ ↔ (toRoot A).IsPeriodLattice σ Λ := Iff.rfl

theorem UniformPeriodData_iff : AbelianVarietyPeriodData.UniformPeriodData ↔ _root_.TorsionPoints.UniformPeriodData :=
  ⟨fun h g d => let ⟨S, h1, h2, h3⟩ := h g d; ⟨S, h1, h2, fun K _ A => h3 K (ofRoot A)⟩,
    fun h g d => let ⟨S, h1, h2, h3⟩ := h g d; ⟨S, h1, h2, fun K _ A => h3 K (toRoot A)⟩⟩

theorem theoremProved : AbelianVarietyPeriodData.Statement :=
  UniformPeriodData_iff.2 _root_.TorsionPoints.uniformPeriodData

end AbelianVarietyPeriodDataProof
