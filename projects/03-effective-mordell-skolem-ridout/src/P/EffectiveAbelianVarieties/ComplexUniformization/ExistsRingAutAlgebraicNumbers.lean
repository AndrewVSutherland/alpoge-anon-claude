import P.EffectiveAbelianVarieties.ComplexUniformization.DepCondition
import P.EffectiveAbelianVarieties.ComplexUniformization.ModelConditionCongr
import P.EffectiveAbelianVarieties.ComplexUniformization.NontrivialTensorProduct
import P.EffectiveAbelianVarieties.ComplexUniformization.RingAutAlgebraicNumbers
import P.EffectiveAbelianVarieties.QuasiPeriodicFunctions.SpecMap2

namespace ThetaCharacteristics

open AlgebraicNumberSetting
variable {p : ℕ} [Fact p.Prime]

theorem existsRingAutAlgebraicNumbers_2 {Ω : Type} [Field Ω] [CharZero Ω] (e e' : AlgebraicNumbers →+* Ω) :
    ∃ σ : RingAut AlgebraicNumbers, ∀ z, e (σ z) = e' z := by
  have : IsAlgClosure ℚ AlgebraicNumbers := ⟨inferInstance, AlgebraicClosure.isAlgebraic ℚ⟩
  have : IsGalois ℚ AlgebraicNumbers := IsAlgClosure.isGalois ℚ AlgebraicNumbers
  let _ : Algebra AlgebraicNumbers Ω := e.toAlgebra
  have : IsScalarTower ℚ AlgebraicNumbers Ω := IsScalarTower.of_algebraMap_eq' (Subsingleton.elim _ _)
  exact ⟨(e'.toRatAlgHom.restrictNormal' AlgebraicNumbers).toRingEquiv,
    fun z => e'.toRatAlgHom.restrictNormal_commutes AlgebraicNumbers z⟩

end ThetaCharacteristics
