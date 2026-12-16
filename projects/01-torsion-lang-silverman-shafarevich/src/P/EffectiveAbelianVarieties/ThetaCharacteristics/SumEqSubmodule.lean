import P.EffectiveAbelianVarieties.ThetaCharacteristics.FoundationsLemmas
import P.EffectiveAbelianVarieties.ThetaCharacteristics.IsPrimitiveRootCondition
import P.EffectiveAbelianVarieties.ThetaCharacteristics.FinFunctionFinEquivPiFinset
import P.EffectiveAbelianVarieties.ThetaCharacteristics.Submodule
import P.EffectiveAbelianVarieties.ThetaCharacteristics.PadicAlgClCondition2
import Mathlib

set_option linter.unusedSectionVars false
namespace AlgebraicNumberSetting

variable {Ω : Type*} [NormedField Ω] [IsUltrametricDist Ω]
namespace GenusIsAlgClosedCondition

omit [IsUltrametricDist Ω] in
theorem sumEqSubmodule {p q : Ω} (hp : ‖p‖ ≤ 1) (hq : ‖q‖ ≤ 1) (h : ‖p * q‖ = 1) : ‖p‖ = 1 := by
  rw [norm_mul] at h
  have := norm_nonneg p
  have := norm_nonneg q
  nlinarith

end GenusIsAlgClosedCondition

open GenusIsAlgClosedCondition
end AlgebraicNumberSetting
