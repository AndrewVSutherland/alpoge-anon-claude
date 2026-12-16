module
public import P.ThetaIntegralModels.SiegelModularForms.ExistsArithmeticAbelianHeights2
public import P.ThetaIntegralModels.SiegelModularForms.ExistsArithmeticAbelianHeights
public import P.ThetaIntegralModels.SiegelModularForms.InfG

@[expose] public section

noncomputable section

namespace Arithmetic.AbelianHeights

open Matrix Complex

variable {g : ℕ}

open Arithmetic.MatrixConditionSubmonoidSingleData

theorem aIdentity_52 {g M : ℕ} {c : ℝ} (hL : FactorialConditionCondition g c M) : ArithmeticAbelianHeightsCondition_25 g M :=
  ⟨aIdentityExpCard hL, unfoldTrdeg hL, subalgebraAlgebraMapMem g M,
    aIdentitySubsetAdjoin hL, intermediateFieldAdjoin_7 hL.aIdentity⟩

theorem aIdentity_113 (h : ArithmeticAbelianHeightsCondition_7) : ArithmeticAbelianHeightsCondition_20 := by
  intro g
  obtain ⟨c, M₀, hOneBound_23⟩ := existsRangeMemRange h g
  exact ⟨M₀, fun M hM hle h4 => aIdentity_52 (hOneBound_23 M hle hM h4)⟩

end Arithmetic.AbelianHeights
