import P.ArithmeticVariants.ExplicitTowerBounds.CardBound
import P.ArithmeticVariants.ExplicitTowerBounds.ValueNonneg
import P.ArithmeticVariants.ExplicitTowerBounds.ExceptionalLeLogHeight

namespace Arithmetic.PointsImpl
open Arithmetic.V Arithmetic.V.GrowthSteps IterateZeroApplyLogHeightZeroTheory

theorem hcountHstep : MonotoneConditionExplicitCondition_3 := by
  intro hSLImpl hSubmoduleLeM hsum hcountImpl hcountInProof_10 hcountInProof_7 hcountInProof_4 hcountInProof_11 hcountInProof_9 hcountInProof_6 hcountInProof_5 hcountInProof_12 g P T m k N f 𝒞 p s hSpanGtWithLp logHeightInProof_8 h𝒞 _ hps
    F _ _ y hy
  obtain ⟨hcastInProof, -, hframesInProof⟩ := hSubmoduleLeM (g + 1)
  obtain ⟨-, -, -, hstepImpl⟩ := hframesInProof (arithmeticInProof (g + 1)) hcastInProof
  have hKM := hcountInProof_7 (g + 1) _ _ (hstepImpl 0 _ fun _ => le_rfl)
  have h12 := hstepImpl 1 _ fun _ => le_rfl
  have hPCImpl := hcountInProof_10 (g + 1) _ _ h12
  have h23 := hstepImpl 2 _ fun _ => le_rfl
  have hm : m ≤ g := by have := h𝒞.1; omega
  obtain ⟨hDerivativeIdentity_2, liftInProof_38, hECImpl, hC⟩ := cardBound_18 hSubmoduleLeM hm
  exact exceptionalLeLogHeight_4 hsum hcountImpl (hcountInProof_11 (g + 1) _ _ h23 hPCImpl (hcountInProof_4 (g + 1) _ _ h12 hKM))
    (hcountInProof_9 (g + 1) _ _ h23 hPCImpl) (hcountInProof_6 _ (g + 1) _ _ h23 hPCImpl (hcountInProof_5 hSLImpl _ hcountInProof_12)) hSpanGtWithLp logHeightInProof_8 h𝒞 hps F hy
    (by have := logHeightInProof_8.1; omega) hDerivativeIdentity_2 liftInProof_38 hECImpl (valueNonneg_154 hSLImpl F _) fun R hR => addBound_245 hSLImpl F (hC R hR)

end Arithmetic.PointsImpl
