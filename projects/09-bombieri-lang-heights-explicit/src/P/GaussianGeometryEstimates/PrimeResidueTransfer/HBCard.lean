import P.GaussianGeometryEstimates.PrimeResidueTransfer.ArithmeticInlConditionCondition

namespace Arithmetic.E.InlCondition.filterInProof.SubmodulePrimesCondition_3
open Arithmetic.E Arithmetic.E.InlCondition

theorem hBCard_2 : HeightTransferCondition_49 := by
  intro hV _ A d n S σ _ _ τ _ _ Z Y v y e p m m' Φ hT hM
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hH, -⟩ := hV
  obtain ⟨B, hB, hT⟩ := hT
  obtain ⟨B', hB', hM⟩ := hM
  refine ⟨B ∪ B', ?_, fun P hP logHeightInProof_8 E hE => ?_⟩
  · calc ((B ∪ B').card : ℝ) ≤ (B.card : ℝ) + B'.card := by exact_mod_cast Finset.card_union_le _ _
      _ ≤ m + m' := add_le_add hB hB'
  · rw [Finset.mem_union, not_or] at logHeightInProof_8
    obtain ⟨hs, hc⟩ := hM P hP logHeightInProof_8.2
    exact hT P hP logHeightInProof_8.1 _ (hH _ Z E p Y (Φ P) hE hs hc)

end Arithmetic.E.InlCondition.filterInProof.SubmodulePrimesCondition_3
