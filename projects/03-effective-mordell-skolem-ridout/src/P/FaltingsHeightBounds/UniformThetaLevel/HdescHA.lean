module
public import P.FaltingsHeightBounds.UniformThetaLevel.ArithmeticAbelianHeightsCondition

@[expose] public section

namespace Arithmetic.AbelianHeights

open ThetaEmbeddingBounds

theorem hdescHA_2 : ArithmeticAbelianHeightsCondition_126 := by
  intro hdesc g M hM h τ hτ I b hb hW
  obtain ⟨A, B, d, e, hA, hB, hidImpl, z, hunitInProof_5, hCommuteIdentity⟩ := h τ hτ I b hb hW
  obtain ⟨A', B', hHAHB, hInjectiveEqFaithfulSMul_2, hA', hB', hidImpl_2, hHAHB_2⟩ :=
    hdesc g M hM τ hτ I b A B d e hA hB hidImpl z hunitInProof_5 hCommuteIdentity
  exact ⟨A', B', d, e, hHAHB, hInjectiveEqFaithfulSMul_2, hA', hB', hidImpl_2, z, hHAHB_2, hCommuteIdentity⟩

end Arithmetic.AbelianHeights
