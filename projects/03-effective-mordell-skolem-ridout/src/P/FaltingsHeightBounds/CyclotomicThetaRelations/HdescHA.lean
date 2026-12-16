module
public import P.FaltingsHeightBounds.CyclotomicThetaRelations.RangeConditionCondition

@[expose] public section

namespace Arithmetic.AbelianHeights

theorem hdescHA : ArithmeticAbelianHeightsCondition_191 := by
  intro logHeightLeNum hdesc g
  obtain ⟨M₀, hOneBound_23, h⟩ := logHeightLeNum g
  refine ⟨M₀, hOneBound_23, fun M hM hdvd τ hτ I b hb hW => ?_⟩
  obtain ⟨A, B, d, e, hA, hB, hidImpl, z, hunitInProof_5, hCommuteIdentity⟩ := h M hM hdvd τ hτ I b hb hW
  obtain ⟨A', B', hHAHB, hInjectiveEqFaithfulSMul_2, hA', hB', hidImpl_2, hHAHB_2⟩ :=
    hdesc g M hM τ hτ I b A B d e hA hB hidImpl z hunitInProof_5 hCommuteIdentity
  exact ⟨A', B', d, e, hHAHB, hInjectiveEqFaithfulSMul_2, hA', hB', hidImpl_2, z, hHAHB_2, hCommuteIdentity⟩

end Arithmetic.AbelianHeights
