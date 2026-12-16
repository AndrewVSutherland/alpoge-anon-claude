module
public import P.SzpiroConjecture.CanonicalHeightBounds.NegCubicDiscr

public section

namespace Corollaries

private lemma powIdentity_195 (A B u : ℤ) :
    negCubicDiscr (u ^ 4 * A) (u ^ 6 * B) = u ^ 12 * negCubicDiscr A B := by
  unfold negCubicDiscr
  ring

theorem hDPowIdentity_2 : CorollariesCondition_214 := by
  intro rpowNonneg_2 hRed frameInProof_98
  obtain ⟨N, hN⟩ := frameInProof_98
  refine ⟨N, fun A B hD P hP => ?_⟩
  obtain ⟨A', B', u, hu, hAddOrderOfPosIff, rfl, rfl⟩ := hRed A B hD
  have hD' : negCubicDiscr A' B' ≠ 0 := by
    intro h
    apply hD
    rw [powIdentity_195, h, mul_zero]
  obtain ⟨e⟩ := rpowNonneg_2 A' B' u hu hD'
  have hOrdNonneg := e.symm.addOrderOf_eq P
  rw [← hOrdNonneg]
  exact hN A' B' hD' hAddOrderOfPosIff _ (addOrderOf_pos_iff.mp (hOrdNonneg ▸ hP.addOrderOf_pos))

end Corollaries
