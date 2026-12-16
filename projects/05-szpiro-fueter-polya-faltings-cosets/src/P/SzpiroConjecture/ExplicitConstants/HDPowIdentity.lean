module

public import P.SzpiroConjecture.ExplicitConstants.LogCondition

@[expose] public section

namespace Corollaries

private lemma powIdentity_682 (A B u : ℤ) :
    negCubicDiscr (u ^ 4 * A) (u ^ 6 * B) = u ^ 12 * negCubicDiscr A B := by
  unfold negCubicDiscr
  ring

theorem hDPowIdentity : CorollariesCondition_231 := by
  intro N rpowNonneg_2 hRed frameInProof_98 A B hD P hP
  obtain ⟨A', B', u, hu, hAddOrderOfPosIff, rfl, rfl⟩ := hRed A B hD
  have hD' : negCubicDiscr A' B' ≠ 0 := by
    intro h
    apply hD
    rw [powIdentity_682, h, mul_zero]
  obtain ⟨e⟩ := rpowNonneg_2 A' B' u hu hD'
  have hOrdNonneg : addOrderOf (e.symm P) = addOrderOf P :=
    addOrderOf_injective e.symm.toAddMonoidHom e.symm.injective P
  have onePointData : IsOfFinAddOrder (e.symm P) := by
    rw [← addOrderOf_pos_iff, hOrdNonneg]
    exact addOrderOf_pos_iff.mpr hP
  rw [← hOrdNonneg]
  exact frameInProof_98 A' B' hD' hAddOrderOfPosIff (e.symm P) onePointData

end Corollaries
