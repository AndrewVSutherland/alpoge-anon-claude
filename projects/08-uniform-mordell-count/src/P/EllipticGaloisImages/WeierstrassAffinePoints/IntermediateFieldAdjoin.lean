module

public import P.EllipticGaloisImages.WeierstrassAffinePoints.CorollariesCondition3

@[expose] public section

namespace Corollaries

open Module

private theorem xIdentity_110 {F E : Type} [Field F] [Field E] [Algebra F E] {S : Set E}
    {σ : E ≃ₐ[F] E} (h : ∀ x ∈ S, σ x = x) : ∀ x ∈ IntermediateField.adjoin F S, σ x = x := by
  intro x hx
  induction hx using IntermediateField.adjoin_induction with
  | mem x hx => exact h x hx
  | algebraMap x => exact σ.commutes x
  | add x y _ _ hx hy => rw [map_add, hx, hy]
  | inv x _ hx => rw [map_inv₀, hx]
  | mul x y _ _ hx hy => rw [map_mul, hx, hy]

theorem intermediateFieldAdjoin_19 : NumberFieldAlgebraicNumbersCondition_13 := by
  intro F _ _ G _ r S hS hr
  have : Finite S := hS
  have hkerImpl : (IntermediateField.adjoin F S).fixingSubgroup = r.ker := by
    ext σ
    rw [MonoidHom.mem_ker, hr, IntermediateField.mem_fixingSubgroup_iff]
    exact ⟨fun h x hx ↦ h x (IntermediateField.subset_adjoin F S hx), xIdentity_110⟩
  refine ⟨_, IntermediateField.finiteDimensional_adjoin fun x _ ↦
    Algebra.IsIntegral.isIntegral x, ?_, ?_, hkerImpl⟩
  · rw [← InfiniteGalois.normal_iff_isGalois, hkerImpl]
    infer_instance
  · rw [IntermediateField.finrank_eq_fixingSubgroup_index, hkerImpl, Subgroup.index_ker]

end Corollaries
