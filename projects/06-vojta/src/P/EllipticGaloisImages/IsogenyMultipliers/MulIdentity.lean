module
public import P.EllipticGaloisImages.WeierstrassPFunction.ToAffinePoint

@[expose] public section

namespace Corollaries

theorem mulIdentity_203 (hF : PeriodPairLatticeCondition) {W₁ W₂ : WeierstrassCurve ℂ}
    {L₁ L₂ : PeriodPair} (hL₁ : CorollariesCondition_2 W₁ L₁) (hL₂ : CorollariesCondition_2 W₂ L₂) {a : ℂ}
    (ha : ∀ ω ∈ L₁.lattice, a * ω ∈ L₂.lattice) :
    ∃ Ψ : W₁.toAffine.Point →+ W₂.toAffine.Point,
      ∀ z, Ψ (toAffinePoint_3 W₁ L₁ z) = toAffinePoint_3 W₂ L₂ (a * z) := by
  classical
  have hs := surjectiveInProof_3 hF hL₁
  have key : ∀ z w, toAffinePoint_3 W₁ L₁ z = toAffinePoint_3 W₁ L₁ w →
      toAffinePoint_3 W₂ L₂ (a * z) = toAffinePoint_3 W₂ L₂ (a * w) := by
    intro z w h
    have hzw : z - w ∈ L₁.lattice := by
      rw [← latticeIff_2 hF hL₁]
      have e := addIdentity_42 hF hL₁ (z - w) w
      rw [sub_add_cancel, h] at e
      exact add_right_cancel (e.symm.trans (zero_add _).symm)
    have h0 := (latticeIff_2 hF hL₂ (a * (z - w))).2 (ha _ hzw)
    have e := addIdentity_42 hF hL₂ (a * (z - w)) (a * w)
    rwa [← mul_add, sub_add_cancel, h0, zero_add] at e
  have hΨ : ∀ z, toAffinePoint_3 W₂ L₂ (a * Function.surjInv hs (toAffinePoint_3 W₁ L₁ z)) =
      toAffinePoint_3 W₂ L₂ (a * z) := fun z ↦ key _ _ (Function.surjInv_eq hs _)
  refine ⟨{ toFun := fun P ↦ toAffinePoint_3 W₂ L₂ (a * Function.surjInv hs P),
            map_zero' := ?_, map_add' := ?_ }, hΨ⟩
  · have e := hΨ 0
    rwa [(latticeIff_2 hF hL₁ 0).2 (zero_mem _), mul_zero,
      (latticeIff_2 hF hL₂ 0).2 (zero_mem _)] at e
  · intro P Q
    obtain ⟨z, rfl⟩ := hs P
    obtain ⟨w, rfl⟩ := hs Q
    rw [← addIdentity_42 hF hL₁, hΨ, hΨ, hΨ, mul_add, addIdentity_42 hF hL₂]

end Corollaries
