import P.EffectiveAbelianVarieties.UniformTorsionBounds.HImageDisjoint
import P.SiegelModularVarieties.LieNormalizers.SrcE
set_option autoImplicit false

namespace TorsionPoints.P
open Matrix SiegelModularVarieties SubmatrixMapSubmatrixMulVecEquivTheory
theorem rootMultiplicityEqD : SnocLastCondition := by
  rintro k ι κ _ _ _ _ L L' ⟨g, τ, E, φ, d, s, a, j, c, m⟩ ⟨g', τ', E', φ', d', s', a', j', c', m'⟩
  have z : ∀ (R : Type) [CommRing R] i, adjoinEqA R (fromBlocksIdentity (.refl _) (eeImpl finSumFinEquiv) (φ i) (φ' i)) = fromBlocksIdentity _ _ (adjoinEqA R (φ i)) (adjoinEqA R (φ' i)) :=
    fun R _ i => castIdentity_5 _ _ _ _ Int.cast_zero
  refine ⟨g + g', fromBlocksIdentity finSumFinEquiv finSumFinEquiv τ τ', fromBlocksIdentity (.refl _) (.refl _) E E', fun i => fromBlocksIdentity (.refl _) (eeImpl finSumFinEquiv) (φ i) (φ' i),
    by rw [Fintype.card_sum, mul_add, d, d'], mvPolynomialPolynomial_3 _ s s', by rw [transposeSubmatrixFromBlocksEq, a, a', matrixSubApplyEq], ?_, fun i => ?_, fun σ => ?_⟩
  · simp only [castIdentityZeroImEq (finSumFinEquiv (m := g) (n := g')), ← j, ← j', z, transposeSubmatrixFromBlocksEq, eIdentity_5, Fin.sum_univ_eight, addIdentity_495]
  · rw [z, invEqRightInvEIdentityEq _ s s', matrixSubApplyEq, eIdentity_5, c, c', ← eIdentity_5 _ (.refl _)]; rfl
  obtain ⟨⟨u, ⟨w, p, q⟩, r⟩, u', ⟨w', p', q'⟩, r'⟩ := And.intro (m σ) (m' σ)
  exact ⟨fromBlocksIdentity (eeImpl finSumFinEquiv) (eeImpl finSumFinEquiv) u u', ⟨_, logLeLogHeight _ p p', fun N => (castIdentity_5 _ _ _ _ rfl).trans
    ((congrArg₂ _ (q N) (q' N)).trans (castIdentity_5 _ _ _ _ Int.cast_zero).symm)⟩, fun i => by rw [z, eIdentity_5, r, r', ← eIdentity_5 _ (.refl _)]; rfl⟩
end TorsionPoints.P
