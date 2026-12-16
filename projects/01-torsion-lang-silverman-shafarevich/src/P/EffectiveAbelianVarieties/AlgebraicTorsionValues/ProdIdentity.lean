import P.EffectiveAbelianVarieties.AlgebraicTorsionValues.AckCondition
import P.EffectiveAbelianVarieties.AlgebraicTorsionValues.Split
set_option autoImplicit false

theorem CanonicalHeights.P.prodIdentity_2 : CanonicalHeights.UpdateFielCondition := by
  intro g I G _ _ e Λ u H ϑ y F g' I' G' _ _ e' Λ' u' H' sumSubtypeAddSumSubtype y' F' eeImpl
  subst eeImpl
  obtain ⟨Φ, hΦ⟩ := CanonicalHeights.P.IsHermitianZeroOfContinuousTheory.split g g'
  obtain ⟨H₂, s⟩ := CanonicalHeights.P.IsHermitianZeroOfContinuousTheory.existsMatrixLinearMap Φ (⟨⟨ϑ, F.aevalMemSubmodule_2, F.ne, F.val⟩⟩ : CanonicalHeights.EvenAevalIdentityValuationData e' Λ u H y)
    (⟨⟨sumSubtypeAddSumSubtype, F'.aevalMemSubmodule_2, F'.ne, F'.val⟩⟩ : CanonicalHeights.EvenAevalIdentityValuationData e' Λ' u' H' y')
  refine ⟨_, _, H₂, CanonicalHeights.P.IsHermitianZeroOfContinuousTheory.baseInProof_16 Φ F.base F'.base, s, fun z z' => ⟨?_, fun p => ?_⟩⟩
  · rw [CanonicalHeights.P.IsHermitianZeroOfContinuousTheory.mvPolynomialIff_11, hΦ]
  · rw [CanonicalHeights.P.IsHermitianZeroOfContinuousTheory.iffIff_12, hΦ]
