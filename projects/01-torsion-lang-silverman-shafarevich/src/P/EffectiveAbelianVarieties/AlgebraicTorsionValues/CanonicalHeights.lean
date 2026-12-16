import P.EffectiveAbelianVarieties.AlgebraicTorsionValues.AckCondition
import P.EffectiveAbelianVarieties.AlgebraicTorsionValues.Split
set_option autoImplicit false

open Matrix in
theorem CanonicalHeights.P.canonicalHeights_35 (hk : CanonicalHeights.YPairCondition) (canonicalHeights_18 : CanonicalHeights.SubringMonomialCondition) (addGt_7 : CanonicalHeights.SubringMonomialTypConditionCondition) (alg : CanonicalHeights.CharZeroFamCondition) : CanonicalHeights.MatrixCondition_26 := by
  refine ⟨?_, ?_⟩
  · intro g I G _ _ e Λ u H ϑ y F g' I' G' _ _ e' Λ' u' H' sumSubtypeAddSumSubtype y' F' eeImpl N hN
    subst eeImpl
    obtain ⟨f, hf⟩ := CanonicalHeights.P.IsHermitianZeroOfContinuousTheory.hom F.base F'.base N hN fun z a m => by
      obtain ⟨c, η, k⟩ := alg g G e' Λ u F.base I I' H _ ϑ (fun z => sumSubtypeAddSumSubtype (N *ᵥ z)) y F.aevalMemSubmodule_2 (CanonicalHeights.P.IsHermitianZeroOfContinuousTheory.mulGt_50 F'.aevalMemSubmodule_2 N hN)
        (fun z => ⟨F.ne z, F'.ne _⟩) F.val F.inj (fun z n hn l => by
          obtain ⟨a', ha'⟩ := F'.base.tor (N *ᵥ z) n hn (by
            have k := hN _ l
            have k' : N *ᵥ (n • z) = n • N *ᵥ z := map_nsmul (Matrix.mulVecLin N) n z
            rwa [k'] at k)
          obtain ⟨c, hc⟩ := F'.val _ _ ha'
          exact ⟨c, _, hc⟩) z a m
      exact F'.all _ c η k
    exact ⟨f, hf, CanonicalHeights.P.IsHermitianZeroOfContinuousTheory.mulGt_66 ⟨⟨sumSubtypeAddSumSubtype, F'.aevalMemSubmodule_2, F'.ne, F'.val⟩⟩ N hN f hf⟩
  · intro g G _ e Λ u B I I' _ _ H H' y y' s s'
    exact ⟨CanonicalHeights.P.IsHermitianZeroOfContinuousTheory.addGt_64 s s', CanonicalHeights.P.IsHermitianZeroOfContinuousTheory.detNeZMod hk canonicalHeights_18 addGt_7 B s s'⟩
