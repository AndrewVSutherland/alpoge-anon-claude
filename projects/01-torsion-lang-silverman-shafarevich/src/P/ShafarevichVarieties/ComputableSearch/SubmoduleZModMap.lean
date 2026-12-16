import P.ShafarevichVarieties.ComputableSearch.ConductorLevelGenConditionSearchData
import P.ShafarevichVarieties.ComputableSearch.MHg

set_option autoImplicit false
noncomputable section
namespace ProjectiveVarieties.E
open MvPolynomial EffectiveDefinability.subalgebraInProof_5 EffectiveDefinability.NotForallNotIffDefTheory SmoothHypersurfaces.EffectiveFormImpl SmoothHypersurfaces.EffectiveFormImpl.naturalInProof_43 euclideanSpace

theorem submoduleZModMap : LogPairUnpairMoreSearchData → MvPolynomialCoeffCondition → MatrixMvPolynomialCondition_4 → FilterInrGtCondition → ProjectiveVarietiesCondition_13 DetInrGtCondition := by
  intro f memSupportIffCoeffSum _ pl Γ D k hs hN _ _ _ _ _ hT hk hG hy hg E _
  have K := f.toSchemeBranchSmoothCurveIntegralData
  have t := fractionRingSubring K hN
  have hF := (pl Γ _ _ hs hN).1 _ hG
  have p := (pl Γ _ _ hs hN).2 _ hF
  have hZImpl := (memSupportIffCoeffSum.1 Γ _ (fractionRingSubring K hT)).1 _ hy
  have c := (memSupportIffCoeffSum.1 Γ _ (submoduleZMod_12 K (fractionRingSubring K (addGt_3 K hs (coeffEqSupport 1))) t)).2
  have a1 := algebraMapNeZero K (f.more.2.2.2 Γ _ _ hN hg)
  have ackBound_2 : MatrixPderivGtNotAndCases Γ fun z => ∀ i j, AlgImpl (k z) (D z).y ((D z).g i j) := by
    refine algebraicIndependentElim K t fun Δ σ m i hi => algebraicIndependentElim K (pYImpl K m t :) fun Θ τ m' j hj => ?_
    have M := renameEqCoeff K m m'
    exact ((f.searchInProof_3 Θ _ (pYImpl K M (fractionRingSubring K hT) :) _ _ _ (oneLtValuation K M hk :) (pV K M hy :)
      (e2 K M (g := fun z => (D z).g) hg (sumInProof K m' hi :) hj :)).2.2 :)
  exact (integrableGtNorm K a1 (integrableGtNorm K p.2.2 (integrableGtNorm K (c _ _ _ hZImpl hF hk).1 (integrableGtNorm K (c _ _ _ hZImpl (p.1 (fun z => (D z).g) hg).1 hk).1 ackBound_2))) :)

end ProjectiveVarieties.E
