import P.SiegelSubdomainBounds.SubdomainZilberPink.SubgroupRingAut
import P.SiegelSubdomainBounds.SubdomainZilberPink.ClosedElim
import P.SiegelSubdomainBounds.SubdomainZilberPink.TraceTraceSmul
import P.SiegelSubdomainBounds.SubdomainZilberPink.MvPolynomialEqAdjoin
import P.SiegelModularVarieties.EtaleCoordinates.AllData

set_option autoImplicit false
namespace SubdomainZilberPink.submoduleInProof_22
open SiegelModularVarieties SiegelZilberPink

theorem rangeIdentity_2 : Top.subgroupRingAut := by
  refine ⟨coefficientNormInProof_6 ⟨⟩, schemeSettingCoefficientNorm ⟨⟩, hselfUnfoldAllData ⟨⟩, mvPolynomialInProof_62 ⟨⟩, mvPolynomialHcMin_3 ⟨⟩, submoduleMatrix_39 ⟨⟩, allDataSubmoduleMatrix_4 ⟨⟩, submoduleMatrixHselfUnfold_3 ⟨⟩, hselfUnfoldMvPolynomial ⟨⟩,
    submoduleMatrix_29 ⟨⟩, submoduleMatrix_38 ⟨⟩, submoduleMatrix_40 ⟨⟩, fun g => ?_⟩
  obtain ⟨c, hc, hred⟩ := schemeSettingHcHbase ⟨⟩ g
  obtain ⟨M₀, h₀, h⟩ := ((((submoduleMatrixCoefficientNorm_4 ⟨⟩ g).depGt (coefficientNormInProof_7 ⟨⟩ g)).depGt (countLie ⟨⟩ g)).depGt (lieCountLie ⟨⟩ g c hc)).depGt
    (subIffBoundBound ⟨⟩ g)
  refine ⟨M₀, h₀, fun M m1 prodEqMul => ?_⟩
  obtain ⟨⟨⟨⟨⟨𝒯, l⟩, ga⟩, as⟩, co⟩, c', k, hk⟩ := h M m1 prodEqMul
  have hs := coefficientNormHselfUnfold_3 ⟨⟩ g _ 𝒯 l ga
  have hm := submoduleMatrix_42 ⟨⟩ g _ 𝒯 l
  refine ⟨𝒯, l, (submoduleMatrixHselfUnfold ⟨⟩ _ _ _ _ _ hm).1, (subIff_13 ⟨⟩ _ _ _ _ _ _ _ _ _ hm hs).1,
    submoduleMatrixSubgroup_2 ⟨⟩ _ _ _ _ _ _ _ _ _ hm hs ⟨c', k, fun d p hp hd => ?_⟩ (hselfUnfoldMvPolynomial_5 ⟨⟩ g _ 𝒯 c l as hc hred co)⟩
  obtain ⟨𝔥, n, h1, h2, h3, h4⟩ := hk d p hp hd
  exact ⟨n, h4, (((hselfUnfoldMvPolynomial ⟨⟩ g _ 𝒯 l).2.2 p hp).2.2 n).2 ⟨𝔥, h1, h2, h3⟩⟩

theorem endInProof_2 : LieCoreConditionCondition := LieCoreConditionCondition.endInProof_2 (schemeSettingHcHbase ⟨⟩) (subgroupCoefficientNorm ⟨⟩) (schemeSettingCoefficientNorm ⟨⟩) (allDataHselfUnfold ⟨⟩) (hselfUnfold_2 ⟨⟩) (mvPolynomialInProof_62 ⟨⟩) (mvPolynomialHcMin_3 ⟨⟩)

theorem szpiro_2 (algebraMapEqSingle : BijectiveFderivCondition) (differentiableOnIdentity_2 : subringConditionYPairCondition_2) (matrixMatrix_4 : LieMvPolynomialCondition_3) (idealEqLog : PtsTailGtCondition) : QuantitativeImpl :=
  Top.adjoinEqTop_3 rangeIdentity_2 endInProof_2 matrixMatrix_4 idealEqLog (IsDomainHenselianLocalRingCondition.aMemRange_2 rangeIdentity_2.l1 rangeIdentity_2.dimInProof_5 (subgroupInProof_33 ⟨⟩) algebraMapEqSingle differentiableOnIdentity_2 matrixMatrix_4 idealEqLog) (IsAlgClosedDenCondition.mvPolynomialEqAdjoin rangeIdentity_2.l1) (MvPolynomialExpCondition.closedElim rangeIdentity_2.n1)

end SubdomainZilberPink.submoduleInProof_22
