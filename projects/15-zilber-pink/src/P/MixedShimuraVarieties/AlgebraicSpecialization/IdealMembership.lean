import P.MixedShimuraVarieties.AlgebraicSpecialization.AddPosCard
import P.MixedShimuraVarieties.MixedSiegelBounds.Subring

set_option autoImplicit false

namespace MixedSiegelBounds.J
open SiegelModularVarieties MixedSiegelCaseAssembly

theorem idealMembership (n : OptimalSubvarieties.ThetaGaloisOrbits.ContainsSpecialLinearSubCondition) (e : SubringMvPolynomialCondition_2) : SubringSubCondition_5 := addPosCard n (by norm_num)
  (OptimalSubvarieties.MonoidSymTheory.subringInProof_236 (allDataSubmoduleMatrix ⟨⟩) (idealConditionAllData ⟨⟩) (idealCondition_2 ⟨⟩) (allDataDenSym ⟨⟩) (denSymAllData ⟨⟩)
    (submoduleMatrixHcoordEach ⟨⟩) (SiegelZilberPink.subgroupRel ⟨⟩) (submoduleCoefficientNorm_2 ⟨⟩) (forAllDataHcoordEach_2 ⟨⟩) (GaloisOrbitLemmas.I.leTransAeval
    (SiegelZilberPink.subgroupRel ⟨⟩) (forAllDataStar ⟨⟩)) (GaloisOrbitLemmas.hcoordEach.polynomialIdentityRepeat (subIff_17 ⟨⟩) (forAllDataHcoordEach_2 ⟨⟩) (forAllDataHcoordEach ⟨⟩))
    (hcoordEachIdealMembership ⟨⟩) (subIffSubgroup ⟨⟩) (MumfordTateBounds.cardMembershipHcomap) (subIffDecayLog ⟨⟩) (subIffDecayLog_2 ⟨⟩) (OptimalSubvarieties.hFMembershipIdentity.basicInProof (coefficientNormCount ⟨⟩)
    (submoduleFrame_3 ⟨⟩) (tUConditionSubmoduleFrame ⟨⟩)) (boundBoundCoefficientNorm ⟨⟩) coefficientNormSubgroupRel SiegelOptimalBounds.J.iffSchemeSetting e pureLowMono)

end MixedSiegelBounds.J
