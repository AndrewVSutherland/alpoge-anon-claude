import P.MixedShimuraVarieties.AlgebraicSpecialization.LogLeFinrank
import P.MixedShimuraVarieties.CutOutByForms.WithReducibleRepeat

set_option autoImplicit false

namespace MixedSiegelBounds.J
open SiegelModularVarieties MixedSiegelCaseAssembly

theorem htsImpl : SubringLieCondition :=
  ProjectiveVarietiesImpl.htsImpl SiegelOptimalBounds.rangeIdentity_2 SiegelOptimalBounds.J.subIffFrame (coefficientNormCount ⟨⟩) (submoduleFrame_3 ⟨⟩) (tUConditionSubmoduleFrame ⟨⟩) SiegelOptimalBounds.C.conclusionInProof_8 hcAddBound pairIdentity_2.alg coefficientNormSubgroupRel logLeFinrank
    (finrankIdentityIdealIdentity logLeFinrank)

end MixedSiegelBounds.J
