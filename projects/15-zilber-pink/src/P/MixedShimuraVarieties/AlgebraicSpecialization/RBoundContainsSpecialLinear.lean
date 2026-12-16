import P.MixedShimuraVarieties.AlgebraicSpecialization.TopGoodCutEqnData
import P.MumfordTateHeights.EffectiveLieBounds.RBoundContainsSpecialLinear2

set_option autoImplicit false

namespace MixedSiegelBounds.J
open SiegelModularVarieties MixedSiegelCaseAssembly

theorem rBoundContainsSpecialLinear : SubringConditionAevalIdentity_2 :=
  L.rBoundContainsSpecialLinear (coefficientNormCount ⟨⟩) (submoduleFrame_3 ⟨⟩) (tUConditionSubmoduleFrame ⟨⟩) (submoduleExt_2 ⟨⟩) (submoduleField_4 ⟨⟩) coefficientNormSubgroupRel pureLowMono

end MixedSiegelBounds.J
