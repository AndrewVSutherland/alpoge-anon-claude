import P.MixedShimuraVarieties.AlgebraicSpecialization.TopGoodCutEqnData
import P.MixedShimuraVarieties.MixedLieSubalgebras.AddMem

set_option autoImplicit false

namespace MixedSiegelBounds.J
open SiegelModularVarieties MixedSiegelCaseAssembly

theorem cutHsPolynomialIdentity (c : SubringMvPolynomialCondition_5) : SubringConditionUnivCondition :=
  OptimalSubvarieties.hFMembershipIdentity.cutHs (coefficientNormCount ⟨⟩) (submoduleFrame_3 ⟨⟩) (tUConditionSubmoduleFrame ⟨⟩) N.polynomialIdentity_11 coefficientNormSubgroupRel c valueEqZero_24.alg valueEqZero_24.jumpImpl valueEqZero_24.jt hcSubalgebra

end MixedSiegelBounds.J
