import P.MixedShimuraVarieties.AlgebraicSpecialization.IdealProdImage
import P.MixedShimuraVarieties.AlgebraicSpecialization.CutExistsInjective
import P.MixedShimuraVarieties.AlgebraicSpecialization.Alg

set_option autoImplicit false

namespace MixedSiegelBounds.J
open SiegelModularVarieties MixedSiegelCaseAssembly

theorem sumMemSubmodule_2 : TopGoodCutEqnData := idealProdImage cutExistsInjective htsImpl

theorem residueIdentity : SubringConditionCondition := haveIConnAlg sumMemSubmodule_2

theorem rootInProof_2 : SubMembershipSubgroupCondition_2 ∧ SubMembershipSubgroupCondition_4 := schemeSettingTop sumMemSubmodule_2

end MixedSiegelBounds.J
