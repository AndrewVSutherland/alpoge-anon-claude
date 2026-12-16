import P.MixedShimuraVarieties.MixedShimuraData.ConjOfAssociativeAlgebra

set_option autoImplicit false
noncomputable section
namespace OptimalSubvarieties.JacobiForms
open Matrix Complex SiegelModularVarieties MvPolynomial
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r : ℕ}

def ForAllDataCondition_2 : Prop := UnivSubgroupCondition ForAllDataInProof → SubgroupAevalIdentityCondition

end OptimalSubvarieties.JacobiForms
