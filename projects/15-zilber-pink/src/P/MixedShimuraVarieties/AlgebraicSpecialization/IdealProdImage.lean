import P.MixedShimuraVarieties.AlgebraicSpecialization.IdealMembershipSize
import P.MixedShimuraVarieties.AlgebraicSpecialization.Ideal
import P.MixedShimuraVarieties.AlgebraicSpecialization.ProdImage

set_option autoImplicit false

namespace MixedSiegelBounds.J
open SiegelModularVarieties MixedSiegelCaseAssembly

theorem idealProdImage (e : SubringMvPolynomialCondition_2) (t : SubringLieCondition) : TopGoodCutEqnData := idealMembershipSize e t idealInProof prodImage

end MixedSiegelBounds.J
