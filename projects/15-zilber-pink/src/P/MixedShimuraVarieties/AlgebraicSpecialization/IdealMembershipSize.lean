import P.MixedShimuraVarieties.AlgebraicSpecialization.LogLeFinrank
import P.MixedShimuraVarieties.AlgebraicSpecialization.RBoundContainsSpecialLinear
import P.MixedShimuraVarieties.AlgebraicSpecialization.ExistsIsAlgebraicFieldIntermediate
import P.MixedShimuraVarieties.AlgebraicSpecialization.IsIntegralDistinct
import P.MixedShimuraVarieties.AlgebraicSpecialization.IdealMembership
import P.MixedShimuraVarieties.AlgebraicSpecialization.CutHsPolynomialIdentity
import P.MixedShimuraVarieties.AlgebraicSpecialization.SizeSub
import P.MixedShimuraVarieties.AlgebraicSpecialization.Good
import P.MixedShimuraVarieties.AlgebraicSpecialization.TopEqAlg

set_option autoImplicit false

namespace MixedSiegelBounds.J
open SiegelModularVarieties MixedSiegelCaseAssembly

theorem idealMembershipSize (e : SubringMvPolynomialCondition_2) (t : SubringLieCondition) (s : SubringSubCondition_6) (n : OptimalSubvarieties.ThetaGaloisOrbits.ContainsSpecialLinearSubCondition) : TopGoodCutEqnData :=
  ⟨K.topEqAlg, e, logLeFinrank, cutHsPolynomialIdentity logLeFinrank, hb e, idealMembership n e, rBoundContainsSpecialLinear, s, evalEqZero t, isIntegralDistinct, existsIsAlgebraicFieldIntermediate, size⟩

end MixedSiegelBounds.J
