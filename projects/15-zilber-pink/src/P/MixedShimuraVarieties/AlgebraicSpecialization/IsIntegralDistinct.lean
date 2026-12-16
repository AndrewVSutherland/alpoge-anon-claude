import P.MixedShimuraVarieties.AlgebraicSpecialization.TopGoodCutEqnData
import P.MixedShimuraVarieties.AlgebraicSpecialization.MatrixConsSubring

set_option autoImplicit false

namespace MixedSiegelBounds.J
open SiegelModularVarieties MixedSiegelCaseAssembly

theorem isIntegralDistinct : SubringSubCondition_7 :=
  OptimalSubvarieties.ThetaGaloisOrbits.matrixConsSubring (coefficientNormCount ⟨⟩) (submoduleFrame_3 ⟨⟩) (tUConditionSubmoduleFrame ⟨⟩) (hscalarSubmoduleField ⟨⟩) (submoduleField_4 ⟨⟩) coefficientNormSubgroupRel subgroupRelFderivIdentity.alg subgroupRelFderivIdentity.mvPolynomialDivisibility_2

end MixedSiegelBounds.J
