import P.MixedShimuraVarieties.AlgebraicSpecialization.AddPosCard
import P.MixedShimuraVarieties.AlgebraicSpecialization.RedFinrankIdentity

set_option autoImplicit false

namespace MixedSiegelBounds.J
open SiegelModularVarieties MixedSiegelCaseAssembly

theorem prodImage : OptimalSubvarieties.ThetaGaloisOrbits.ContainsSpecialLinearSubCondition :=
  OptimalSubvarieties.ThetaGaloisOrbits.G.redFinrankIdentity (frameInProof_61 ⟨⟩) (hselfUnfold_2 ⟨⟩) (mvPolynomialAllData ⟨⟩) (OptimalSubvarieties.EffectiveLieBounds.existsValuationSubringMatrix) (hcSubalgebra) (MumfordTateBounds.leRfl_6
    (hselfUnfold_2 ⟨⟩) coefficientNormSubmodule) (cardFactorialCoefficientNorm.2.2.2.2.2.1) (coefficientNormSubmodule) (impInProof_15)

end MixedSiegelBounds.J
