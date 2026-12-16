import P.MixedShimuraVarieties.AlgebraicSpecialization.TopGoodCutEqnData
import P.MixedShimuraVarieties.AlgebraicSpecialization.DerivationMulIdentityCondition
import P.MixedShimuraVarieties.MixedLieSubalgebras.CanonicalHeights

set_option autoImplicit false

namespace MixedSiegelBounds.J
open SiegelModularVarieties MixedSiegelCaseAssembly

theorem evalEqZero (h : SubringLieCondition) : SubringLieCondition_5 := S.mulBoundInProof_53 (submoduleFrame_3 ⟨⟩) (coefficientNormSubmoduleMatrix ⟨⟩) (submoduleMatrixCoefficientNorm_6 ⟨⟩) coefficientNormSubgroupRel h

theorem size (g M r : ℕ) (𝔲 : OptimalSubvarieties.Sub r) (D : OptimalSubvarieties.distLeAdd g r M 𝔲) (R : ℕ) (l : subringInProof 9 g M) (f : repEqTop g r M R) :
    D.EncArrTopEncData (OptimalSubvarieties.detEqUniv g r) (SiegelOptimalBounds.E 9 R) :=
  OptimalSubvarieties.PolynomialBounds.aMembershipSubalgebra (coefficientNormCount ⟨⟩) (submoduleFrame_3 ⟨⟩) D (f.factorialBound l).1 (f.factorialBound l).2.1 (f.factorialBound l).2.2.1

end MixedSiegelBounds.J
