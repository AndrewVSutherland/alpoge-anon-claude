import P.MixedShimuraVarieties.AlgebraicSpecialization.TopGoodCutEqnData
import P.SiegelModularVarieties.TangentSpaceHeights.GoodTop

set_option autoImplicit false

namespace MixedSiegelBounds.J
open SiegelModularVarieties MixedSiegelCaseAssembly

theorem hb (e : SubringMvPolynomialCondition_2) : SubringConditionMvPolynomial_2 :=
  ThetaHeightBounds.hbnImpl (schemeSettingCoefficientNorm ⟨⟩) (allDataSubmoduleMatrix ⟨⟩) (idealConditionAllData ⟨⟩) (idealCondition_2 ⟨⟩) (allDataDenSym ⟨⟩) (denSymAllData ⟨⟩)
    (coefficientNormInProof_16 ⟨⟩) (coefficientNormInProof_23 ⟨⟩) (coefficientNormInProof_13 ⟨⟩) (coefficientNormSubmoduleMatrix ⟨⟩) (submoduleMatrixCoefficientNorm_6 ⟨⟩) (submoduleField_4 ⟨⟩)
    coefficientNormSubgroupRel valueEqZero_24.good e arithmeticPointsSubgroupRel polySubmoduleCompletion fderivIdentity

end MixedSiegelBounds.J
