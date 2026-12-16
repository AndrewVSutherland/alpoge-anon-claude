import P.MixedShimuraVarieties.AlgebraicSpecialization.TopGoodCutEqnData
import P.MixedShimuraVarieties.AlgebraicSpecialization.ValuationConditionSpanBoundCondition

set_option autoImplicit false

namespace MixedSiegelBounds.J
open SiegelModularVarieties MixedSiegelCaseAssembly

theorem existsInjective : K.ValuationConditionSpanBoundCondition := fun _ _ _ valuationLtOne _ _ hτ h0 =>
  (SiegelOptimalBounds.Q.gen (SiegelZilberPink.mvPolynomialInProof_62 ⟨⟩) (SiegelZilberPink.submoduleMatrix_39 ⟨⟩) (SiegelZilberPink.binaryPolynomial_2 ⟨⟩) (SiegelZilberPink.submoduleMatrix_42 ⟨⟩)
    (SiegelZilberPink.submoduleMatrixHselfUnfold_3 ⟨⟩) (SiegelZilberPink.coefficientNormHselfUnfold_3 ⟨⟩) valuationLtOne.maxIdentity valuationLtOne.overSpec hτ h0).imp
    fun _ h => ⟨h.1, h.2.1, h.2.2.1⟩

theorem cutExistsInjective : SubringMvPolynomialCondition_2 :=
  K.cutExistsInjective coefficientNormSubgroupRel SiegelOptimalBounds.sumMemSubmodule_2.cut existsInjective (powerSeriesCoefficientNorm_2 ⟨⟩) (coefficientNormInProof_13 ⟨⟩) (submoduleFrameMonoGood ⟨⟩) (submoduleMatrixSubmonoid ⟨⟩) (coefficientNormExistsInjective ⟨⟩)
    (coefficientNormSubmoduleMatrix ⟨⟩)

end MixedSiegelBounds.J
