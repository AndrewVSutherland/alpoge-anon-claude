import P.SiegelModularVarieties.AnalyticZeroLoci.ExistsRatNearIsAlgebraicRat
import P.SiegelModularVarieties.AnalyticZeroLoci.FunNegFunMul

set_option autoImplicit false
namespace PureShimuraBounds.Z.NormSqAddHasSumReTheory
theorem pow : NumberFieldSubfieldCondition := sumNeZero
theorem impInProof_2 : AnalyticAtPderivDivisibility := fun s i => (analyticAtEqDet s i).imp fun _ h => ⟨h.1.trans (finrankEqSubmodule (by omega) (by omega)), h.2⟩
theorem impInProof_4 : AnalyticAtInjectiveCondition_4 := mvPolynomialNeZero_3
end PureShimuraBounds.Z.NormSqAddHasSumReTheory
