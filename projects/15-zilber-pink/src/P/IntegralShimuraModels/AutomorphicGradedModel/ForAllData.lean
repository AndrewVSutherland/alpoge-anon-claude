import P.IntegralShimuraModels.AutomorphicGradedModel.MvPolynomialAevalCondition
import P.IntegralShimuraModels.AutomorphicGradedModel.MatrixCondition

set_option autoImplicit false
namespace PureShimura.IsLeastCondition
def MatrixSubmoduleCondition_2 : Prop := Nonempty EvenAevalIdentityValuationData
def ForAllDataInProof : Prop := (∀ S, matrixInProof_3.PrimeValuationSubringCondition_2 S) ∧ (∀ S, matrixInProof_3.ContainsSpecialLinearIntermediate S) ∧ (∀ S, matrixInProof_3.IsIntegralComapCondition S) ∧ (∀ S, SpecialClosureComplexity.NumberFieldPrimeCondition S)
end PureShimura.IsLeastCondition
