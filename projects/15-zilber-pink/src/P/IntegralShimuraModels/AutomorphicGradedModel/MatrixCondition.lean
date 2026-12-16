import P.IntegralShimuraModels.AutomorphicGradedModel.DynamicalSetting
import P.IntegralShimuraModels.AutomorphicGradedModel.ContainsSpecialLinearRationalPoint
import P.PureShimuraVarieties.LieLattices.ExtMulVecLin

set_option autoImplicit false
noncomputable section
namespace PureShimura.HeckeFrobenius
open PureShimura.GradedRingModels PureShimura.GradedRingModels.subgroupInProof PureShimura.IntegralExpansions

def SubringFullConditionCondition : Prop := SubmoduleCharZeroCondition fun _ m V _ => ∀ A A', subringInProof m A' → m.Et V A' → A' ≤ A → A ≤ m.Γ → m.Et V A
def FullConditionMatrixCondition : Prop := MBImpl.FullCondition_2 → ValuationSubringAevalCondition → SubringFullConditionCondition → ValuationSubringPrimeCondition → ElimMvPolynomialCondition → ContainsSpecialLinearExistsSingle → matrixInProof_72 → ContainsSpecialLinearComapIdentity → SubmoduleCompletionCoprimeCondition → MeasurableSpaceMeasureCondition_2 → CoprimeSubalgebraConditionCondition_2 → CoprimeSubalgebraConditionCondition_3 → CoprimeSubalgebraConditionCondition → ValuationConditionLieCondition →
  ∀ S, matrixInProof_3.PrimeValuationSubringCondition_2 S → MulSemiringActionCarrier.MeasurableSpaceMeasureCondition_3 S
def MatrixCondition_37 : Prop := matrixInProof_3.NumberFieldFinrankCondition_2 → CoprimeLamCondition → ∀ S, matrixInProof_3.PrimeValuationSubringCondition_2 S → SpecialClosureComplexity.NumberFieldPrimeCondition S

end PureShimura.HeckeFrobenius
