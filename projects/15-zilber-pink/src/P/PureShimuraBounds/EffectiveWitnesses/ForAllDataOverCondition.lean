import P.PureShimuraBounds.EffectiveWitnesses.SubalgebraCondition
import P.PureShimuraBounds.EffectiveWitnesses.SubmoduleIsHomogeneousCondition
import P.PadicFrobeniusMethod.FrobeniusEigenvalues.PostCarrier

set_option autoImplicit false
noncomputable section
namespace PureShimuraBounds.X
open PureShimura
variable (F : ℕ → ℕ) (S : EvenAevalIdentityValuationData)
def MvPolynomialExpCondition := MatrixCondition_15 F NumberFieldFullCondition.algAlg
def submoduleInProof_61 : Prop := ∀ D n R, ComplexityBounds.PlaceValuationIdentityCondition R D → D.n ≤ n → n ≤ R → NumberFieldFullCondition.submoduleInProof_61 S D n (F R)
def topPrime := UniformBoundsGeneralPosition_2 F (NumberFieldFullCondition.LogDetBoundCondition S)
def TopPrimeCondition_3 : Prop := ∀ D R, mvPowerSeries_3 D R → Top.CastAddCondition D → InvariantKernel.PlaceValuationIdentityCondition D → ComplexityBounds.PlaceValuationIdentityCondition (F R) D
def ForAllDataOverCondition : Prop := ∀ D R (r₀ : ℕ) [Fact r₀.Prime], mvPowerSeries_3 D R → Top.CastAddCondition D → 2 < r₀ → r₀ ≤ R → EffectiveWitnesses.PostCarrier S D (F R) r₀
end PureShimuraBounds.X
