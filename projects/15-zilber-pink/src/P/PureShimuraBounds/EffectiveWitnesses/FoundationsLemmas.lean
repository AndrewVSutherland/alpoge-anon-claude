import P.PureShimuraBounds.EffectiveWitnesses.DifferentiableOnMetricCondition
import P.PureShimuraBounds.EffectiveWitnesses.SubalgebraCondition
import P.PureShimuraBounds.EffectiveWitnesses.PolynomialNatDegreeCondition
import P.PureShimuraBounds.CanonicalModels.ValSpan

set_option autoImplicit false
namespace PureShimuraBounds.J
open PureShimura
variable {F : Sc} {S : EvenAevalIdentityValuationData}
theorem conclusionInProof_7 (h : ComplexityBounds.MatrixSubalgebraCondition_3 F) : CanonicalModels.MatrixSubalgebraCondition_2 F := fun D R s => let ⟨m, _, E, π, ι, a, b, _⟩ := h D R s; ⟨m, E, π, ι, a, b⟩
end PureShimuraBounds.J
