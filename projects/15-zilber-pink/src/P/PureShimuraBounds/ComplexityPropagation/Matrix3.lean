import P.PureShimuraBounds.ComplexityPropagation.OfNatLeMono
import P.PureShimuraBounds.CanonicalModels.ExplicitConstantsFormCondition

set_option autoImplicit false
namespace PureShimuraBounds.ComplexityBounds
open PureShimura Matrix
variable {F : Sc}
theorem pderivGtMatrix (h : StarCondition_2 F) : MatrixLinearMapCondition F := h.1
theorem pderivGt (h : MatrixEncardCondition_2 F) : matrixInProof_72 F := h.1
theorem matrixInProof_903 (h : StarCondition_2 F) (D : Dt) (R : ℕ) (s : mvPowerSeries_3 D R) (m : W.IsStarProjectionCondition D) (c : ∃ g m, Nonempty (SymplecticEmbeddingZilberPink.UniformlyEncardCondition D.L D.y₀ g m)) : CanonicalModels.MvPolynomialSubmoduleSubgroupData D (F R) :=
  h.2 D R s m c
end PureShimuraBounds.ComplexityBounds
