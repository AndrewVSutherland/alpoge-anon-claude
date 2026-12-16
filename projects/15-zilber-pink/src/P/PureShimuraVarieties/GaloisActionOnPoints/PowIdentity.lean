import P.PureShimuraVarieties.GaloisActionOnPoints.FContractibleSpace
import P.PureShimuraVarieties.GaloisActionOnPoints.CardLinearIndependentCondition

set_option autoImplicit false
namespace PureShimura.GaloisActionOnPoints.IsHomogeneousXEvalXTheory

theorem powIdentity_2 (h : AutomorphicForms.IntermediateFieldAdjoinCondition.CardLinearIndependentCondition) : BSImpl := fun D M k M0 M3Impl mvPolynomialInProof => by
  obtain ⟨r, θ, 𝒯, ⟨a, b, _, ⟨j, rfl⟩, c, d⟩, e⟩ := h D M k M0 M3Impl mvPolynomialInProof
  exact ⟨j, r, θ, ⟨𝒯, e, a⟩, c, fun i => mul_one (k * j) ▸ (d 1 _).2 ⟨_, MvPolynomial.isHomogeneous_X ℂ i, fun _ _ =>
    (MvPolynomial.eval_X i).symm⟩, b, fun j f => (d j f).1⟩

end PureShimura.GaloisActionOnPoints.IsHomogeneousXEvalXTheory
