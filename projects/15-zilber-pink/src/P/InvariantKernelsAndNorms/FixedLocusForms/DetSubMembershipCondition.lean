import P.InvariantKernelsAndNorms.FixedLocusForms.SpanDifferentiableOn

set_option autoImplicit false
namespace PureShimura.FixedLocusForms
open W (IsStarProjectionCondition PrimeMatrixCondition)
def DetSubMembershipCondition : Prop := ∀ n, ∃ c : ℕ, ∀ (D D' : Dt) p (N : ℕ), D.n ≤ n → IsStarProjectionCondition D → IsStarProjectionCondition D' → PrimeMatrixCondition D' D p N N → |(isKillingDistinct D'.L ℤ).det| ≤ N →
  ∃ q, 0 < q ∧ q ≤ (N + 2) ^ c ∧ ∀ M, ∀ γ' ∈ D'.subMembership (M * q), ∃ γ ∈ D.subMembership (3 * M), InvariantKernel.isAlgebraicIff γ * p = p * InvariantKernel.isAlgebraicIff γ'
end PureShimura.FixedLocusForms
