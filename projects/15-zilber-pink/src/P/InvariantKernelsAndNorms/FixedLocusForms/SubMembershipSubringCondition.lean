import P.InvariantKernelsAndNorms.FixedLocusForms.SpanDifferentiableOn

set_option autoImplicit false
namespace PureShimura.FixedLocusForms
open W (IsStarProjectionCondition PrimeMatrixCondition aevalIff_2 RankMatrixCondition Int)
def SubMembershipSubringCondition : Prop := ∀ (D D' : Dt) p (N X : ℕ), IsStarProjectionCondition D → IsStarProjectionCondition D' → PrimeMatrixCondition D' D p N X → ∃ j : MatrixMvPolynomialCondition D'.n ℝ → ℂ, D'.OpensDifferentiableAtToMulData j ∧
  (∀ M M' w f, 3 ∣ M → (∀ γ' ∈ D'.subMembership M', ∃ γ ∈ D.subMembership M, InvariantKernel.isAlgebraicIff γ * p = p * InvariantKernel.isAlgebraicIff γ') → D.subringInProof_4 M w f →
    D'.subringInProof_4 M' (D.n / D'.n * w) fun y => j y ^ w * f (aevalIff_2 p y)) ∧ ∀ M w r (z : MatrixMvPolynomialCondition D.n ℝ → Fin r → ℂ) Δ M' k f, RankMatrixCondition D M w z Δ →
      0 < M' → D'.subringInProof_4 M' (D.n / D'.n * w * k) f → Int D'.X Set.univ k f fun y => j y ^ w • z (aevalIff_2 p y)
end PureShimura.FixedLocusForms
