import P.InvariantKernelsAndNorms.FixedLocusForms.DetSubMembershipCondition
import P.InvariantKernelsAndNorms.PolynomialGrowthBounds.CoeNoIndex
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option synthInstance.maxHeartbeats 80000
set_option linter.all false
variable [PureShimuraBounds.SizeBounds.Sc]
set_option autoImplicit false
namespace PureShimura.FixedLocusForms
open W (IsStarProjectionCondition PrimeMatrixCondition)
def MatrixSubringCondition_29 : Prop := ∀ n, PureShimuraBounds.SizeBounds.matrixInProof_7 (PureShimuraBounds.SizeBounds.subringInProof_5 n) (PureShimuraBounds.SizeBounds.mvPolynomialInProof_3 16) PureShimuraBounds.SizeBounds.subringInProof_5 fun (c : ℕ) => ∀ (D D' : Dt) p (N : ℕ), D.n ≤ n → IsStarProjectionCondition D → IsStarProjectionCondition D' → PrimeMatrixCondition D' D p N N → |(isKillingDistinct D'.L ℤ).det| ≤ N →
  ∃ q, 0 < q ∧ q ≤ (N + 2) ^ c ∧ ∀ M, ∀ γ' ∈ D'.subMembership (M * q), ∃ γ ∈ D.subMembership (3 * M), InvariantKernel.isAlgebraicIff γ * p = p * InvariantKernel.isAlgebraicIff γ'
theorem MatrixSubringCondition_29.toLexIdentity : MatrixSubringCondition_29  → DetSubMembershipCondition  := by
  repeat' first | exact id | refine forall_imp fun _ => ?_ | refine PureShimuraBounds.SizeBounds.matrixInProof_7.sumMemMulCommMem fun _ => ?_ | refine Exists.imp fun _ => ?_ | refine And.imp ?_ ?_
instance MatrixSubringCondition_29.coe : Coe (MatrixSubringCondition_29 ) (DetSubMembershipCondition ) := ⟨MatrixSubringCondition_29.toLexIdentity⟩
end PureShimura.FixedLocusForms
