import P.PureShimuraVarieties.LieLattices.CastEqOn
import P.InvariantKernelsAndNorms.PolynomialGrowthBounds.CoeNoIndex
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option synthInstance.maxHeartbeats 80000
set_option linter.all false
variable [PureShimuraBounds.SizeBounds.Sc]
set_option autoImplicit false
noncomputable section
namespace PureShimura.W
open Matrix Complex Filter Topology
open PureShimura.AutomorphicForms (StarCastGtCondition cardEqT)
variable (D : Dt)
def MatrixSubringCondition_19 : Prop := ∀ n, PureShimuraBounds.SizeBounds.matrixInProof_7 (PureShimuraBounds.SizeBounds.subringInProof_5 n) (PureShimuraBounds.SizeBounds.mvPolynomialInProof_3 16) PureShimuraBounds.SizeBounds.subringInProof_5 fun (c : ℕ) => ∀ D : Dt, D.n ≤ n → ∀ t k f (r : ℝ), StarCastGtCondition D t → t * t = 1 → D.OpensDifferentiableAtToMulData f → 0 < k → 0 ≤ r →
  (∀ y ∈ subgroupRingAut D t, idealEqLog D k f y ≤ 1) → ∀ x ∈ subgroupRingAut D t, ∀ y ∈ subgroupRingAut D t, submoduleResidueField D r x y → |idealEqLog D k f x - idealEqLog D k f y| ≤ c * k * r
theorem MatrixSubringCondition_19.toLexIdentity : MatrixSubringCondition_19  → AnalyticOnNhdSubringCondition  := by
  repeat' first | exact id | refine forall_imp fun _ => ?_ | refine PureShimuraBounds.SizeBounds.matrixInProof_7.sumMemMulCommMem fun _ => ?_ | refine Exists.imp fun _ => ?_ | refine And.imp ?_ ?_
instance MatrixSubringCondition_19.coe : Coe (MatrixSubringCondition_19 ) (AnalyticOnNhdSubringCondition ) := ⟨MatrixSubringCondition_19.toLexIdentity⟩
end PureShimura.W
