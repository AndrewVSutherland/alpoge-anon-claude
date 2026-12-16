import P.InvariantKernelsAndNorms.PolynomialGrowthBounds.SubmonoidEndIntermediateField
import P.InvariantKernelsAndNorms.PolynomialGrowthBounds.CoeNoIndex
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option synthInstance.maxHeartbeats 80000
set_option linter.all false
variable [PureShimuraBounds.SizeBounds.Sc]
set_option autoImplicit false
namespace PureShimura.InvariantKernel.U
open W (IsStarProjectionCondition PrimeMatrixCondition)
open MvPolynomial (eval) in
def MvPolynomialSubringCondition_12 : Prop := ∀ g, PureShimuraBounds.SizeBounds.PrimesPminLogPminData (PureShimuraBounds.SizeBounds.mvPolynomialInProof_3 56) (PureShimuraBounds.SizeBounds.subringInProof_5 g) fun M => ∀ (D : Dt) r τ B q p b 𝒥 Γ Y d, 0 < b → 0 < p → IsStarProjectionCondition D → submonoidEnd_2 (g := g) D 1 r τ B q →
  intermediateFieldInProof D 1 τ p b 𝒥 → ArithmeticActionDenCondition g M b → MatrixZModCondition D Γ Y → SubmoduleLiftCondition D 1 τ (fun _ => Γ) D.X d → let z := fun y => SiegelModularVarieties.spanBound (M * (3 * d)) (τ y)
  AnalyticAtInjectiveCondition_2 D.X z (W.existsFderivContDiff D) ∧ ∀ k f, mvPowerSeries_2 D Γ 1 (p * k) f → W.Int D.X Set.univ (2 * b * k) (fun y => f y / 𝒥 y ^ k) z ∧
    ∃ (i : ℕ) (P Q : MvPolynomial _ ℂ), P.IsHomogeneous (i + 2 * b * k) ∧ Q.IsHomogeneous i ∧ (∃ y ∈ D.X, eval (z y) Q ≠ 0) ∧
      ∀ y ∈ D.X, f y / 𝒥 y ^ k * eval (z y) Q = eval (z y) P
theorem MvPolynomialSubringCondition_12.toLexIdentity : MvPolynomialSubringCondition_12  → SubmonoidEndIntermediateField_2  := by
  repeat' first | exact id | refine forall_imp fun _ => ?_ | refine PureShimuraBounds.SizeBounds.matrixInProof_7.sumMemMulCommMem fun _ => ?_ | refine Exists.imp fun _ => ?_ | refine And.imp ?_ ?_
instance MvPolynomialSubringCondition_12.coe : Coe (MvPolynomialSubringCondition_12 ) (SubmonoidEndIntermediateField_2 ) := ⟨MvPolynomialSubringCondition_12.toLexIdentity⟩
end PureShimura.InvariantKernel.U
