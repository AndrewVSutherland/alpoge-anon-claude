import P.InvariantKernelsAndNorms.FixedLocusForms.RedDvdMulLeft
import P.InvariantKernelsAndNorms.PolynomialGrowthBounds.CoeNoIndex
import P.InvariantKernelsAndNorms.PolynomialGrowthBounds.ForallImpCoe5
import P.InvariantKernelsAndNorms.FixedLocusForms.ForallImpSynthInstance
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option synthInstance.maxHeartbeats 80000
set_option linter.all false
variable [PureShimuraBounds.SizeBounds.Sc]
set_option autoImplicit false
noncomputable section
namespace PureShimura.FixedLocusForms.MatrixPosDefCondition
open Matrix Complex PureShimura.L PureShimura.InvariantKernel PureShimura.InvariantKernel.A
open W (subgroupInProof_4 IsStarProjectionCondition PrimeMatrixCondition aevalIff_2 RankMatrixCondition Int)
open AutomorphicForms (BasisAevalIdentityCondition adjoinEqA SubmoduleCondition)
open AutomorphicForms.P (mvPolynomialEqSum)
open N (IsUnitCondition ComapIdentitySubmoduleCondition)
open Z.submonoidCondition (idealIdentity_7 ofRealInProof ofRealInProof_2)
variable {H D : Dt} {φ : Matrix (Fin D.n) (Fin H.n) ℚ} {N X : ℕ}
variable (s' : IsStarProjectionCondition H) (s : IsStarProjectionCondition D) (b : PrimeMatrixCondition H D φ N X)
include s' s b
omit s' s b
variable (cn : BasisAevalIdentityCondition) (k : ModelClosedConditionCondition) (withLpEqStar : SubsemiringDepCoprimeCondition) (red : SubmoduleIsHomogeneousCondition) (submoduleInProof_37 : F.RelBoundSubmoduleSubmoduleCondition) (subringInProof_501 : AutomorphicForms.SubalgebraCastGtCondition) (bp : AutomorphicForms.SubmoduleSubmoduleSubringCondition) (sl : AutomorphicForms.MinpolyIdentitySliceCondition) (matrixInProof_30 : AutomorphicForms.IsCompactIsOpenCondition)
  (fg : SubringCondition_3) (existsInjectiveIdealSpan : MatrixSubringCondition_29)
include cn k withLpEqStar red submoduleInProof_37 subringInProof_501 bp sl matrixInProof_30 fg existsInjectiveIdealSpan
theorem instMaxRed : MatrixSubringCondition_26 := fun n => (existsInjectiveIdealSpan n).instMaxInProof fun _ l D H φ N a s s' b d => by
  obtain ⟨q, q0, q1Impl, t⟩ := l D H φ N a s s' b d
  obtain ⟨j, j1Impl, j2Impl, hValuationSubringGtPowerSeries, hPowerSeriesGt⟩ := univGtAevalIff cn k withLpEqStar red submoduleInProof_37 subringInProof_501 bp sl matrixInProof_30 fg existsInjectiveIdealSpan D H φ N N s s' b
  exact ⟨q, j, q0, q1Impl, j2Impl, j1Impl, fun M w f F => hValuationSubringGtPowerSeries _ _ w f (dvd_mul_right 3 M) (t M) (AlgebraicCoordinates.K.subringInProof_38 F (dvd_mul_left _ _)), hPowerSeriesGt⟩
end PureShimura.FixedLocusForms.MatrixPosDefCondition
