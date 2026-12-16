import P.PureShimuraBounds.PolydiscPointCounting.Over
import P.PureShimuraBounds.AlgebraicPointConditions.ExplicitConstantsFormCondition

set_option autoImplicit false
noncomputable section
namespace PureShimuraBounds.G
open PureShimura

def ContainsSpecialLinearMinpoly : Prop := ∀ (D : Dt) R, ContainsSpecialLinearImpl R → MatrixDerivationCondition D.L R → ∀ U y X, D.IntegralIdentityLogCondition U y → D.minpolyIdentity U y ≤ D.sd y → AdelicGaloisAction.SubmoduleSpanCondition U X →
  AdelicGaloisAction.SubmoduleSpanCondition (D.subDep y) ((X + 2) ^ A 9 R)
def AddSubgroupMatrixCondition_2 : Prop := AdelicGaloisAction.UniformBoundsCondition fun D D' E e => ∀ R, ContainsSpecialLinearImpl R → E.n ≤ R → ∀ (G : CoeffConstantZeroCondition E.n) (X : ℕ), AdelicGaloisAction.SubmoduleSpanCondition G X → (∀ b, AdelicGaloisAction.degreeOfEqMinpoly e 0 b ∈ G → b = 0) →
  ∃ N : ℕ, 0 < N ∧ N ≤ (X + 2) ^ A 9 R ∧ ∀ (a : MatrixMvPolynomialCondition D.n ℤ) (b : MatrixMvPolynomialCondition D'.n ℚ), AdelicGaloisAction.degreeOfEqMinpoly e (zeroLocusGt a) b ∈ G → ∃ t, (N : ℚ) • b = zeroLocusGt t
def PtsCardCarrierCondition : Prop := ∀ n (L : LieLattice n), ∀ J ∈ pts L, ∀ J' ∈ hermitianDomain L J, ∀ M R r (θ' : Fin r → FrameMatrix L J' → ℂ) ζ k,
  ModelInProof L J' θ' M R ζ → ComputableNumberFieldCondition_3 L J' θ' M ζ k → ∃ θ : Fin r → FrameMatrix L J → ℂ, ModelInProof L J θ M R ζ ∧ ComputableNumberFieldCondition_3 L J θ M ζ k
def HImageDisjointAckConditionCondition : Prop := PureShimuraBounds.F.IntermediateFieldAdjoinCondition_6 → PureShimuraBounds.F.SequenceOfBlowupsSubmoduleCondition → ContainsSpecialLinearMinpoly → AddSubgroupMatrixCondition_2 → PtsCardCarrierCondition → ∀ F, ContainsSpecialLinearAckMinpolyData F → AlgebraicNumbersIsAlgebraicCondition F → GroundNumberFieldCondition

end PureShimuraBounds.G
