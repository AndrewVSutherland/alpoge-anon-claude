import P.PureShimuraBounds.AlgebraicPointConditions.HImageDisjoint
import P.PureShimuraBounds.AlgebraicPointConditions.ExplicitConstantsFormCondition

set_option autoImplicit false
noncomputable section
namespace PureShimuraBounds.U
open PureShimura PureShimura.Dt MvPolynomial
open SiegelOptimalBounds (MvPolynomialEvalCondition_5)

def HImageDisjointCondition : Prop := ∀ F, ContainsSpecialLinearAckMinpolyData F → ∀ (D : Dt) (C : D.BaseBaseIsAlgebraicYData) R, mvPowerSeries_3 D R → SubfieldExplicitInequalities C → ClosedConditionDimCondition_3 D (C.θ 3) fun d => casesZero F (d + R)
def HImageDisjointFrameCondition : Prop := submoduleBinaryPolynomial → ModelAlgebraicNumbersCondition → SubringContainsSpecialLinear_3 → hImageDisjoint → PureShimuraBounds.F.IntermediateFieldAdjoinCondition_6 → PureShimuraBounds.F.SequenceOfBlowupsSubmoduleCondition → HImageDisjointCondition
def FrameContainsSpecialLinearCondition : Prop := ∀ (D : Dt) (C : D.BaseBaseIsAlgebraicYData) b (c : ℕ → ℕ) (r : ℕ) (θ' : Fin r → FrameMatrix D.L D.y₀ → ℂ) ζ a, ContainsSpecialLinearImpl b → matrixInProof_2 C 3 b → a ≤ b → Monotone c →
  ModelInProof D.L D.y₀ θ' 3 b ζ → PureShimuraBounds.F.subgroupInProof D (C.θ 3) θ' ζ a → (∀ δ V, MvPolynomialEvalCondition_5 D.X (C.θ 3) Set.univ δ V → NcardDimCondition D (C.θ 3) Set.univ (c δ) V) →
  OptimalBound D.L D.y₀ (congruenceSubgroup D.L D.y₀ 3) fun δ => A 1 (c δ + b)
def idealInProof_10 : Prop := ∀ n (L : LieLattice n), ∀ J ∈ pts L, ∀ Λ Γ i (c : ℕ → ℕ), ContainsSpecialLinearImpl i → Index L J Λ i → Index L J Γ i → Monotone c →
  OptimalBound L J Λ c → OptimalBound L J Γ fun δ => A 1 (c (A 1 (δ + i)) + i)
def ExplicitConstantsFormCondition : Prop := HImageDisjointCondition → SubringContainsSpecialLinear_4 → FrameContainsSpecialLinearCondition → idealInProof_10 → PtsCardCarrierCondition → ∀ F, ContainsSpecialLinearAckMinpolyData F → AlgebraicNumbersIsAlgebraicCondition F → EffectiveBound

end PureShimuraBounds.U
