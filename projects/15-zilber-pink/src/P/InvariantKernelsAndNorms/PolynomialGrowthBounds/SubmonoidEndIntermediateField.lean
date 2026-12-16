import P.InvariantKernelsAndNorms.SymplecticHeckeMatrices.ToRToBlocks

set_option autoImplicit false
namespace PureShimura.InvariantKernel.U
open W (IsStarProjectionCondition PrimeMatrixCondition)
def ContainsSpecialLinearSubmonoidEnd : Prop := ∀ g, SiegelModularVarieties.PrimesPminLogPminData fun M => ∀ D₀ n q p b c₁, IsStarProjectionCondition D₀ → ContainsSpecialLinearImpl D₀ → 0 < b → 0 < p → ArithmeticActionDenCondition g M b → ∃ c : ℕ,
  ∀ D ι r τ B 𝒥 Γ d k, IsStarProjectionCondition D → D.n ≤ n → PrimeMatrixCondition D₀ D ι B B → submonoidEnd_2 (g := g) D 1 r τ B q → intermediateFieldInProof D 1 τ p b 𝒥 → MatrixZModCondition D Γ B → d ≤ B →
    SubmoduleLiftCondition D 1 τ (fun _ => Γ) D.X d → ModelEmbZetaZetaData D τ M p b 𝒥 Γ B c₁ → MvPolynomialMemEvalIsPrimeData D τ M p b 𝒥 Γ B c 1 k
open MvPolynomial (eval) in
def SubmonoidEndIntermediateField_2 : Prop := ∀ g, SiegelModularVarieties.PrimesPminLogPminData fun M => ∀ (D : Dt) r τ B q p b 𝒥 Γ Y d, 0 < b → 0 < p → IsStarProjectionCondition D → submonoidEnd_2 (g := g) D 1 r τ B q →
  intermediateFieldInProof D 1 τ p b 𝒥 → ArithmeticActionDenCondition g M b → MatrixZModCondition D Γ Y → SubmoduleLiftCondition D 1 τ (fun _ => Γ) D.X d → let z := fun y => SiegelModularVarieties.spanBound (M * (3 * d)) (τ y)
  AnalyticAtInjectiveCondition_2 D.X z (W.existsFderivContDiff D) ∧ ∀ k f, mvPowerSeries_2 D Γ 1 (p * k) f → W.Int D.X Set.univ (2 * b * k) (fun y => f y / 𝒥 y ^ k) z ∧
    ∃ (i : ℕ) (P Q : MvPolynomial _ ℂ), P.IsHomogeneous (i + 2 * b * k) ∧ Q.IsHomogeneous i ∧ (∃ y ∈ D.X, eval (z y) Q ≠ 0) ∧
      ∀ y ∈ D.X, f y / 𝒥 y ^ k * eval (z y) Q = eval (z y) P
end PureShimura.InvariantKernel.U
