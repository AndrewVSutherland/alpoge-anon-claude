import P.MixedShimuraVarieties.MixedShimuraBounds.SubmoduleCompletionCondition
import P.PureShimuraBounds.CanonicalModels.ExplicitConstantsFormCondition
import P.SiegelSubdomainBounds.SubdomainZilberPink.VanishingIdealLie

set_option autoImplicit false
noncomputable section
namespace PureShimuraBounds.MatrixNatCastNatAbsTheory
open PureShimura Matrix
open SiegelModularVarieties (Pt matrixSymplecticGroup pNeEval spanBound CoreCondition ofRealIdentity)
open SiegelOptimalBounds (E ValuationCondition)
open PureShimuraBounds.B (ArithmeticActionSubmoduleCondition IsNeronIsProperCondition)
open PureShimura.InvariantKernel (submonoidEnd_2 traceLeMul)
open Module (finrank)
def inrInl {g : ℕ} (τ : Pt g) (N : ℕ) : Prop := τ ∈ pNeEval g ∧ ∃ U : Set (matrixSymplecticGroup g ℤ), (∀ A ∈ U, (∀ A' ∈ U, A * A' = A' * A) ∧
  ofRealIdentity τ * A.map Int.cast = A.map Int.cast * ofRealIdentity τ ∧ traceLeMul A ≤ N) ∧ ofRealIdentity τ ∈ Submodule.span ℝ ((fun A => A.map Int.cast) '' U)
def SubMembershipValuationCondition_2 : Prop := ∀ g M, 0 < M → SiegelOptimalBounds.subMembership g ∣ M → ValuationCondition g M (E 90 M) ∧ SiegelOptimalBounds.SubalgebraSubIffCondition_2 g M (E 90 M)
def ValuationConditionInrInlCondition : Prop := ∀ g M b, ValuationCondition g M b → SiegelOptimalBounds.SubalgebraSubIffCondition_2 g M b → ∃ c ≤ A 30 b, ∀ (τ : Pt g) N, inrInl τ N →
  ∃ k, SiegelModularVarieties.MumfordTateBounds.subalgebraInProof M k τ ∧ finrank ℚ k ≤ (N + 2) ^ c ∧ SiegelModularVarieties.MumfordTateBounds.DerivationMvPolynomialCondition M k τ ((N + 2) ^ c)
def IntermediateFieldContainsSpecial : Prop := ∀ R (k : IntermediateField ℚ ℂ) z, ContainsSpecialLinearImpl R → FiniteDimensional ℚ k → finrank ℚ k ≤ R → z ∈ k → W.PowLePowRightOneLeTwoCondition R z → IsAlgebraicSubringCondition (A 3 R) z
def SubmonoidEndIntermediateField_5 : Prop := ∀ g M 𝒯, SiegelModularVarieties.MatrixZModCondition g M 𝒯 → ∀ (D : Dt) r τ B q p b 𝒥, W.IsStarProjectionCondition D → submonoidEnd_2 (g := g) D 1 r τ B q → InvariantKernel.intermediateFieldInProof D 1 τ p b 𝒥 →
  ∀ Γ Y k f, InvariantKernel.MatrixZModCondition D Γ Y → InvariantKernel.mvPowerSeries_2 D Γ 1 (p * k) f → ∃ C : ℝ, ∀ y ∈ D.X, ‖f y‖ ≤ C * ‖InvariantKernel.fderivEqAdd D τ M b 𝒥 y‖ ^ k
def CoreConditionArithmeticAction_2 : Prop := B.FinrankConditionDimCondition fun D g _ c R => ArithmeticActionSubmoduleCondition g R → ∀ τ, B.KInProof c τ → ∃ N, 0 < N ∧ N ≤ E 20 R ∧ ∀ M, 0 < M → 3 ∣ M → ∀ δ : SiegelModularVarieties.submoduleAddSubmonoid g,
  CoreCondition (N * M) δ.1 1 → ∀ x ∈ D.X, ∀ x' ∈ D.X, τ x' = SiegelModularVarieties.arithmeticActionImpl δ.1 (τ x) → ∃ γ ∈ D.subMembership M, IsNeronIsProperCondition τ γ δ
def FiniteDimensionalFinrankCondition_2 : Prop := B.FinrankConditionDimCondition fun D _ _ c R => ∀ τ, B.KInProof c τ → ∀ y, CanonicalModels.subgroupEquiv_3 D R y → inrInl (τ y) (A 30 R)
def SubringCharZeroCondition (F : ℕ → ℕ) : Prop := ∀ D R, mvPowerSeries_3 D R → W.IsStarProjectionCondition D → (∃ g m, Nonempty (SymplecticEmbeddingZilberPink.UniformlyEncardCondition D.L D.y₀ g m)) → CanonicalModels.MvPolynomialSubmoduleSubgroupData D (F R)
def SubmoduleMatrixBaseCondition_2 : Prop := ∀ F, submoduleCompletion F → ComplexityBounds.PtsCondition F → ComplexityBounds.SubringCharZeroCondition F → SubringCharZeroCondition (casesZero F)
def SubmoduleCompletionCondition_4 : Prop := B.ValuationConditionLieCondition → B.CardConditionSubmonoidEndCondition_2 → B.SubmonoidEndCardConditionCondition → B.ContainsSpecialLinearCardCondition → B.SubmonoidEndIntermediateField_3 → B.CardFactorialCondition → SubMembershipValuationCondition_2 → ValuationConditionInrInlCondition → IntermediateFieldContainsSpecial → SubmonoidEndIntermediateField_5 → CoreConditionArithmeticAction_2 → FiniteDimensionalFinrankCondition_2 →
  ∀ F, submoduleCompletion F → CanonicalModels.ValCondition_5 (casesZero F)
end PureShimuraBounds.MatrixNatCastNatAbsTheory
