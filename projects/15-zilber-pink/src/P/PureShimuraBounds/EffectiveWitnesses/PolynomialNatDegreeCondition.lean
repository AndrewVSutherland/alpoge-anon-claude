import P.PureShimuraBounds.EffectiveWitnesses.LieTop
import P.IntegralShimuraModels.AutomorphicGradedModel.DynamicalSetting
import P.PadicFrobeniusMethod.FrobeniusEigenvalues.SubgroupZModModelCondition

set_option autoImplicit false
noncomputable section
namespace PureShimuraBounds.ComplexityBounds
open PureShimura Matrix
open PureShimura.W (aevalIff_2 IsStarProjectionCondition)
theorem submoduleIff_15 {σ K : Type} [Fintype σ] [Field K] {R : ℕ} {x : σ → K} : MvPolynomialMatrixCondition K R x ↔ submoduleInProof_32 R x := ⟨fun h i => h (i, ()), fun h j => h j.1⟩
variable (F : Sc)
def NumberFieldMulVecCondition : Prop := ∀ R (σ : Type) [Fintype σ] (S : Set (σ → ℂ)), ContainsSpecialLinearImpl R → Fintype.card σ ≤ R → (∀ x ∈ S, submoduleInProof_32 R x) →
  ∃ m ≤ F R, ∃ b : Module.Basis (Fin m) ℤ (Submodule.span ℤ S), ∀ i, submoduleInProof_32 (F R) (b i).1
def SubmonoidCondition : Prop := ∀ R n (U : CoeffConstantZeroCondition n), ContainsSpecialLinearImpl R → n ≤ R → (SubringCoeffCondition R U → AdelicGaloisAction.SubmoduleSpanCondition U (F R)) ∧ (AdelicGaloisAction.SubmoduleSpanCondition U R → SubringCoeffCondition R U)
def MatrixSubalgebraCondition_3 : Prop := ∀ D R, mvPowerSeries_3 D R → ∃ m ≤ D.n, ∃ (E : Fin m → Dt) (π : ∀ j, Matrix (Fin (E j).n) (Fin D.n) ℚ)
  (ι : ∀ j, Matrix (Fin D.n) (Fin (E j).n) ℚ), (∀ j, mvPowerSeries_3 (E j) (F R) ∧ IsStarProjectionCondition (E j) ∧ subalgebraInProof_3 (F R) (π j) ∧ subalgebraInProof_3 (F R) (ι j) ∧ D.Hom (E j) (π j) ∧
    π j * ι j = 1 ∧ ∀ i, i ≠ j → π i * ι j = 0) ∧ (∀ y ∈ D.X, ∑ j, aevalIff_2 (ι j * π j) y = y) ∧
    ∀ x, (∀ j, π j *ᵥ x = 0) → ∀ y ∈ D.X, ad D.L ℝ y *ᵥ isAdicCompleteIdeal x = 0
def PolynomialSubringCondition : Prop := ∀ D 𝔱 R, mvPowerSeries_3 D R → SubringCoeffCondition R 𝔱 → IntegralExpansions.One D 𝔱 → ∃ ρ : IntegralExpansions.SubmoduleMatrixCondition D 𝔱, (∀ i, submoduleInProof_32 (F R) (ρ.e i)) ∧ subringInProof_5 (F R) ρ.ω
def SubalgebraCastCondition : Prop := ∀ D c 𝔱 U R, MatrixContainsSpecialLinearCondition_2 R D c 𝔱 → matrixInProof_3.ValuationPrimesFinrankCondition c 𝔱 U → ∃ D₁ differentiableAtInProof_34 φ z, HeckeFrobenius.IntermediateFieldSubmoduleMatrixData c 𝔱 U D₁ differentiableAtInProof_34 φ z ∧ mvPowerSeries_3 D₁ (F R) ∧ SubringCoeffCondition (F R) differentiableAtInProof_34 ∧
  subringInProof_5 (F R) φ ∧ submoduleInProof_32 (F R) z
def PolynomialNatDegreeCondition : Prop := ∀ (D : Dt) 𝔱 x R, submoduleInProof_25 R D.L → SubringCoeffCondition R 𝔱 → PadicFrobenius.DetTopCondition_2 D 𝔱 x → ∃ δ₀, SpecialPointFrobenius.SubmoduleLiftCondition D 𝔱 δ₀ ∧ subalgebraInProof_3 (F R) δ₀ ∧
  (∀ δ, PadicFrobenius.DetTopCondition D 𝔱 δ → ∃ P : Polynomial ℚ, δ = Polynomial.aeval δ₀ P) ∧ ∃ P : Polynomial ℂ, D.ofRealIdentity_2 x = Polynomial.aeval (matrixInProof_3.idealEqFinrank δ₀) P
end PureShimuraBounds.ComplexityBounds
