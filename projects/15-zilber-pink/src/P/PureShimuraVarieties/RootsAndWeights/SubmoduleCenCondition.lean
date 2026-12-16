import P.PureShimuraBounds.EffectiveWitnesses.StarCondition
import P.PureShimuraVarieties.RootsAndWeights.StarExpSeriesHasSumExp

set_option autoImplicit false
noncomputable section
namespace PureShimuraBounds.ComplexityBounds
open PureShimura Matrix
open PureShimura.Top (dualNumber)
open PureShimura.LT.M (SchemeBranchSmoothCurveIntegralData)
def ContainsSpecialLinearSubmodule : Prop := ∀ R (E : dualNumber) (K : SchemeBranchSmoothCurveIntegralData E) (ι : Type) [Fintype ι] [DecidableEq ι], ContainsSpecialLinearImpl R → submoduleInProof_32 R K.a → submoduleInProof_32 R K.b →
  ∃ (β : Matrix ι (Fin (Fintype.card (ι × Fin K.d))) ℂ) (γ : _), LT.M.frameInProof β γ K ∧ subringInProof_5 R β ∧ subringInProof_5 R γ
def SubmoduleCenCondition_2 (F : Sc) : Prop := ∀ (D : Dt) R 𝔱 y (l : MatrixMvPolynomialCondition D.n ℚ → ℂ) x (E : dualNumber), submoduleInProof_25 R D.L → D.IntegralIdentityLogCondition 𝔱 y → D.cenImpl 𝔱 = 𝔱 → SubringCoeffCondition R 𝔱 → x ∉ integralBound 𝔱 →
  (∀ a ∈ 𝔱, ad D.L ℂ (comapIdentity (isAdicCompleteIdeal a)) *ᵥ x = l a • x ∧ l a ∈ E) → (∀ a ∈ 𝔱, submoduleInProof_32 R a → IsAlgebraicSubringCondition (F R) (l a)) ∧
    ∃ s : ℂ, s ≠ 0 ∧ submoduleInProof_32 (F R) (s • x) ∧ ∀ k, (s • x) k ∈ E
end PureShimuraBounds.ComplexityBounds
