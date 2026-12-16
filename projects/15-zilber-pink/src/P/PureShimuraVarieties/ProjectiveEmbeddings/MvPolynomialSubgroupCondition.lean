import P.PureShimuraVarieties.ProjectiveEmbeddings.CutOutInWeight2
import P.PureShimuraVarieties.ProjectiveEmbeddings.DimIsLeast
import P.PureShimuraVarieties.ProjectiveEmbeddings.PtsTailGtCondition

set_option autoImplicit false
noncomputable section
namespace PureShimura.ProjectiveEmbedding
open PureShimura.AutomorphicForms (Bd)

def MvPolynomialAnalyticOnNhdCondition : Prop := ∀ (D : Dt) Γ (M : ℕ), 0 < M → D.subMembership M ≤ Γ → Γ ≤ D.subMembership 1 → ∃ (r k : ℕ) (u : MatrixMvPolynomialCondition D.n ℝ → Fin r → ℂ),
  DerivationIsTranscendenceBasisDual D Γ k u ∧ (∀ i, Bd D k fun y => u y i) ∧ ∀ y, D.FiniteDimensionalStarCondition y → ∀ i j, IsAlgebraic ℚ (u y i / u y j)
def MvPolynomialSubgroupCondition_22 : Prop := padicAlgCl → AutomorphicForms.BasisAevalIdentityCondition → H.BaseExpCondition → F.CardMvPolynomialCondition → Nonempty EvenAevalIdentityValuationData → MvPolynomialAnalyticOnNhdCondition

end PureShimura.ProjectiveEmbedding
