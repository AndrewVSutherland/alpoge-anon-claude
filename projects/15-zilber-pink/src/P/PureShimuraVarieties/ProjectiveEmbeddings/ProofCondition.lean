import P.PureShimuraVarieties.ProjectiveEmbeddings.CutOutInWeight2
import P.PureShimuraVarieties.ProjectiveEmbeddings.DimIsLeast

set_option autoImplicit false
noncomputable section
namespace PureShimura.ProjectiveEmbedding
open PureShimura.mvPolynomialInProof_2
open PureShimura.AutomorphicForms (Bd)

def ContainsSpecialLinearMinpoly : Prop := ∀ D : Dt, ∃ c : ℕ, ∀ U y X, D.IntegralIdentityLogCondition U y → D.minpolyIdentity U y ≤ D.sd y → AdelicGaloisAction.SubmoduleSpanCondition U X → AdelicGaloisAction.SubmoduleSpanCondition (D.subDep y) ((X + 2) ^ c)
def SubgroupZModMatrixConditionCondition : Prop := F.LieSubmoduleCondition → F.LieSubmoduleSubmoduleCondition → F.LieValuationPrimesCondition → F.LieSubmoduleSubmoduleCondition_3 → AdelicGaloisAction.MvPolynomialSubgroupCondition → AdelicGaloisAction.MatrixCondition_3 → ContainsSpecialLinearMinpoly
def ElimInrInjectiveCondition : Prop := ∀ (D : Dt) Γ, DimCondition D.L D.y₀ Γ →
  ∃ (r k : ℕ) (u : MatrixMvPolynomialCondition D.n ℝ → Fin r → ℂ), DerivationIsTranscendenceBasisDual D Γ k u ∧ ∀ i, Bd D k fun y => u y i
def ProofCondition_5 : Prop := padicAlgCl → OneCardCondition_2 → ElimInrInjectiveCondition

end PureShimura.ProjectiveEmbedding
