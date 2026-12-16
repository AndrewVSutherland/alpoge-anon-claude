import P.PadicFrobeniusMethod.FrobeniusEigenvalues.IsNilpotentMinpoly
import P.PadicFrobeniusMethod.FrobeniusEigenvalues.SubgroupZModModelCondition

set_option autoImplicit false
noncomputable section
namespace PureShimura.PadicFrobenius
open Matrix Dt
open SubgroupZModCondition (subringInProof MvPolynomialIsHomogeneousCondition_2)
open MulFinTwoEtaFinTwoTheory (SubmoduleParSubalgebraMatrixBindData)

def SubringCardCondition : Prop := ∀ n₀ : ℕ, SubgroupTopCondition_2 fun {D _ p _} e c => ∀ (M N : ℕ) γ θ (ι : Type) (s : Finset ι) (P : ι → Pt e)
  (a : ι → FlipCondition D.n (expAevalIdentity p)), subringInProof p M → (M * N * p) ^ c < s.card → θ ∈ subgroupZMod D p → (∀ i ∈ s, TopIsAlgebraicCondition (P i) γ ∧ KillingFormToSubmoduleCondition (P i) ((P i).existsDetNatAbs θ) ∧
    a i ∈ subgroupZMod D p ∧ (∀ k, IsUnitMvPolynomialCondition n₀ ((a i)⁻¹ * γ ^ k * a i)) ∧ IsUnitMvPolynomialCondition N ((a i)⁻¹ * θ * a i)) → ∃ i ∈ s, ∃ j ∈ s, i ≠ j ∧ ∃ κ ∈ existsSingle D p M,
      let η := a i * κ * (a j)⁻¹
      η ∈ e.subfieldOneMem ∧ η * γ = γ * η ∧ η * θ = θ * η ∧ KillingFormToSubmoduleCondition ((P i).existsDetNatAbs η) (P j)
def PrimeLieCondition_2 : Prop := ∀ D : Dt, ∃ (N₀ : ℕ) (𝒮 : Finset (FlipCondition D.n ℚ)), (∀ P ∈ 𝒮, MvPolynomialIsHomogeneousCondition_2 N₀ P) ∧ ∀ (p N : ℕ) (a : FlipCondition D.n (expAevalIdentity p)), p.Prime →
  Lie.IsUnitCondition D.L a → IsUnitMvPolynomialCondition N a → ∃ P ∈ 𝒮, ∃ d α, matrixInProof_3.DenEqvCondition D D d α ∧ IsUnitMvPolynomialCondition 1 (a⁻¹ * matrixInProof_10 p (α * P))
def GroundNumberFieldCondition_5 : Prop := ∀ (D : Dt) 𝔱 x s, DetTopCondition_2 D 𝔱 x → DetTopCondition D 𝔱 s → ∃ t ∈ 𝔱, s ∈ Algebra.adjoin ℚ {ad D.L ℚ t}

end PureShimura.PadicFrobenius
