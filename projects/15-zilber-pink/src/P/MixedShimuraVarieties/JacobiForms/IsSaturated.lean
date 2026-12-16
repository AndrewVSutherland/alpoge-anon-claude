import P.MixedShimuraVarieties.JacobiForms.SubLieCondition

set_option autoImplicit false
noncomputable section
namespace MixedShimura
open Matrix PureShimura SubmoduleFinAttributeCandData
section
variable {n : ℕ} (D : Datum n) (μ₀ a : MatrixMvPolynomialCondition n ℂ) (G : Submodule ℚ (Fin n ⊕ Fin n → ℚ))
def submoduleInProof_49 : Prop := (∀ x ∈ G, ∀ y ∈ G, Sum.elim (ad D.L ℚ (x ∘ .inl) *ᵥ y ∘ .inl) (ad D.L ℚ (x ∘ .inr) *ᵥ y ∘ .inr) ∈ G) ∧
  ∀ s ∈ D.u, Sum.elim s (fun _ => 0) ∈ G ∧ Sum.elim (fun _ => 0) s ∈ G
def ringHomBound : Set (MatrixMvPolynomialCondition n ℂ) := {μ ∈ hermitianDomain D μ₀ | Sum.elim a μ ∈ OptimalSubvarieties.submoduleInProof_88 ℂ (G : Set (Fin n ⊕ Fin n → ℚ))}
end
def IsSaturatedImpl {g r : ℕ} (𝔲 : OptimalSubvarieties.Sub r) (𝔥 : SiegelModularVarieties.Lie ((g + g) + (r + r))) : Prop := ∀ T T', OptimalSubvarieties.IntegralIdentityLogCondition 𝔥 (OptimalSubvarieties.boundedDegreeMembership T T') →
  ∀ Z ∈ OptimalSubvarieties.submoduleSubmodule (OptimalSubvarieties.detNeAlgebraMap g 𝔲) T, ∀ Z' ∈ OptimalSubvarieties.submoduleSubmodule (OptimalSubvarieties.detNeAlgebraMap g 𝔲) T', OptimalSubvarieties.IntegralIdentityLogCondition 𝔥 (OptimalSubvarieties.boundedDegreeMembership Z Z')
def SubMembershipSubgroupZModCondition : Prop := IsAlgClosedCharZeroCondition_5 fun _ r B => ∀ 𝔲 (E₂ : Dt) e₂ 𝔥 (G : CoeffConstantZeroCondition E₂.n) γ, ∀ δ ∈ B.D.subMembership 3, AdelicGaloisAction.SubgroupZModCondition_2 (E := E₂) e₂ → OptimalSubvarieties.baseVarInProof γ → IsSaturatedImpl 𝔲 𝔥 →
  ∃ lieInProof_140 G', IsSaturatedImpl 𝔲 lieInProof_140 ∧ ∀ a, ∀ z ∈ B.X r, KeepKeepData B B e₂ 𝔥 G a z ↔ KeepKeepData B B e₂ lieInProof_140 G' a (valuationStrictBound γ δ z)
def SubgroupZModSubmoduleCondition_2 : Prop := MvPolynomialSubringCondition_3 fun _ D μ₀ _ _ B 𝔲 e => ∀ a ∈ hermitianDomain D μ₀, ∀ (E₂ : Dt) e₂, AdelicGaloisAction.SubgroupZModCondition_2 (E := E₂) e₂ →
  (∀ G, submoduleInProof_49 D G → (ringHomBound D μ₀ a G).Nonempty → ∃ 𝔥 G₂, IsSaturatedImpl 𝔲 𝔥 ∧ {z | KeepKeepData B B e₂ 𝔥 G₂ (e.σ a) z} = e.σ '' ringHomBound D μ₀ a G) ∧
  ∀ 𝔥 G₂, IsSaturatedImpl 𝔲 𝔥 → ∀ μ ∈ hermitianDomain D μ₀, KeepKeepData B B e₂ 𝔥 G₂ (e.σ a) (e.σ μ) →
    ∃ G, submoduleInProof_49 D G ∧ ringHomBound D μ₀ a G = {μ' ∈ hermitianDomain D μ₀ | KeepKeepData B B e₂ 𝔥 G₂ (e.σ a) (e.σ μ')}
def EqvConditionCondition : Prop := BaseVarSubMembershipCondition → LieMinpolyIdentityCondition → InfinitePlaceSubmoduleCondition → MinpolyIdentityFinrankCondition → IsAlgClosedDenCondition → SubfieldCountableCondition → ClosedFormsCondition → AddSubgroupMatrixCondition → AddSubgroupMatrixCondition_3 → InfinitePlaceClosedCondition → SubMembershipSubgroupZModCondition → SubgroupZModSubmoduleCondition_2 → ClosedConditionFormsCondition_3 → EqvCondition → ModelSubmoduleSubmoduleCondition → MatrixOptCondition →
  (∃ S, EqvConditionBallConditionCondition S) → SubgroupPtsCondition
end MixedShimura
