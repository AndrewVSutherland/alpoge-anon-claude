import P.IntegralShimuraModels.AutomorphicGradedModel.DynamicalSetting
import P.IntegralShimuraModels.AutomorphicGradedModel.MatRelIndex

set_option autoImplicit false
noncomputable section
namespace PureShimura.NumberFieldValuationCondition_2
open Matrix PureShimura.GradedRingModels PureShimura.GradedRingModels.subgroupInProof PureShimura.IntegralExpansions PureShimura.HeckeFrobenius

structure subgroupInProof_4 {G ι : Type} [Group G] (Γ Δ 𝒦 : Subgroup G) (𝒥 : ℕ → Subgroup G) (δ : ι → G) : Prop where
  inf : Δ ⊓ 𝒦 = Γ
  mem : ∀ i, δ i ∈ 𝒦
  inlEqMvPolynomial : Antitone 𝒥 ∧ ∀ j, 𝒥 j ≤ 𝒦 ∧ ∀ k ∈ 𝒦, ∀ a ∈ 𝒥 j, k * a * k⁻¹ ∈ 𝒥 j
  fixedFieldMemIcc : ∀ i, ∀ η ∈ Δ, (∀ j, ∃ a ∈ Γ ⊓ 𝒥 j, δ i * (a * η) * (δ i)⁻¹ ∈ Δ) ∧ ∃ γ ∈ Γ, (δ i)⁻¹ * (γ * η) * δ i ∈ Δ
  submoduleInProof_42 : ∀ η ∈ Δ, ∀ j, ∃ j', ∀ a ∈ 𝒥 j', η * a * η⁻¹ ∈ 𝒥 j
  fin : ∀ j, ∃ N, 0 < N ∧ ∀ i, δ i ^ N ∈ 𝒥 j
  int : ∀ η ∈ Δ, ∀ η' ∈ Δ, ∀ N, 0 < N → ∃ j, ∀ γ ∈ Γ, ∀ s, s = η' * γ * η → (∀ i, δ i ^ N * s * (δ i ^ N)⁻¹ * s⁻¹ ∈ 𝒥 j) →
    ∀ i (l : ℕ), η * ((δ i ^ l)⁻¹ * s) * η⁻¹ ∈ 𝒦 → s ∈ 𝒦
  factorialBound : ∀ i N, 0 < N → ∃ η ∈ Δ, η * δ i ^ N * η⁻¹ ∉ 𝒦
def ProConditionFamCondition_2 : Prop := ProCondition fun T m _ V p _ _ _ _ r _ => ∀ x s δ Φ φ Δ, FamImpl p r x s δ Φ φ → m.RationalPointInProof AlgebraicNumbersImpl x → intermediateFieldAlgebraicClosure m V Δ → m.Γ ≤ Δ →
  (∀ i, ∀ η ∈ Δ, (∃ γ ∈ m.Γ, δ i * (γ * η) * (δ i)⁻¹ ∈ Δ) ∧ ∃ γ ∈ m.Γ, (δ i)⁻¹ * (γ * η) * δ i ∈ Δ) → MvPolynomialIsHomogeneousCondition_2 m V Δ x ∨ ∃ i N, 0 < N ∧
    ∀ η a : ℕ → T.G, (∀ k, η k ∈ Δ ∧ a k ∈ m.Γ ∧ η (k + 1) = δ i * (a k * η k) * (δ i)⁻¹) → m.expSym V m.Γ (η N • x) (η 0 • x)
def SupportMonomialCondition_2 : Prop := ProCondition fun _ m _ V p _ _ _ _ r _ => m.DifferentiableExpCondition_2 V → ∀ s g Φ φ A y y', filterInProof p s g Φ r r φ → ixImpl m m g⁻¹ ≤ p + 1 → subringInProof m A → m.Et V A →
  (∀ a ∈ A, g * a * g⁻¹ ∈ m.Γ → g * a * g⁻¹ ∈ A) → m.RationalPointInProof AlgebraicNumbersImpl y → m.RationalPointInProof AlgebraicNumbersImpl y' → m.expSym V A y y' → m.Pt V (s • g • y) →
    m.Pt V (s • g • y') → m.expSym V A (s • g • y) (s • g • y')
def IsAlgClosedMvPolynomialCondition_2 : Prop := ProCondition fun _ m _ V p _ _ _ _ r _ => m.DifferentiableExpCondition_2 V → ∀ x s δ Φ φ Δ 𝒦 𝒥, FamImpl p r x s δ Φ φ → m.RationalPointInProof AlgebraicNumbersImpl x → intermediateFieldAlgebraicClosure m V Δ →
  subgroupInProof_4 m.Γ Δ 𝒦 𝒥 δ → (∀ i, ixImpl m m (δ i)⁻¹ ≤ p + 1) → (∀ j, subringInProof m (m.Γ ⊓ 𝒥 j) ∧ m.Et V (m.Γ ⊓ 𝒥 j)) → MvPolynomialIsHomogeneousCondition_2 m V Δ x
def IsHomogeneousAevalCondition : Prop := ValuationSubringIsTranscendenc fun _ 𝔱 ρ M T o m => FiniteDimensionalValuationSubring fun r _ => expAevalIdentity fun p v => ∀ (δ : Fin T.n → T.G) Δ, submoduleCompletion o (EqvCenCondition _ r M) Δ →
  (∀ j, matrixInProof_3.DimFinrankCondition v 𝔱 M (ρ.e (ρ.J (j.cast o.can.2), 1)) (o.mat (δ j)) ∧ ∀ N ∈ T.Op, (N.subgroupOf m.Γ).Normal →
    (∀ γ ∈ N, γ ∈ m.Γ → (δ j)⁻¹ * γ * δ j ∈ m.Γ) → p ∣ N.relIndex m.Γ) →
  ∃ Δ' ≤ Δ, ∃ 𝒦 𝒥, subgroupInProof_4 m.Γ Δ' 𝒦 𝒥 δ ∧ ∀ j, subringInProof m (m.Γ ⊓ 𝒥 j) ∧ ¬ p ∣ (m.Γ ⊓ 𝒥 j).relIndex m.Γ

end PureShimura.NumberFieldValuationCondition_2
