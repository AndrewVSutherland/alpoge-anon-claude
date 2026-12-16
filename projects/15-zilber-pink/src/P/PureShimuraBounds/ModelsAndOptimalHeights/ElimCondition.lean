import P.PureShimuraBounds.ModelsAndOptimalHeights.CutOutOverIntegers

set_option autoImplicit false
noncomputable section
namespace PureShimuraBounds
open PureShimura

variable {n : ℕ} (L : LieLattice n) (J₀ : Fin n → ℝ) {r : ℕ} (θ : Fin r → FrameMatrix L J₀ → ℂ)

structure UniformlyEncardCondition (Γ : Subgroup (GL (Fin n) ℤ)) {r' : ℕ} (Θ : Fin r' → FrameMatrix L J₀ → ℂ) (K : Set ℂ) (s : ℕ) : Prop where
  form : ∃ k ≤ s, ∀ i, IsForm L J₀ Γ k (Θ i)
  sep : ∀ J ∈ hermitianDomain L J₀, ∀ J' ∈ hermitianDomain L J₀, cone L J₀ Θ {J} = cone L J₀ Θ {J'} → ∃ γ ∈ Γ, J' = arithmeticAction γ J
  rat : ∀ σ : ℂ ≃+* ℂ, (∀ z ∈ K, σ z = z) → ∀ J ∈ hermitianDomain L J₀, ∃ J' ∈ hermitianDomain L J₀,
    (σ ∘ ·) '' cone L J₀ θ {J} = cone L J₀ θ {J'} ∧ (σ ∘ ·) '' cone L J₀ Θ {J} = cone L J₀ Θ {J'}

def NumberFieldWeierstrassCurveCondition_17 (M s : ℕ) (ζ : ℂ) (C : ℕ → ℕ → ℕ) (κ : ℕ) : Prop :=
  ∀ Γ, Index L J₀ Γ s → ∀ V, Closed L J₀ Γ V → ∀ (r' : ℕ) (Θ : Fin r' → FrameMatrix L J₀ → ℂ) (δ D e : ℕ) (K : IntermediateField ℚ ℂ),
    0 < e → FinitelyGeneratedOfDegree D K → ζ ∈ K → UniformlyEncardCondition L J₀ θ (Γ ⊓ congruenceSubgroup L J₀ M) Θ K s → CutOutOverField L J₀ Θ K δ V →
      FewOptimal L J₀ Γ θ K (C δ e * (D : ℝ) ^ (1 / (e : ℝ))) ((C δ 1 * D : ℝ) ^ κ) V

def SubMembershipArithmeticAction_4 (M : ℕ) (c : ℕ → ℕ) : Prop :=
  ∀ Γ, DimCondition L J₀ Γ → ∀ S, let Z := {J | ∃ γ ∈ congruenceSubgroup L J₀ M, ∃ J' ∈ S, J = arithmeticAction γ J'}
    (∀ ω : ℕ, ComplexityAtMost L J₀ Γ ω S → CutOutOverIntegers L J₀ θ (c ω) Z) ∧
      ∀ V W, Optimal L J₀ Γ V W → IsLeast {S | Special L J₀ Γ S ∧ W ⊆ S} S → Comp L J₀ Γ W (V ∩ Z)

def CoeffCondition : Prop := ForAllData fun {n} L J₀ M s => ∀ (r : ℕ) (θ : Fin r → FrameMatrix L J₀ → ℂ) ζ, ModelInProof L J₀ θ M s ζ →
  NumberFieldWeierstrassCurveCondition_17 L J₀ θ M s ζ (towerBound n (ackermannBound s)) (ackermannBound s) ∧ SubMembershipArithmeticAction_4 L J₀ θ M fun ω => ackermannBound (ω + s)

def ElimCondition_2 : Prop := ForAllData fun L J₀ M s => ∀ (r : ℕ) (θ : Fin r → FrameMatrix L J₀ → ℂ) ζ, ModelInProof L J₀ θ M s ζ →
  ∀ Γ, DimCondition L J₀ Γ → ∀ V, Closed L J₀ Γ V → ∃ (s' r' : ℕ) (Θ : Fin r' → FrameMatrix L J₀ → ℂ) (δ D : ℕ) (K : IntermediateField ℚ ℂ),
    FinitelyGeneratedOfDegree D K ∧ ζ ∈ K ∧ UniformlyEncardCondition L J₀ θ (Γ ⊓ congruenceSubgroup L J₀ M) Θ K s' ∧ CutOutOverField L J₀ Θ K δ V

end PureShimuraBounds
