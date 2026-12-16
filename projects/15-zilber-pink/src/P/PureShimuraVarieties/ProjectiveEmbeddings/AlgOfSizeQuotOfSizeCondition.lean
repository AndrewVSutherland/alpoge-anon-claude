import P.PureShimuraVarieties.ProjectiveEmbeddings.Uniform

set_option autoImplicit false
noncomputable section
namespace PureShimura

def AlgOfSizeQuotOfSizeCondition : Prop :=
  ∀ (n : ℕ) (L : LieLattice n) (J₀ : Fin n → ℝ) (Γ : Subgroup (GL (Fin n) ℤ)) (M : ℕ), J₀ ∈ pts L → DimCondition L J₀ Γ → 0 < M →
    (∀ γ, ArithmeticActionCondition_2 L J₀ γ → (∀ i j, (M : ℤ) ∣ (γ.1 - 1) i j) → γ ∈ Γ) →
      ∃ c : ArithmeticRelativeFormCarrier L J₀ Γ, ∀ S, Special L J₀ Γ S → dim L J₀ Γ S = 0 → ∀ J ∈ S, ∃ d, c.TotalDegreeTopCondition ∅ d J

end PureShimura
