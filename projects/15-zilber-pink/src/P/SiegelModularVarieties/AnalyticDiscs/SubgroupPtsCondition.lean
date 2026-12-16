import P.PureShimuraBounds.PolydiscPointCounting.RelativeForm
import P.PureShimuraVarieties.LieLattices.SubgroupFormsCondition

set_option autoImplicit false
namespace PureShimuraBounds
open PureShimura

def matrixInProof_38 (s : ℕ) (q : ℚ) : Prop := q.num.natAbs ≤ s ∧ q.den ≤ s

def MatrixCondition_22 {n g m : ℕ} {L : LieLattice n} {J₀ : Fin n → ℝ} (c : SymplecticEmbeddingZilberPink.UniformlyEncardCondition L J₀ g m) (s : ℕ) : Prop :=
  g ≤ s ∧ m ≤ s ∧ (∀ i a b, matrixInProof_38 s (c.ρ i a b)) ∧ ∀ k a b, matrixInProof_38 s (c.z k a b)

def SubgroupPtsCondition_5 : Prop := ∀ (n : ℕ) (L : LieLattice n) (J₀ : Fin n → ℝ) (Γ : Subgroup (GL (Fin n) ℤ)) (s g m : ℕ)
  (c : SymplecticEmbeddingZilberPink.UniformlyEncardCondition L J₀ g m), J₀ ∈ pts L → MatrixDerivationCondition L s → Index L J₀ Γ s → MatrixCondition_22 c s → (∃ J ∈ hermitianDomain L J₀, ∀ i, |J i| ≤ s) →
    OptimalBound L J₀ Γ fun δ => ack 12 (δ + s + 1)

end PureShimuraBounds
