import P.PureShimuraVarieties.LieLattices.Closed
import P.PureShimuraVarieties.LieLattices.LieLattice

set_option autoImplicit false
noncomputable section
namespace SymplecticEmbeddingZilberPink
open Matrix PureShimura
open SiegelModularVarieties (Pt matrixSymplecticGroup pNeEval OfRealFromRowsCondition)

variable {n : ℕ} (L : LieLattice n) (J₀ : Fin n → ℝ)

structure UniformlyEncardCondition (g m : ℕ) where
  ρ : Fin n → matrixSymplecticGroup g ℚ
  z : Fin m → matrixSymplecticGroup g ℚ
  t : Fin m → ℝ
  τ₀ : Pt g
  ind : LinearIndependent ℚ ρ
  lie : ∀ i j, ρ i * ρ j - ρ j * ρ i = ∑ k, (L.c i k j : ℚ) • ρ k
  hAddEqZero_3 : ∀ i, (ρ i)ᵀ * J (Fin g) ℚ + J (Fin g) ℚ * ρ i = 0
  evalEqZero_14 : ∀ k, (z k)ᵀ * J (Fin g) ℚ + J (Fin g) ℚ * z k = 0
  cenImpl : ∀ k, (∀ i, z k * ρ i = ρ i * z k) ∧ ∀ l, z k * z l = z l * z k
  mem : τ₀ ∈ pNeEval g
  ofRealIdentity : OfRealFromRowsCondition τ₀ ((2 : ℝ) • ∑ i, J₀ i • (ρ i).map (Rat.cast : ℚ → ℝ) + ∑ k, t k • (z k).map (Rat.cast : ℚ → ℝ))

def SubgroupFormsCondition : Prop :=
  ∀ (n : ℕ) (L : LieLattice n) (J₀ : Fin n → ℝ) (Γ : Subgroup (GL (Fin n) ℤ)), J₀ ∈ pts L →
    (∃ g m, Nonempty (UniformlyEncardCondition L J₀ g m)) → DimCondition L J₀ Γ → WellDefined L J₀ Γ ∧
      (∀ V, Subvariety L J₀ Γ V → {W | Optimal L J₀ Γ V W}.Finite) ∧ AtypFinite L J₀ Γ

end SymplecticEmbeddingZilberPink
