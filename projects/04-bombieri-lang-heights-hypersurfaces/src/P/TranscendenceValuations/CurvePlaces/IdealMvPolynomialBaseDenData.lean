import P.TranscendenceValuations.CurvePlaces.Quantitative2

set_option autoImplicit false
namespace UniformPoints
open MvPolynomial IntermediateField

def ComputableIsAlgClosedCondition (p : ℕ → ℕ → ∀ (k L : Type) [Field k] [Field L] [Algebra k L], Prop) : Prop :=
  ∃ G : ℕ → ℕ, Computable G ∧ ∀ (k L : Type) [Field k] [IsAlgClosed k] [CharZero k] [Field L] [Algebra k L] (σ N : ℕ) (X : Set (Fin N → k)) (ξ : Fin N → L),
    N ≤ σ → UniformBounds.GeneralPosition.CutOutInWeight σ X → (∀ P, aeval ξ P = 0 ↔ ∀ x ∈ X, eval x P = 0) → adjoin k (Set.range ξ) = ⊤ → p σ (G σ) k L
def IntermediateFieldEncardCondition : Prop := ComputableIsAlgClosedCondition fun σ B k L _ _ _ => {W : IntermediateField k L | GenElimCondition σ k W}.encard ≤ B
def IdealMvPolynomialBaseDenData : Prop := ComputableIsAlgClosedCondition fun σ B k L _ _ _ => ∀ (W : Type) [Field W] [Algebra k W], GenElimCondition σ k W → ENat.card (W →ₐ[k] L) ≤ B
end UniformPoints
