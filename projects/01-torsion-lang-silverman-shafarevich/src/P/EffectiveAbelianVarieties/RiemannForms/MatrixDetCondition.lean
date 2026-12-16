import Mathlib

namespace RealInnerProductSpaceRealInnerSmulTheory

open RealInnerProductSpace

structure PrimeCharPCondition_10 (R V : Type) [Ring R] [NormedAddCommGroup V] [InnerProductSpace ℝ V] where
  embed : R →+ V
  action : R →+ V →ₗ[ℝ] V
  adjoint : R → R
  hEmbedEqAction : ∀ a b, embed (a * b) = action a (embed b)
  hActionIdentity : ∀ a u v, ⟪action a u, v⟫ = ⟪u, action (adjoint a) v⟫
  hEmbedIdentity : ∀ a b x, ⟪embed (a * x), embed b⟫ = ⟪embed a, embed (b * adjoint x)⟫
  hActionLeEmbed : ∀ a v, ‖action a v‖ ≤ ‖embed a‖ * ‖v‖
  integral : ∀ a b, ∃ z : ℤ, ⟪embed a, embed b⟫ = z
  injective : Function.Injective embed

def SpaceMvPolynomialCondition {M V : Type} [AddCommGroup M] [NormedAddCommGroup V] (ι : M →+ V) : Prop := ∀ m ≠ 0, 1 ≤ ‖ι m‖

structure MatrixDetCondition_3 {M V κ : Type} [AddCommGroup M] [NormedAddCommGroup V] [NormedSpace ℝ V] (ι : M →+ V) (x : κ → M)
    (ρ : ℕ) : Prop where
  independent : LinearIndependent ℝ fun k => ι (x k)
  genInProof : ∀ m, ι m ∈ Submodule.span ℝ (Set.range fun k => ι (x k))
  short : ∀ k, ‖ι (x k)‖ ≤ ρ

end RealInnerProductSpaceRealInnerSmulTheory
