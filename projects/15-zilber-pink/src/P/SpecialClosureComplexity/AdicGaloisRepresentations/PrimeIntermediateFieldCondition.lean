import P.SpecialClosureComplexity.Eigenspaces.GeneralPosition

set_option autoImplicit false
noncomputable section
namespace PureShimura.SpecialClosureComplexity
open Matrix
open W (IsStarProjectionCondition)
open PureShimura.Lie (colIdentity)
def ColIdentityCharpolyCondition_2 : Prop := CharZeroCondition_5 fun {n} L K _ I => ∀ minimalInProof_3, ∀ a ∈ I, ∀ h lieInProof_140, PlaceSubmoduleCondition L I minimalInProof_3 a h lieInProof_140 → ∀ b ∈ minimalInProof_3, ∃ x ∈ isMaximalIffAlgebraMap L I a, ∀ (m : ℕ)
  (ρ : MatrixMvPolynomialCondition n K →ₗ[K] FlipCondition m K), (∀ u v, ρ (colIdentity L K u v) = ρ u * ρ v - ρ v * ρ u) → (ρ b).charpoly = (ρ x).charpoly
def PrimeIntermediateFieldCondition : Prop := ∀ (D : Dt) (l : ℕ) [Fact l.Prime] (ε : FlipCondition D.n (intermediateFieldInProof_12 l)) minimalInProof_3, ∀ a ∈ LinearMap.range ε.mulVecLin, ∀ h lieInProof_140, ∀ y ∈ D.X,
  IsStarProjectionCondition D → (¬ ∃ g m, Nonempty (SymplecticEmbeddingZilberPink.UniformlyEncardCondition D.L D.y₀ g m)) → SubgroupCondition D ε → PlaceSubmoduleCondition D.L (LinearMap.range ε.mulVecLin) minimalInProof_3 a h lieInProof_140 →
  OfFnProdCondition D y ε minimalInProof_3 → Pair D.L (LinearMap.range ε.mulVecLin) a lieInProof_140
end PureShimura.SpecialClosureComplexity
