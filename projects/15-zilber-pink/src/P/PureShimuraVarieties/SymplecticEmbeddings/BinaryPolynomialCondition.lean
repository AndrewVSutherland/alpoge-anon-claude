import P.PureShimuraVarieties.SymplecticEmbeddings.Loc

set_option autoImplicit false
noncomputable section
namespace PureShimura.BinaryPolynomialImpl

def LieRingLieAlgebraCondition_3 : Prop := ∀ (𝔲 : Type) [LieRing 𝔲] [LieAlgebra ℂ 𝔲] [FiniteDimensional ℂ 𝔲] [LieAlgebra.IsKilling ℂ 𝔲]
  (𝔥 : LieSubalgebra ℂ 𝔲) 𝓜, SubmoduleCondition_10 𝔥 𝓜 → LieAlgebra.IsKilling ℂ 𝔥 ∧ (∀ t : 𝔲 →ₗ⁅ℂ⁆ 𝔲, (∀ x ∈ 𝔥, t x = x) → ∀ x, t x = x) ∧
    ∀ (𝔳 : Type) [LieRing 𝔳] [LieAlgebra ℂ 𝔳] (π : 𝔲 →ₗ⁅ℂ⁆ 𝔳), Function.Surjective π → SubmoduleCondition_10 (𝔥.map π) (π '' 𝓜)
def LieLieSubalgebraCondition : Prop := Lie.LieRingLieAlgebraCondition fun {𝔤 _ _ H _} _ => ∀ (𝔲 : LieSubalgebra ℂ 𝔤) (𝔥 : LieSubalgebra ℂ 𝔲) 𝓜,
  LieAlgebra.IsKilling ℂ 𝔲 → SubmoduleCondition_10 𝔥 𝓜 → Lie.KillingFormToSubmoduleCondition H 𝔲 → Lie.KillingFormToSubmoduleCondition H (𝔥.map 𝔲.incl) →
  (∀ μ ∈ 𝓜, μ.1 ∈ H ∧ LieAlgebra.ad ℂ 𝔤 μ.1 ^ 3 = LieAlgebra.ad ℂ 𝔤 μ.1) →
  (∀ I : LieIdeal ℂ 𝔲, (∀ x ∈ I, x ∈ 𝔥) → I = ⊥) →
  (∀ z ∈ H, z ≠ 0 → (∀ x ∈ 𝔲, ⁅x, z⁆ = 0) → ∀ a : 𝔤, ⁅z, a⁆ = 0 → (∀ x ∈ 𝔥, ⁅x.1, a⁆ = 0) → ∀ x ∈ 𝔲, ⁅x, a⁆ = 0) →
  4 ≤ Module.finrank ℂ (LieModule.maxTrivSubmodule ℂ 𝔲 𝔤) ∨ ∀ a : 𝔤, (∀ x ∈ 𝔥, ⁅x.1, a⁆ = 0) → ∀ x ∈ 𝔲, ⁅x, a⁆ = 0
def LieMatrixConditionCondition : Prop := LieAlgebraIsKillingCondition → LieRingLieAlgebraCondition_3 → Lie.MatrixCartanMatrixCondition → Lie.MatrixCondition_9 → Lie.CharZeroCardCondition → LieLieSubalgebraCondition
def BinaryPolynomialCondition_2 : Prop := NumberFieldValuationSubringCondition → LieLieSubalgebraCondition → NumberFieldSubringCondition

end PureShimura.BinaryPolynomialImpl
