import P.PureShimuraVarieties.LieLattices.LieSubalgebraLieAlgebra

set_option autoImplicit false
namespace PureShimura.BinaryPolynomialImpl
def LieLieSubalgebraCondition_2 : Prop := Lie.LieRingLieAlgebraCondition fun {𝔤 _ _ H _} b => ∀ 𝔲 : LieSubalgebra ℂ 𝔤, Lie.Is b.A CartanMatrix.E₆ ∨ Lie.Is b.A CartanMatrix.E₇ →
  Lie.KillingFormToSubmoduleCondition H 𝔲 → LieAlgebra.IsSimple ℂ 𝔲 → (∃ μ ∈ Lie.rangeBound b 𝔲, μ ≠ 0) → ¬ H ≤ 𝔲.normalizer →
    4 ≤ Module.finrank ℂ (LieModule.maxTrivSubmodule ℂ 𝔲 𝔤)
end PureShimura.BinaryPolynomialImpl
