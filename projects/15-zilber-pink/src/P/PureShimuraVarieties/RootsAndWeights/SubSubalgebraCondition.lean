import P.PureShimuraVarieties.LieLattices.LieSubalgebraLieAlgebra

set_option autoImplicit false
namespace PureShimura.BinaryPolynomialImpl
def IsOfFinAddOrderLinearIndependent : Prop := Lie.LieRingLieAlgebraCondition fun {𝔤 _ _ H _} b => ∀ 𝔲 : LieSubalgebra ℂ 𝔤, Lie.Is b.A CartanMatrix.E₆ ∨ Lie.Is b.A CartanMatrix.E₇ →
  Lie.KillingFormToSubmoduleCondition H 𝔲 → LieAlgebra.IsSimple ℂ 𝔲 → (∃ μ ∈ Lie.rangeBound b 𝔲, μ ≠ 0) → H ≤ 𝔲.normalizer →
    (∀ N W : Submodule ℂ 𝔤, (∀ z : 𝔤, (∀ x ∈ 𝔲, ⁅x, z⁆ = 0) → ∀ a ∈ N, ⁅z, a⁆ ∈ N) →
      (∀ a ∈ N, ∀ z ∈ H, z ≠ 0 → (∀ x ∈ 𝔲, ⁅x, z⁆ = 0) → ⁅z, a⁆ = 0 → a ∈ W) → N ≤ W) ∨
    ∃ ν ∈ H, Lie.aevalEqU ν = ⊤ ∧ Lie.aevalEqU ((2 : ℂ)⁻¹ • ν) = 𝔲.toSubmodule ⊔ (LieModule.maxTrivSubmodule ℂ 𝔲 𝔤).toSubmodule
def SubSubalgebraCondition_2 : Prop := Lie.LieRingLieAlgebraCondition fun {𝔤 _ _ H _} b => Lie.Is b.A CartanMatrix.E₆ ∨ Lie.Is b.A CartanMatrix.E₇ →
  ∀ x ∈ H, ∀ y ∈ H, LieAlgebra.ad ℂ 𝔤 x ^ 3 = LieAlgebra.ad ℂ 𝔤 x → LieAlgebra.ad ℂ 𝔤 y ^ 3 = LieAlgebra.ad ℂ 𝔤 y →
    killingForm ℂ 𝔤 x y = 0 → x = 0 ∨ y = 0
end PureShimura.BinaryPolynomialImpl
