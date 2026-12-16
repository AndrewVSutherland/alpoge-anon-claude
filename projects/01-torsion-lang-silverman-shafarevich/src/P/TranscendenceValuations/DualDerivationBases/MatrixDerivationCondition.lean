import P.ArithmeticDynamics.UniformPreperiodicity.ProjectiveEndomorphisms
set_option autoImplicit false

namespace ProjectivizationRepTheory

def MatrixDerivationCondition : Prop := ∀ N δ d, 2 ≤ δ → ∃ B : ℕ, ∀ (K : Type) [Field K] [NumberField K] (f : DynamicalSmallPoints.ProjectiveEndomorphism K N δ),
  Module.finrank ℚ K ≤ d → {x : Projectivization K (Fin (N + 1) → K) | B * f.canon x.rep ≤ 1}.encard ≤ B

end ProjectivizationRepTheory
