import P.ArithmeticDynamics.UniformPreperiodicity.ProjectiveEndomorphisms
set_option autoImplicit false

namespace DynamicalSmallPoints

def NumberFieldFinrankCondition_83 : Prop := ∀ δ, 2 ≤ δ → ∃ c κ : ℕ, ∀ (K : Type) [Field K] [NumberField K] (f : ProjectiveEndomorphism K 2 δ) (x : Fin 3 → K),
  x ≠ 0 → ¬ f.IsPreperiodicPt x → 1 ≤ (δ : ℝ) ^ (c * Module.finrank ℚ K ^ κ) * f.canon x

end DynamicalSmallPoints
