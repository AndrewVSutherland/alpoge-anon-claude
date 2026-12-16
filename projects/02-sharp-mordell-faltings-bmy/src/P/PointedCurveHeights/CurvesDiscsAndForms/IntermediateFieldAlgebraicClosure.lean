import P.PointedCurveHeights.CurvesDiscsAndForms.IsPolarForm

open NumberField Module
open scoped LaurentSeries

namespace Arithmetic.MilnorWood

def IntermediateFieldAlgebraicClosure : Prop := ∀ (F : Type) [Field F] [NumberField F] (g : ℕ), 0 < g →
  ∃ (A : Subalgebra F F⸨X⸩) (χ : Fin 2 → A →ₐ[F] F) (I : Ideal A), IsPointedCurve g A ∧ extend A F = A ∧
    Function.Injective χ ∧ (I ≠ ⊥ ∧ I.IsRadical ∧ finrank F (A ⧸ I) = 2) ∧ ∀ m : ℕ, 0 < m → ∃ η θ : F⸨X⸩,
      (IsPluriform m A η ∧ IsPolarForm m χ η ∧ η.coeff 0 ≠ 0 ∧ ∀ σ, HasUnitMass m A η σ) ∧
      (IsPluriform m A θ ∧ IsPolarForm m χ θ ∧ θ.coeff 0 ≠ 0 ∧ ∀ v, IsIntegralForm m A θ v) ∧
      {v : FinitePlace F | v (θ.coeff 0) ≠ 1}.Finite

end Arithmetic.MilnorWood
