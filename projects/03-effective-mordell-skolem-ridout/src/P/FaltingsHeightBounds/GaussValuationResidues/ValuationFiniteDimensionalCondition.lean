module
public import P.FaltingsHeightBounds.GaussValuationExtensions.ArithmeticAbelianHeightsCondition

@[expose] public section

noncomputable section

namespace Arithmetic.AbelianHeights.Dual.ValuationFinrankCondition

open Module Polynomial
open scoped NNReal

def ValuationComapCondition_4 : Prop := ArithmeticAbelianHeightsCondition_35 fun E F _ _ _ _ _ _ => ∀ (s : FieldPointAbsoluteValueStrictData) (v : Valuation F ℝ≥0) (p : ℕ) (y : F)
  (β : ℕ → AlgebraicClosureCarrier) (u : E), 0 < p → ArithmeticCondition_4 s (v.comap (algebraMap E F)) →
  y ^ p + ∑ j ∈ Finset.range p, algebraMap AlgebraicClosureCarrier F (β j) * y ^ j = algebraMap E F u →
  (∀ x : F, ∃ a : Fin p → E, x = ∑ j, algebraMap E F (a j) * y ^ (j : ℕ)) →
  (∀ a : Fin p → E, v (∑ j, algebraMap E F (a j) * y ^ (j : ℕ)) =
    Finset.univ.sup fun j => v (algebraMap E F (a j))) →
  ArithmeticCondition_4 s v

def ValuationFiniteDimensionalCondition : Prop := ArithmeticAbelianHeightsCondition_35 fun E F _ _ _ _ _ _ => ∀ (v : Valuation F ℝ≥0) (g p : ℕ) (T : Fin g → E)
  (i : Fin g) (y : F) (β : ℕ → AlgebraicClosureCarrier), CharZeroMatrixCondition → FiniteDimensional E F →
  OrthonormalCondition (v.comap (algebraMap E F)) T → v y ≤ 1 → (∀ j < p, v (algebraMap AlgebraicClosureCarrier F (β j)) ≤ 1) →
  y ^ p + ∑ j ∈ Finset.range p, algebraMap AlgebraicClosureCarrier F (β j) * y ^ j = algebraMap E F (T i) →
  (∀ x : F, v x ≤ 1 → ∃ a : Fin p → E, x = ∑ j, algebraMap E F (a j) * y ^ (j : ℕ) ∧
    ∀ j, v (algebraMap E F (a j)) ≤ 1) →
  OrthonormalCondition v (Function.update (algebraMap E F ∘ T) i y)

end Arithmetic.AbelianHeights.Dual.ValuationFinrankCondition
