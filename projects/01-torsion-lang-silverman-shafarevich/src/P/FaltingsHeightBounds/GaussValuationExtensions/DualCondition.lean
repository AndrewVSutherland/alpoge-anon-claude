module
public import P.FaltingsHeightBounds.GaussValuationExtensions.ArithmeticAbelianHeightsCondition

@[expose] public section

noncomputable section
namespace Arithmetic.AbelianHeights.Dual
namespace RelIndexCondition_3
open MeasureTheory
open scoped ENNReal

def SubalgebraAdjoinCondition_2 : Prop := ∀ (J : Type) [Fintype J] (E : J → Type) [∀ j, Field (E j)] [∀ j, Algebra AlgebraicClosureCarrier (E j)]
  (F : Type) [Field F] [Algebra AlgebraicClosureCarrier F] (i : ∀ j, E j →ₐ[AlgebraicClosureCarrier] F) (R : ∀ j, Subalgebra AlgebraicClosureCarrier (E j)) (C : Type)
  [CommRing C] [Algebra AlgebraicClosureCarrier C], LinearIndependentAdjoinCondition i → ∀ ρ : ∀ j, R j →ₐ[AlgebraicClosureCarrier] C,
    ∃ ρ' : Algebra.adjoin AlgebraicClosureCarrier (⋃ j, i j '' (R j : Set (E j))) →ₐ[AlgebraicClosureCarrier] C,
      ∀ j (r : R j) (h : i j r ∈ Algebra.adjoin AlgebraicClosureCarrier (⋃ j, i j '' (R j : Set (E j)))), ρ' ⟨i j r, h⟩ = ρ j r

def DualCondition_5 : Prop := ∀ (J : Type) [Fintype J] (g G : ℕ) (e : Fin G ≃ J × Fin g)
  (f : J → (Fin g → ℂ) → ℝ≥0∞), (∀ j, ∫⁻ w, f j w < ∞) →
    ∫⁻ z : Fin G → ℂ, ∏ j, f j (fun k => z (e.symm (j, k))) = ∏ j, ∫⁻ w, f j w

end RelIndexCondition_3
end Arithmetic.AbelianHeights.Dual
