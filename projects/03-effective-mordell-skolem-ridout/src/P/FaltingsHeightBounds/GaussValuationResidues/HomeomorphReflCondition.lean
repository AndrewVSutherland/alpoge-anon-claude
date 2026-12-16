module
public import P.FaltingsHeightBounds.GaussValuationExtensions.ArithmeticAbelianHeightsCondition

@[expose] public section

noncomputable section
namespace Arithmetic.AbelianHeights.Dual.ValuationAlgebraMapCondition_2
open Polynomial
open scoped NNReal

def ValuationMvPolynomialCondition_2 : Prop := ∀ (F : Type) [Field F] [Algebra AlgebraicClosureCarrier F] (s : FieldPointAbsoluteValueStrictData) (v : Valuation F ℝ≥0) (g : ℕ)
  (T : Fin g → F) (y : F) (Q G : (MvPolynomial (Fin g) AlgebraicClosureCarrier)[X]),
  (∀ c, v (algebraMap AlgebraicClosureCarrier F c) = s.v c) → (∀ i, v (T i) ≤ 1) → v y ≤ 1 →
  (∀ k d, s.v ((Q.coeff k).coeff d) ≤ 1) → (∀ k d, s.v ((G.coeff k).coeff d) ≤ 1) →
  Q.eval₂ (MvPolynomial.aeval T).toRingHom y = 0 → v (MvPolynomial.aeval T Q.leadingCoeff) = 1 →
  v (G.eval₂ (MvPolynomial.aeval T).toRingHom y) = 1 →
  ∃ (t : Fin g → AlgebraicClosureCarrier) (η : AlgebraicClosureCarrier), (∀ i, s.v (t i) ≤ 1) ∧ s.v η ≤ 1 ∧ (Q.map (MvPolynomial.eval t)).eval η = 0 ∧
    s.v (MvPolynomial.eval t Q.leadingCoeff) = 1 ∧ s.v ((G.map (MvPolynomial.eval t)).eval η) = 1

def HomeomorphReflCondition : Prop := ∀ (L : Type) [Field L] [IsAlgClosed L] (w : Valuation L ℝ≥0) (q : L[X]) (e : L) (ρ : ℝ≥0),
  q.Monic → (∀ i, w (q.coeff i) ≤ 1) → w e ≤ 1 → w (q.eval e) ≤ ρ → ρ < 1 → w (q.derivative.eval e) = 1 →
  ∃ z, q.IsRoot z ∧ w (e - z) ≤ ρ ∧ w (q.derivative.eval z) = 1

end Arithmetic.AbelianHeights.Dual.ValuationAlgebraMapCondition_2
