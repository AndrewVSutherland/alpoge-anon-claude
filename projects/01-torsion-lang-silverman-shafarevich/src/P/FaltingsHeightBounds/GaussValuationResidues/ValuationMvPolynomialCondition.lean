module
public import P.FaltingsHeightBounds.GaussValuationExtensions.ArithmeticAbelianHeightsCondition

@[expose] public section

noncomputable section
namespace Arithmetic.AbelianHeights.Dual.ArithmeticConditionCondition_5
open MvPolynomial
open scoped NNReal

def ValuationDerivationCondition_2 : Prop := ∀ (F : Type) [Field F] [Algebra AlgebraicClosureCarrier F] (s : FieldPointAbsoluteValueStrictData) (v : Valuation F ℝ≥0) (g : ℕ)
  (T : Fin g → F), CharZeroMatrixCondition → ArithmeticCondition_4 s v → OrthonormalCondition v T → ∃ D : Fin g → Derivation AlgebraicClosureCarrier F F,
    (∀ i j, D j (T i) = if i = j then 1 else 0) ∧ (∀ j f, v f ≤ 1 → v (D j f) ≤ 1) ∧
      ∀ j f, v f < 1 → v (D j f) < 1

def ValuationMvPolynomialCondition_4 : Prop := ∀ (F : Type) [Field F] [Algebra AlgebraicClosureCarrier F] (s : FieldPointAbsoluteValueStrictData) (v : Valuation F ℝ≥0) (g : ℕ)
  (T : Fin g → F) (P : MvPolynomial (Fin g) AlgebraicClosureCarrier), (∀ c, v (algebraMap AlgebraicClosureCarrier F c) = s.v c) → (∀ i, v (T i) ≤ 1) →
  (∀ c, s.v c ≤ 1 → ∃ n : ℕ, 0 < n ∧ s.v (c ^ s.p ^ n - c) < 1) →
  (∀ m, s.v (P.coeff m) ≤ 1) → (∃ m, s.v (P.coeff m) = 1) → (∀ m, s.v (P.coeff m) = 1 → ∀ j, s.p ∣ m j) →
  0 < P.totalDegree → v (aeval T P) < 1 →
    ∃ Q : MvPolynomial (Fin g) AlgebraicClosureCarrier, (∀ m, s.v (Q.coeff m) ≤ 1) ∧ (∃ m, s.v (Q.coeff m) = 1) ∧
      Q.totalDegree < P.totalDegree ∧ v (aeval T Q) < 1

end Arithmetic.AbelianHeights.Dual.ArithmeticConditionCondition_5
