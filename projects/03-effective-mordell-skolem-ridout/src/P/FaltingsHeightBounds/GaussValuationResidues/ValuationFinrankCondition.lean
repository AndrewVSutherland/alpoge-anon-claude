module
public import P.FaltingsHeightBounds.GaussValuationExtensions.ArithmeticAbelianHeightsCondition

@[expose] public section

noncomputable section
namespace Arithmetic.AbelianHeights.Dual.Lift
open Module Polynomial IntermediateField
open scoped NNReal

def PrimeFinrankCondition_2 : Prop := ArithmeticAbelianHeightsCondition_35 fun E F _ _ _ _ _ _ => ∀ (l : ℕ) (σ : F ≃ₐ[E] F), l.Prime →
  finrank E F = l → σ ≠ 1 → ∃ (ζ : AlgebraicClosureCarrier) (z : F), IsPrimitiveRoot ζ l ∧ z ≠ 0 ∧
    σ z = algebraMap AlgebraicClosureCarrier F ζ * z ∧ z ^ l ∈ Set.range (algebraMap E F) ∧ E⟮z⟯ = ⊤

def UpdateConditionValuationCondition : Prop := CharZeroMatrixCondition → CharZeroAlgebraMapCondition → PrimeIsPrimitiveRootCondition → IsAlgebraicValuationCondition_3 → ArithmeticConditionCondition_2 → UpdateCondition → ValuationFinrankCondition →
  ArithmeticAbelianHeightsCondition_35 fun E F _ _ _ _ _ _ => ∀ (s : FieldPointAbsoluteValueStrictData) (g : ℕ) (v : Valuation E ℝ≥0) (T x : Fin g → E) (φ ψ f u : E)
    (σ : F ≃ₐ[E] F) (z : F) (ζ c : AlgebraicClosureCarrier), finrank E F = s.p → ValuationPlaceFrameData s v T →
    natDegreeIdentity AlgebraicClosureCarrier φ x = natDegreeIdentity AlgebraicClosureCarrier ψ T → IsPrimitiveRoot ζ s.p → s.v (ζ - 1) < s.v c → s.v c ≤ 1 → v u ≤ 1 →
    (∀ t, 1 ≤ v (u - t ^ s.p)) → v f = 1 → f = 1 + algebraMap AlgebraicClosureCarrier E c ^ s.p * u → z ^ s.p = algebraMap E F f →
    σ z = algebraMap AlgebraicClosureCarrier F ζ * z → ∃ w : Valuation F ℝ≥0,
      ArithmeticConditionCondition s w (natDegreeIdentity AlgebraicClosureCarrier (algebraMap E F φ) (algebraMap E F ∘ x)) (v ψ * (s.v (ζ - 1) / s.v c) ^ (s.p - 1)) ∧
        ∀ y, w (σ y - y) * s.v c ≤ s.v (ζ - 1) * w y

def ValuationCondition_30 : Prop := CharZeroMatrixCondition → PrimeIsPrimitiveRootCondition → ValuationAlgebraMapCondition_2 → ArithmeticAbelianHeightsCondition_48 fun E _ _ s v =>
  ∀ (g : ℕ) (T : Fin g → E) (ψ f : E) (c : AlgebraicClosureCarrier) (r : ℝ≥0), ValuationPlaceFrameData s v T → ψ ≠ 0 → v (f - 1) ≤ r →
    r < 1 → c ≠ 0 → s.v c < 1 → ∃ (v' : Valuation E ℝ≥0) (T' : Fin g → E) (k : AlgebraicClosureCarrier), ArithmeticCondition_4 s v' ∧
      OrthonormalCondition v' T' ∧ natDegreeIdentity AlgebraicClosureCarrier ψ T = natDegreeIdentity AlgebraicClosureCarrier (ψ * algebraMap AlgebraicClosureCarrier E c ^ g) T' ∧ v' ψ = v ψ ∧ k ≠ 0 ∧
        v' (f / algebraMap AlgebraicClosureCarrier E k ^ s.p - 1) ≤ r * s.v c

def ValuationFinrankCondition_2 : Prop := PrimeIsPrimitiveRootCondition → ArithmeticAbelianHeightsCondition_35 fun E F _ _ _ _ _ _ => ∀ (s : FieldPointAbsoluteValueStrictData)
  (v : Valuation F ℝ≥0) (ζ : AlgebraicClosureCarrier) (z : F) (f : E), finrank E F = s.p →
    (∀ c, v (algebraMap AlgebraicClosureCarrier F c) = s.v c) → IsPrimitiveRoot ζ s.p → E⟮z⟯ = ⊤ → z ^ s.p = algebraMap E F f →
    v (algebraMap E F f - 1) ≤ s.v (ζ - 1) ^ s.p → IsIntegralAlgebraMapCondition E v ((z - 1) / algebraMap AlgebraicClosureCarrier F (ζ - 1))

end Arithmetic.AbelianHeights.Dual.Lift
