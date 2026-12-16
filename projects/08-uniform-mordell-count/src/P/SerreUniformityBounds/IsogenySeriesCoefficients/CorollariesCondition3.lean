module
public import P.SerreUniformityBounds.IsogenySeriesCoefficients.NumberFieldWeierstrassCurveCondition

@[expose] public section

namespace Corollaries

open PowerSeries

def PolynomialNatDegreeCondition_14 : Prop :=
  ∀ j₀ : ℤ, j₀ = 0 ∨ j₀ = 1728 → ∃ p : ℕ → Polynomial ℚ, (∀ n, (p n).natDegree ≤ n) ∧
    ∀ (K : Type) [Field K] [CharZero K] (u : K) (φ : K⟦X⟧), u ≠ 0 →
      (PowerSeriesCoeffCondition (j₀ : K) u φ ↔ ∀ n, coeff n φ = Polynomial.aeval u (p n))

def PolynomialNatDegreeCondition_12 : Prop :=
  ∀ (j₀ : ℤ) (p : ℕ → Polynomial ℚ), j₀ = 0 ∨ j₀ = 1728 → (∀ n, (p n).natDegree ≤ n) →
    (∀ (K : Type) [Field K] [CharZero K] (u : K), u ≠ 0 →
      PowerSeriesCoeffCondition (j₀ : K) u (PowerSeries.mk fun n => Polynomial.aeval u (p n))) →
    ∀ n, ∃ Q : Polynomial ℤ, Q.map (Int.castRingHom ℚ) =
        (((6 * (3 * n + 1).factorial : ℕ) : ℚ) ^ (100 * n)) • p n ∧
      ∀ i, (Q.coeff i).natAbs ≤ (6 * (3 * n + 1).factorial) ^ (200 * n)

def CorollariesCondition_303 : Prop := PolynomialNatDegreeCondition_14 → PolynomialNatDegreeCondition_12 → PolynomialNatDegreeCondition_3

end Corollaries
