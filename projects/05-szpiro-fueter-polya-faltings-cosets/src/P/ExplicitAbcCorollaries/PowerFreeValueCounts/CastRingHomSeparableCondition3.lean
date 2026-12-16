module
public import P.ExplicitAbcCorollaries.PowerFreeValueCounts.RootCountMod

@[expose] public section

namespace Arithmetic.PolynomialAbcCorollaries.ExplicitInequalitiesImpl
open Polynomial

def CastRingHomSeparableCondition_49 (Cb : ℕ → ℕ → ℕ → ℕ) : Prop :=
  ∀ (f : ℤ[X]) (H A : ℕ), (f.map (Int.castRingHom ℚ)).Separable → 1 ≤ f.natDegree → (∀ i, |f.coeff i| ≤ (H : ℤ)) →
    NatDegreeCastRingHomCondition (3 * f.natDegree) (1 / 4) A → ∀ X : ℕ,
      (heightOneSpectrumValuation_4 f X : ℝ) ≤ (Cb f.natDegree H A : ℝ) * (X : ℝ) ^ (1 - 1 / ((8 * f.natDegree * (A + 1) : ℕ) : ℝ))

def CastRingHomSeparableCondition_47 (S : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ) : Prop :=
  ∀ (f : ℤ[X]) (H k N Cb : ℕ), (f.map (Int.castRingHom ℚ)).Separable → 1 ≤ f.natDegree → (∀ i, |f.coeff i| ≤ (H : ℤ)) →
    2 ≤ k → 8 ≤ N → (∀ X : ℕ, (heightOneSpectrumValuation_4 f X : ℝ) ≤ (Cb : ℝ) * (X : ℝ) ^ (1 - 1 / (N : ℝ))) → ∀ X : ℕ,
      |(powerFreeCount f k X : ℝ) - powerFreeDensity f k * X| ≤ (S f.natDegree H k N Cb : ℝ) * (X : ℝ) ^ (1 - 1 / ((2 * N : ℕ) : ℝ))

end Arithmetic.PolynomialAbcCorollaries.ExplicitInequalitiesImpl
