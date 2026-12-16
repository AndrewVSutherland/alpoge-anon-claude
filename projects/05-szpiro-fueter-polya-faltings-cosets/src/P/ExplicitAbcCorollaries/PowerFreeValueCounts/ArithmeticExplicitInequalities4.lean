module
public import P.ExplicitAbcCorollaries.PowerFreeValueCounts.CastRingHomSeparableCondition3
public import P.ExplicitAbcCorollaries.PowerFreeValueCounts.LocalResolutionData
public import P.ExplicitAbcCorollaries.SquarefreeValueDensities.PowerSavingExponent

@[expose] public section

namespace Arithmetic.PolynomialAbcCorollaries.ExplicitInequalitiesImpl
open Polynomial

def CastRingHomSeparableCondition_67 (C : ℕ → ℕ → ℕ → ℕ → ℕ) : Prop :=
  ∀ (f : ℤ[X]) (H k A : ℕ), (f.map (Int.castRingHom ℚ)).Separable → 1 ≤ f.natDegree → (∀ i, |f.coeff i| ≤ (H : ℤ)) →
    2 ≤ k → Arithmetic.BinaryForms.NumberFieldFinrankCondition_23 1 (3 * f.natDegree + 1) (1 / 4) A → ∀ X : ℕ,
      |(powerFreeCount f k X : ℝ) - powerFreeDensity f k * X| ≤
        (C f.natDegree H k A : ℝ) * (X : ℝ) ^ (1 - powerSavingExponent f.natDegree A / 2)

def arithmeticExplicitInequalities_45 (Cb : ℕ → ℕ → ℕ → ℕ) (S : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ) (r H k A : ℕ) : ℕ :=
  S r H k (8 * r * (A + 1)) (Cb r H A)

def ArithmeticExplicitInequalities_11 : Prop :=
  ∀ (Cb : ℕ → ℕ → ℕ → ℕ) (S : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ), CastRingHomSeparableCondition_49 Cb → CastRingHomSeparableCondition_47 S →
    CastRingHomSeparableCondition_67 (arithmeticExplicitInequalities_45 Cb S)

end Arithmetic.PolynomialAbcCorollaries.ExplicitInequalitiesImpl
