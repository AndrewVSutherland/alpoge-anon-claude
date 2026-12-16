module
public import P.SzpiroConjecture.CanonicalHeightBounds.ComputableMaxFactorialCondition
public import P.SzpiroConjecture.DiophantineCorollaries.XDen
public import P.SzpiroConjecture.DiophantineCorollaries.DenConditionCondition

@[expose] public section

namespace Corollaries

open AbcStatement Real Polynomial

def CastRingHomSeparableCondition_43 (E : ℕ) : Prop :=
  ∀ f : ℤ[X], (f.map (Int.castRingHom ℚ)).Separable → f.natDegree = 3 → ∀ H : ℝ, 2 ≤ H →
    (∀ i, |(f.coeff i : ℝ)| ≤ H) → ∀ a b : ℤ, IsCoprime a b → b * rangeNatDegree f a b ≠ 0 →
      max |(a : ℝ)| |(b : ℝ)| ^ ((3 : ℝ) - 1 - 1 / 16) ≤
        H ^ (E : ℝ) * (naturalRadical (b * rangeNatDegree f a b).natAbs : ℝ)

def IntegralMultipleBound (N : ℕ) : Prop :=
  ∀ A B : ℤ, negCubicDiscr A B ≠ 0 → IsScalingMinimal A B → ∀ P : ShortWeierstrassPoint A B,
    ¬ IsOfFinAddOrder P → ∀ n : ℤ, IsIntegralPoint (n • P) → n.natAbs ≤ N

def SIntegralMultipleBound (C : ℕ) : Prop :=
  ∀ A B : ℤ, negCubicDiscr A B ≠ 0 → IsScalingMinimal A B → ∀ P : ShortWeierstrassPoint A B,
    ¬ IsOfFinAddOrder P → ∀ (S : Finset ℕ) (n : ℤ), IsSIntegralPoint S (n • P) →
      (n : ℝ) ^ 2 ≤ C * (1 + (∑ p ∈ S, Real.log p) / logCurveHeight A B)

def EllipticPrimitiveDivisorBound (N : ℕ) : Prop :=
  ∀ A B : ℤ, negCubicDiscr A B ≠ 0 → IsScalingMinimal A B → ∀ P : ShortWeierstrassPoint A B,
    ¬ IsOfFinAddOrder P → ∀ n : ℕ, N ≤ n → ∃ p : ℕ, p.Prime ∧ p ∣ xDen (n • P) ∧
      ∀ m : ℕ, 0 < m → m < n → ¬ p ∣ xDen (m • P)

def integralMultipleIndexBound (K c : ℕ) : ℕ := (c + corollariesInProof_13) * maxRangeFactorial K

def sIntegralMultipleConstant (K c : ℕ) : ℕ := (7 * c + corollariesInProof_13) * maxRangeFactorial K

def primitiveDivisorThreshold (K E : ℕ) : ℕ := 2 * (8 * maxRangeFactorial K * (2 * E + 20) + 1) + 1

def MaxConditionCorollariesCondition : Prop :=
  ∀ K c : ℕ, PrimeConditionMaxCondition (1 / 50) K → MaxCondition_3 c →
    IntegralMultipleBound (integralMultipleIndexBound K c)

def CorollariesCondition_225 : Prop :=
  ∀ K c : ℕ, PrimeConditionMaxCondition (1 / 50) K → NumberFieldFinrankCondition_109 1 3 {2} c →
    SIntegralMultipleBound (sIntegralMultipleConstant K c)

def CorollariesCondition_211 : Prop :=
  ∀ K E : ℕ, PrimeConditionMaxCondition (1 / 50) K → CastRingHomSeparableCondition_43 E →
    EllipticPrimitiveDivisorBound (primitiveDivisorThreshold K E)

def ComputableCondition_98 : Prop :=
  Computable₂ integralMultipleIndexBound ∧ Computable₂ sIntegralMultipleConstant ∧
    Computable₂ primitiveDivisorThreshold

def DenPrimeFactorsCondition (c : ℝ) : Prop :=
  ∀ A B : ℤ, negCubicDiscr A B ≠ 0 → ∀ (S : Finset ℕ) (x y : ℚ),
    y ^ 2 = x ^ 3 + A * x + B → (∀ p ∈ x.den.primeFactors, p ∈ S) →
      Height.logHeight₁ x ≤ c * (1 + logCurveHeight A B + ∑ p ∈ S, Real.log p)

def HeightLogHeightCondition_8 (ε C : ℝ) : Prop :=
  ∀ A B : ℤ, negCubicDiscr A B ≠ 0 → ∀ x y : ℚ, y ≠ 0 → y ^ 2 = x ^ 3 + A * x + B →
    (1 / 2 - ε) * Height.logHeight₁ x ≤ Real.log (naturalRadical x.den) + C * logCurveHeight A B

def CorollariesMaxConditionCondition : Prop :=
  ∀ c D : ℕ, CorollariesCondition_24 → NaiveHeightCondition corollariesInProof_13 → PrimeConditionIsOfFinAddOrder_2 (1 / (D : ℝ)) →
    MaxCondition_3 c → IntegralMultipleBound ((c + corollariesInProof_13) * D)

def CorollariesCondition_224 : Prop :=
  ∀ c : ℕ, NumberFieldFinrankCondition_109 1 3 {2} c → DenPrimeFactorsCondition (2 * c)

def CorollariesCondition_110 : Prop :=
  ∀ c D : ℕ, CorollariesCondition_24 → NaiveHeightCondition corollariesInProof_13 →
    DenPrimeFactorsCondition (2 * c) → PrimeConditionIsOfFinAddOrder_2 (1 / (D : ℝ)) →
      SIntegralMultipleBound ((7 * c + corollariesInProof_13) * D)

def DenConditionCondition : Prop :=
  ∀ E : ℕ, DenCondition → CastRingHomSeparableCondition_43 E → HeightLogHeightCondition_8 (1 / 16) (E + 2)

def CorollariesCondition_237 : Prop :=
  ∀ D E : ℕ, CorollariesCondition_24 → NaiveHeightCondition corollariesInProof_13 →
    HeightLogHeightCondition_8 (1 / 16) (E + 2) → IsOfFinAddOrderPrimeCondition → PrimeFactorsCardCondition_4 →
      PrimeConditionIsOfFinAddOrder_2 (1 / (D : ℝ)) →
        EllipticPrimitiveDivisorBound (2 * (8 * D * (2 * E + 20) + 1) + 1)

end Corollaries
