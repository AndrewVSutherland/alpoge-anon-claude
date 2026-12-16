module
public import P.SzpiroConjecture.CanonicalHeightBounds.NegCubicDiscr

@[expose] public section

namespace Corollaries

open AbcStatement Real Polynomial

def xDen {A B : ℤ} : ShortWeierstrassPoint A B → ℕ
  | .zero => 0
  | .some x _ _ => x.den

def IsSIntegralPoint {A B : ℤ} (S : Finset ℕ) : ShortWeierstrassPoint A B → Prop
  | .zero => False
  | .some x _ _ => ∀ p ∈ x.den.primeFactors, p ∈ S

def PrimeConditionIsOfFinAddOrder_14 : Prop :=
  ∃ N : ℕ, ∀ A B : ℤ, negCubicDiscr A B ≠ 0 → IsScalingMinimal A B → ∀ P : ShortWeierstrassPoint A B,
    ¬ IsOfFinAddOrder P → ∀ n : ℤ, IsIntegralPoint (n • P) → n.natAbs ≤ N

def CorollariesCondition_638 : Prop := PrimeConditionIsOfFinAddOrder → LogMaxCondition_2 → PrimeConditionIsOfFinAddOrder_14

def PrimeConditionIsOfFinAddOrder_13 : Prop :=
  ∃ C : ℝ, ∀ A B : ℤ, negCubicDiscr A B ≠ 0 → IsScalingMinimal A B → ∀ P : ShortWeierstrassPoint A B,
    ¬ IsOfFinAddOrder P → ∀ (S : Finset ℕ) (n : ℤ), IsSIntegralPoint S (n • P) →
      (n : ℝ) ^ 2 ≤ C * (1 + (∑ p ∈ S, Real.log p) / logCurveHeight A B)

def SuperellipticConditionInProof_3 : Prop := PrimeConditionIsOfFinAddOrder → SuperellipticImpl → PrimeConditionIsOfFinAddOrder_13

def PrimeConditionIsOfFinAddOrder_10 : Prop :=
  ∃ N : ℕ, ∀ A B : ℤ, negCubicDiscr A B ≠ 0 → IsScalingMinimal A B → ∀ P : ShortWeierstrassPoint A B,
    ¬ IsOfFinAddOrder P → ∀ n : ℕ, N ≤ n → ∃ p : ℕ, p.Prime ∧ p ∣ xDen (n • P) ∧
      ∀ m : ℕ, 0 < m → m < n → ¬ p ∣ xDen (m • P)

def CorollariesCondition_596 : Prop :=
  CorollariesCondition_24 → NaiveHeightLogMaxCondition → CorollariesCondition_638

def DenPrimeFactorsCondition_2 : Prop :=
  ∃ c : ℝ, ∀ A B : ℤ, negCubicDiscr A B ≠ 0 → ∀ (S : Finset ℕ) (x y : ℚ),
    y ^ 2 = x ^ 3 + A * x + B → (∀ p ∈ x.den.primeFactors, p ∈ S) →
      Height.logHeight₁ x ≤ c * (1 + logCurveHeight A B + ∑ p ∈ S, Real.log p)

def SuperellipticConditionInProof_2 : Prop := SuperellipticImpl → DenPrimeFactorsCondition_2

def CorollariesCondition_558 : Prop :=
  CorollariesCondition_24 → NaiveHeightLogMaxCondition → DenPrimeFactorsCondition_2 → PrimeConditionIsOfFinAddOrder → PrimeConditionIsOfFinAddOrder_13

def DenCondition : Prop :=
  ∀ (A B : ℤ) (x y : ℚ), y ^ 2 = x ^ 3 + A * x + B →
    ∃ b : ℕ, x.den = b ^ 2 ∧ ∃ w : ℤ, y * (b : ℚ) ^ 3 = w

def HeightLogHeightCondition_7 : Prop :=
  ∀ ε > (0 : ℝ), ∃ C : ℝ, ∀ A B : ℤ, negCubicDiscr A B ≠ 0 → ∀ x y : ℚ, y ≠ 0 →
    y ^ 2 = x ^ 3 + A * x + B →
      (1 / 2 - ε) * Height.logHeight₁ x ≤ Real.log (naturalRadical x.den) + C * logCurveHeight A B

def PrimeDenCondition_5 : Prop :=
  ∀ A B : ℤ, negCubicDiscr A B ≠ 0 → ∀ p : ℕ, p.Prime → ∀ P Q : ShortWeierstrassPoint A B,
    p ∣ xDen P → p ∣ xDen Q → p ∣ xDen (-P) ∧ p ∣ xDen (P + Q)

def IsOfFinAddOrderPrimeCondition : Prop :=
  ∀ A B : ℤ, negCubicDiscr A B ≠ 0 → ∀ P : ShortWeierstrassPoint A B, ¬ IsOfFinAddOrder P → ∀ n : ℕ, 2 ≤ n →
    (∀ p : ℕ, p.Prime → p ∣ xDen (n • P) → ∃ m : ℕ, 0 < m ∧ m < n ∧ p ∣ xDen (m • P)) →
      naturalRadical (xDen (n • P)) ^ 2 ∣ ∏ l ∈ n.primeFactors, xDen ((n / l) • P)

def DenConditionCondition_2 : Prop := PrimeDenCondition_5 → DenCondition → IsOfFinAddOrderPrimeCondition

def PrimeFactorsCardCondition_4 : Prop :=
  ∀ n : ℕ, 1 ≤ n → ∑ l ∈ n.primeFactors, (1 : ℝ) / (l : ℝ) ^ 2 ≤ 3 / 4 ∧
    (n.primeFactors.card : ℝ) ≤ Real.logb 2 n

def CorollariesCondition_575 : Prop :=
  CorollariesCondition_24 → NaiveHeightLogMaxCondition → HeightLogHeightCondition_7 → IsOfFinAddOrderPrimeCondition → PrimeFactorsCardCondition_4 →
    PrimeConditionIsOfFinAddOrder → PrimeConditionIsOfFinAddOrder_10

end Corollaries
