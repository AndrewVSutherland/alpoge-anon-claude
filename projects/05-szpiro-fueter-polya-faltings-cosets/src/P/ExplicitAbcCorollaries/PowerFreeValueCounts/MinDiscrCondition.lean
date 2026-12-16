module
public import P.ExplicitAbcCorollaries.PowerFreeValueCounts.MinDiscr
public import P.ExplicitAbcCorollaries.SquarefreeValueDensities.IccCardCondition
public import P.ExplicitAbcCorollaries.PowerFreeValueCounts.CastRingHomSeparableCondition3

@[expose] public section

namespace Arithmetic.PolynomialAbcCorollaries.ExplicitInequalitiesImpl
open Polynomial

def CastRingHomSeparableCondition_36 : Prop :=
  ∀ f : ℤ[X], (f.map (Int.castRingHom ℚ)).Separable → 1 ≤ f.natDegree →
    f.resultant (derivative f) f.natDegree (f.natDegree - 1) ≠ 0 ∧
      ∃ u w : ℤ[X], u * f + w * derivative f = C (f.resultant (derivative f) f.natDegree (f.natDegree - 1))

def NatDegreeCoeffCondition_9 : Prop :=
  ∀ (f g : ℤ[X]) (m n B : ℕ), f.natDegree ≤ m → g.natDegree ≤ n → (∀ i, |f.coeff i| ≤ (B : ℤ)) →
    (∀ i, |g.coeff i| ≤ (B : ℤ)) → |f.resultant g m n| ≤ (((m + n).factorial * B ^ (m + n) : ℕ) : ℤ)

def CastRingHomSeparableCondition_35 : Prop :=
  ∀ f : ℤ[X], (f.map (Int.castRingHom ℚ)).Separable → 1 ≤ f.natDegree → ∀ H : ℕ, (∀ i, |f.coeff i| ≤ (H : ℤ)) →
    ∃ (u w : ℤ[X]) (D : ℤ), D ≠ 0 ∧ |D| ≤ (minDiscr f.natDegree H : ℤ) ∧ u * f + w * derivative f = C D

def CastRingHomSeparableCondition_44 : Prop :=
  ∀ (f : ℤ[X]) (H k : ℕ), (f.map (Int.castRingHom ℚ)).Separable → 1 ≤ f.natDegree → (∀ i, |f.coeff i| ≤ (H : ℤ)) →
    1 ≤ k → ∀ d : ℕ, Squarefree d →
      rootCountMod f (d ^ k) ≤ minDiscr_2 f.natDegree H k * f.natDegree ^ d.primeFactors.card

def PrimeFactorsCardCondition_3 : Prop :=
  ∀ r M n : ℕ, 1 ≤ M → 1 ≤ n →
    (r : ℝ) ^ n.primeFactors.card ≤ (arithmeticExplicitInequalities_3 r M : ℝ) * (n : ℝ) ^ (1 / (M : ℝ))

def IocCondition_3 : Prop :=
  ∀ (M : ℕ) (s : ℝ), 1 ≤ M → 1 + 1 / (M : ℝ) ≤ s → ∀ Y Z : ℕ, 1 ≤ Y →
    ∑ d ∈ Finset.Ioc Y Z, (d : ℝ) ^ (-s) ≤ (M : ℝ) * (Y : ℝ) ^ (1 - s)

def SquarefreeIccCondition : Prop :=
  ∀ (f : ℤ[X]) (k K M : ℕ), 2 ≤ k → 2 ≤ M →
    (∀ d : ℕ, Squarefree d → (rootCountMod f (d ^ k) : ℝ) ≤ (K : ℝ) * (d : ℝ) ^ (1 / (M : ℝ))) →
      ∀ Y : ℕ, 1 ≤ Y →
        |powerFreeDensity f k - ∑ d ∈ Finset.Icc 1 Y, (ArithmeticFunction.moebius d : ℝ) * rootCountMod f (d ^ k) / (d : ℝ) ^ k| ≤
          2 * (K : ℝ) * (Y : ℝ) ^ (1 + 1 / (M : ℝ) - k)

def CastRingHomSeparableCondition_40 : Prop :=
  ∀ (f : ℤ[X]) (H k : ℕ), (f.map (Int.castRingHom ℚ)).Separable → 1 ≤ f.natDegree → (∀ i, |f.coeff i| ≤ (H : ℤ)) →
    1 ≤ k → ∀ d : ℕ, Squarefree d →
      (rootCountMod f (d ^ k) : ℝ) ≤ ((minDiscr_2 f.natDegree H k * arithmeticExplicitInequalities_3 f.natDegree 100 : ℕ) : ℝ) *
        (d : ℝ) ^ (1 / (100 : ℝ))

def NatDegreeCoeffCondition_11 : Prop :=
  ∀ (f : ℤ[X]) (H N : ℕ), 1 ≤ f.natDegree → 1 ≤ N → (∀ i, |f.coeff i| ≤ (H : ℤ)) →
    ∀ m X : ℕ, 1 ≤ m → m ≤ X → f.eval ((m : ℕ) : ℤ) ≠ 0 →
      (2 : ℝ) ^ (f.eval ((m : ℕ) : ℤ)).natAbs.primeFactors.card ≤
        (arithmeticExplicitInequalities_15 f.natDegree H N : ℝ) * (X : ℝ) ^ (1 / (4 * (N : ℝ)))

def MinDiscrCondition : Prop := CastRingHomSeparableCondition_47 minDiscr_3

end Arithmetic.PolynomialAbcCorollaries.ExplicitInequalitiesImpl
