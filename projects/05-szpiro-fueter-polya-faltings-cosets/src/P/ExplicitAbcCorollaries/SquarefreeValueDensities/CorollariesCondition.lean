module
public import P.ExplicitAbcCorollaries.SquarefreeValueDensities.NatDegreeCastRingHomCondition
public import P.ExplicitAbcCorollaries.SquarefreeValueDensities.CastRingHomSeparableCondition2
public import P.ExplicitAbcCorollaries.PowerFreeValueCounts.MvPolynomialSquarefreeCondition

@[expose] public section

noncomputable section
namespace Arithmetic.PolynomialAbcCorollaries
open Polynomial

def ArithmeticCondition_260 : Prop := ∀ n t : ℕ, 2 ≤ n → ∃ A : ℝ, 0 ≤ A ∧ NatDegreeCastRingHomCondition n (1 / ((t : ℝ) + 1)) A

def CastRingHomSeparableCondition_42 : Prop :=
  ∀ f : ℤ[X], (f.map (Int.castRingHom ℚ)).Separable → ∀ k : ℕ, 2 ≤ k → powerFreeDensity f k = Corollaries.AlgebraMapCondition_6.rangeFilter_22 f k

def SquarefreePrimeConditionCondition : Prop := ∀ n : ℤ, Squarefree n ↔ IsPowerFree 2 n

def CastRingHomSeparableCondition_32 : Prop :=
  ∀ f : ℤ[X], (f.map (Int.castRingHom ℚ)).Separable → f.natDegree = 0 → ∀ k : ℕ, 2 ≤ k → ∀ X : ℕ,
    (powerFreeCount f k X : ℝ) = powerFreeDensity f k * X

def CastRingHomSeparableCondition_45 : Prop :=
  ∀ f : ℤ[X], (f.map (Int.castRingHom ℚ)).Separable → f.natDegree = 0 →
    (∀ l : ℕ, l.Prime → ∃ a : ℤ, IsCoprime a l ∧ ¬ ((l : ℤ) ^ 2 ∣ f.eval a)) →
      {p : ℕ | p.Prime ∧ Squarefree (f.eval (p : ℤ))}.Infinite

def PrimeIsCoprimeCondition_5 : Prop :=
  ∀ f : ℤ[X], (∀ l : ℕ, l.Prime → ∃ a : ℤ, IsCoprime a l ∧ ¬ ((l : ℤ) ^ 2 ∣ f.eval a)) → LocallySquarefreeOnUnits f

def CastRingHomSeparableCondition_59 : Prop :=
  ArithmeticCondition_260 → ∀ q : ℕ, ∀ ε > (0 : ℝ), ∃ A : ℝ, ∀ f : ℤ[X], (f.map (Int.castRingHom ℚ)).Separable →
    f.natDegree = q → ∀ H : ℝ, 2 ≤ H → (∀ i, |(f.coeff i : ℝ)| ≤ H) → ∀ a b : ℤ, IsCoprime a b →
      b * Corollaries.rangeNatDegree f a b ≠ 0 →
        max |(a : ℝ)| |(b : ℝ)| ^ ((q : ℝ) - 1 - ε) ≤
          H ^ A * (AbcStatement.naturalRadical (b * Corollaries.rangeNatDegree f a b).natAbs : ℝ)

def CorollariesCondition_458 : Prop := ArithmeticCondition_260 → Corollaries.CastRingHomSeparableCondition_2

end Arithmetic.PolynomialAbcCorollaries
