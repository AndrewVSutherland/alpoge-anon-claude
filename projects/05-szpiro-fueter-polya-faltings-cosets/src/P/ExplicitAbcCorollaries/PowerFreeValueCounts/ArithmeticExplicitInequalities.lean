module
public import P.ExplicitAbcCorollaries.PowerFreeValueCounts.RootCountMod
public import P.ExplicitAbcCorollaries.PowerFreeValueCounts.ArithmeticCondition
public import P.ExplicitAbcCorollaries.PowerFreeValueCounts.ArithmeticExplicitInequalities3

@[expose] public section

namespace Arithmetic.PolynomialAbcCorollaries.ExplicitInequalitiesImpl
open Polynomial

def CastRingHomSeparableCondition_3 (K : ℕ → ℕ → ℕ → ℕ) : Prop :=
  ∀ f : ℤ[X], (f.map (Int.castRingHom ℚ)).Separable → ∀ H n : ℕ, (∀ i, |f.coeff i| ≤ (H : ℤ)) →
    ∀ a b : ℤ, IsCoprime a b → b * Corollaries.rangeNatDegree f a b ≠ 0 →
      max |(a : ℝ)| |(b : ℝ)| ^ ((f.natDegree : ℝ) - 1 - 1 / ((n : ℝ) + 1)) ≤
        (K f.natDegree H n : ℝ) * (AbcStatement.naturalRadical (b * Corollaries.rangeNatDegree f a b).natAbs : ℝ)

def CastRingHomSeparableCondition_8 (E : ℕ → ℕ → ℕ) : Prop :=
  ∀ q n : ℕ, ∀ f : ℤ[X], (f.map (Int.castRingHom ℚ)).Separable → f.natDegree = q → ∀ H : ℕ, 2 ≤ H →
    (∀ i, |f.coeff i| ≤ (H : ℤ)) → ∀ a b : ℤ, IsCoprime a b → b * Corollaries.rangeNatDegree f a b ≠ 0 →
      max |(a : ℝ)| |(b : ℝ)| ^ ((q : ℝ) - 1 - 1 / ((n : ℝ) + 1)) ≤
        (H : ℝ) ^ E q n * (AbcStatement.naturalRadical (b * Corollaries.rangeNatDegree f a b).natAbs : ℝ)

def arithmeticExplicitInequalities_5 (T : ℕ → ℕ → ℕ) (q n : ℕ) : ℕ := 3 * q * T (q + 1) n

end Arithmetic.PolynomialAbcCorollaries.ExplicitInequalitiesImpl
