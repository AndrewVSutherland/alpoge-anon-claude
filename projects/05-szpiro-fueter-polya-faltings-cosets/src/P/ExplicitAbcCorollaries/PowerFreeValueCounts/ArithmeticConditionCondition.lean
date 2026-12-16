module
public import P.ExplicitAbcCorollaries.PowerFreeValueCounts.ArithmeticExplicitInequalities

@[expose] public section

namespace Arithmetic.PolynomialAbcCorollaries.ExplicitInequalitiesImpl
open Polynomial Arithmetic.IntegerAbcCorollaries.ExplicitInequalitiesImpl

def CastRingHomSeparableCondition_26 : Prop :=
  ∀ T : ℕ → ℕ → ℕ, ArithmeticCondition_44 T → ∀ f : ℤ[X], (f.map (Int.castRingHom ℚ)).Separable → 2 ≤ f.natDegree →
    ∀ H n : ℕ, (∀ i, |f.coeff i| ≤ (H : ℤ)) → ∀ a b : ℤ, IsCoprime a b → b * Corollaries.rangeNatDegree f a b ≠ 0 →
      max |(a : ℝ)| |(b : ℝ)| ^ ((f.natDegree : ℝ) - 1 - 1 / ((n : ℝ) + 1)) ≤
        Real.exp (((f.natDegree : ℝ) - 1 - 1 / ((n : ℝ) + 1)) * T (f.natDegree + 1) n * (1 + Real.log H)) *
          (AbcStatement.naturalRadical (b * Corollaries.rangeNatDegree f a b).natAbs : ℝ)

def NatDegreeCorollariesCondition : Prop :=
  ∀ f : ℤ[X], f.natDegree ≤ 1 → ∀ (n : ℕ) (a b : ℤ), b * Corollaries.rangeNatDegree f a b ≠ 0 →
    max |(a : ℝ)| |(b : ℝ)| ^ ((f.natDegree : ℝ) - 1 - 1 / ((n : ℝ) + 1)) ≤
      (AbcStatement.naturalRadical (b * Corollaries.rangeNatDegree f a b).natAbs : ℝ)

def ExpLogCondition_3 : Prop :=
  ∀ d H A n : ℕ, Real.exp (((d : ℝ) - 1 - 1 / ((n : ℝ) + 1)) * A * (1 + Real.log H)) ≤ ((3 ^ (d * A * (1 + H)) : ℕ) : ℝ)

def ExpLogCondition_4 : Prop :=
  ∀ q H A n : ℕ, 2 ≤ H → Real.exp (((q : ℝ) - 1 - 1 / ((n : ℝ) + 1)) * A * (1 + Real.log H)) ≤ (H : ℝ) ^ (3 * q * A)

def ArithmeticConditionCondition_109 : Prop := ∀ T : ℕ → ℕ → ℕ, ArithmeticCondition_44 T → CastRingHomSeparableCondition_3 (arithmeticExplicitInequalities_4 T)

def ArithmeticConditionCondition_95 : Prop := ∀ T : ℕ → ℕ → ℕ, ArithmeticCondition_44 T → CastRingHomSeparableCondition_8 (arithmeticExplicitInequalities_5 T)

end Arithmetic.PolynomialAbcCorollaries.ExplicitInequalitiesImpl
