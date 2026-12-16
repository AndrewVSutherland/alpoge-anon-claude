module
public import P.ExplicitAbcCorollaries.PowerFreeValueCounts.ArithmeticConditionCondition

@[expose] public section

namespace Arithmetic.PolynomialAbcCorollaries.ExplicitInequalitiesImpl
open Polynomial Arithmetic.IntegerAbcCorollaries.ExplicitInequalitiesImpl

theorem abcStatementNaturalRadical_2 (hE : CastRingHomSeparableCondition_26) (hL : NatDegreeCorollariesCondition) (hP : ExpLogCondition_3) :
    ArithmeticConditionCondition_109 := by
  intro T hT f hsep H n hH a b hab hNeInProof
  have hradImpl : (0 : ℝ) ≤ (AbcStatement.naturalRadical (b * Corollaries.rangeNatDegree f a b).natAbs : ℝ) := Nat.cast_nonneg _
  rcases le_or_gt f.natDegree 1 with hd | hd
  · have hK : (1 : ℝ) ≤ (arithmeticExplicitInequalities_4 T f.natDegree H n : ℝ) := by
      unfold arithmeticExplicitInequalities_4
      exact_mod_cast Nat.one_le_pow _ _ (by norm_num)
    calc max |(a : ℝ)| |(b : ℝ)| ^ ((f.natDegree : ℝ) - 1 - 1 / ((n : ℝ) + 1))
        ≤ (AbcStatement.naturalRadical (b * Corollaries.rangeNatDegree f a b).natAbs : ℝ) := hL f hd n a b hNeInProof
      _ ≤ (arithmeticExplicitInequalities_4 T f.natDegree H n : ℝ) *
            (AbcStatement.naturalRadical (b * Corollaries.rangeNatDegree f a b).natAbs : ℝ) := le_mul_of_one_le_left hradImpl hK
  · calc max |(a : ℝ)| |(b : ℝ)| ^ ((f.natDegree : ℝ) - 1 - 1 / ((n : ℝ) + 1))
        ≤ Real.exp (((f.natDegree : ℝ) - 1 - 1 / ((n : ℝ) + 1)) * T (f.natDegree + 1) n * (1 + Real.log H)) *
            (AbcStatement.naturalRadical (b * Corollaries.rangeNatDegree f a b).natAbs : ℝ) := hE T hT f hsep hd H n hH a b hab hNeInProof
      _ ≤ (arithmeticExplicitInequalities_4 T f.natDegree H n : ℝ) *
            (AbcStatement.naturalRadical (b * Corollaries.rangeNatDegree f a b).natAbs : ℝ) :=
        mul_le_mul_of_nonneg_right (hP f.natDegree H (T (f.natDegree + 1) n) n) hradImpl

end Arithmetic.PolynomialAbcCorollaries.ExplicitInequalitiesImpl
