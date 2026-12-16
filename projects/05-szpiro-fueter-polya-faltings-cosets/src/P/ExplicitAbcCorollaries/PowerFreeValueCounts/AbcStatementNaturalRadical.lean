module
public import P.ExplicitAbcCorollaries.PowerFreeValueCounts.ArithmeticConditionCondition

@[expose] public section

namespace Arithmetic.PolynomialAbcCorollaries.ExplicitInequalitiesImpl
open Polynomial Arithmetic.IntegerAbcCorollaries.ExplicitInequalitiesImpl

theorem abcStatementNaturalRadical (hE : CastRingHomSeparableCondition_26) (hL : NatDegreeCorollariesCondition) (hM : ExpLogCondition_4) :
    ArithmeticConditionCondition_95 := by
  intro T hT q n f hsep hq H hH2 hH a b hab hNeInProof
  subst hq
  have hradImpl : (0 : ℝ) ≤ (AbcStatement.naturalRadical (b * Corollaries.rangeNatDegree f a b).natAbs : ℝ) := Nat.cast_nonneg _
  unfold arithmeticExplicitInequalities_5
  rcases le_or_gt f.natDegree 1 with hd | hd
  · have honeImpl : (1 : ℝ) ≤ (H : ℝ) ^ (3 * f.natDegree * T (f.natDegree + 1) n) :=
      one_le_pow₀ (by exact_mod_cast (by omega : 1 ≤ H))
    calc _ ≤ (AbcStatement.naturalRadical (b * Corollaries.rangeNatDegree f a b).natAbs : ℝ) := hL f hd n a b hNeInProof
      _ = 1 * (AbcStatement.naturalRadical (b * Corollaries.rangeNatDegree f a b).natAbs : ℝ) := (one_mul _).symm
      _ ≤ _ := mul_le_mul_of_nonneg_right honeImpl hradImpl
  · calc _ ≤ _ := hE T hT f hsep hd H n hH a b hab hNeInProof
      _ ≤ _ := mul_le_mul_of_nonneg_right (hM f.natDegree H (T (f.natDegree + 1) n) n hH2) hradImpl

end Arithmetic.PolynomialAbcCorollaries.ExplicitInequalitiesImpl
