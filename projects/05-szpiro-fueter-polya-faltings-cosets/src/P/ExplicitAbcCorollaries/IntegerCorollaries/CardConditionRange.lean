module
public import P.ExplicitAbcCorollaries.PrimrecConstants.PrimrecComputableCondition
public import P.ExplicitAbcCorollaries.IntegerCorollaries.PowStrictBound

@[expose] public section

namespace Arithmetic.IntegerAbcCorollaries.ExplicitInequalitiesImpl

open AbcStatement Corollaries

theorem naturalInequalityAt_6 {K : ℕ → ℕ} (hK : NaturalInequalityAtCondition K) : NaturalInequalityAt 1 (K 0) := by
  simpa using hK 0

theorem onePos_4 {K : ℕ → ℕ} (hK : NaturalInequalityAtCondition K)
    (h₁ : NaturalRadicalCondition_3) (h₂ : LogFactorialCondition_2) (h₃ : FactorialConditionCondition_10) :
    NatAbsLogCondition (arithmeticExplicitInequalities_8 (K 0)) :=
  h₃ h₁ h₂ (K 0) (factorialCondition_6 one_pos (naturalInequalityAt_6 hK))

theorem onePos_3 {K : ℕ → ℕ} (hK : NaturalInequalityAtCondition K)
    (h₁ : NaturalRadicalCondition_3) (h₂ : ArithmeticExplicitInequalities_6) :
    NatAbsCondition_3 (arithmeticExplicitInequalities_10 (K 0)) :=
  h₂ h₁ (K 0) (corollariesInProof_140 one_pos (naturalInequalityAt_6 hK))

theorem cardConditionRange_2 {K : ℕ → ℕ} (hK : NaturalInequalityAtCondition K)
    (h₁ : FactorialNatAbsCondition) (h₂ : CardCondition_31) (h₃ : ArithmeticExplicitInequalities_10)
    (h₄ : CardConditionFactorialCondition_2) (h₅ : CardConditionRangeCondition) :
    CardCondition_25 (rangeInProof_20 K) :=
  h₅ K (h₄ h₁ h₂ h₃ K fun k _ => factorialCondition_3 (by positivity) (hK (k - 1)))

end Arithmetic.IntegerAbcCorollaries.ExplicitInequalitiesImpl
