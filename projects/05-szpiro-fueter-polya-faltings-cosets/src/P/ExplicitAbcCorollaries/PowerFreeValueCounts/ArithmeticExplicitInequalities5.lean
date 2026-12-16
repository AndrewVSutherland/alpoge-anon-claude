module
public import P.ExplicitAbcCorollaries.PowerFreeValueCounts.ComputableCondition3

@[expose] public section

namespace Arithmetic.IntegerAbcCorollaries.ExplicitInequalitiesImpl

open AbcStatement Corollaries Arithmetic.IntegerAbcCorollaries

variable {T : ℕ → ℕ → ℕ}

theorem arithmeticExplicitInequalities_42 (hT : ArithmeticCondition_44 T) (h : ArithmeticConditionCondition_36) :
    CastRingHomSeparableCondition_30 (arithmeticExplicitInequalities_4 T) :=
  h T hT

theorem factorialInProof_159 (hT : ArithmeticCondition_44 T) (h₁ : ArithmeticConditionCondition_36)
    (h₂ : RangeCoeffCondition) (h₃ : FactorialCondition_13) :
    NaturalRadicalIocCondition (factorialInProof_60 T) :=
  h₃ h₂ _ (h₁ T hT)

theorem iocConditionFactorial (hT : ArithmeticCondition_44 T) (h₁ : ArithmeticConditionCondition_36)
    (h₂ : RangeCoeffCondition) (h₃ : FactorialCondition_13) (h₄ : NaturalRadicalCondition_5)
    (h₅ : NaturalRadicalCondition_4) (h₆ : IocConditionCondition_2) :
    IocCondition (factorialInProof_71 T) :=
  h₆ h₄ h₅ _ (factorialInProof_159 hT h₁ h₂ h₃)

theorem arithmeticExplicitInequalities_38 (hT : ArithmeticCondition_44 T) (h₁ : ArithmeticConditionCondition_36) (h₂ : NaturalRadicalIdealCondition)
    (h₃ : CoeffEvalCondition_3) (h₄ : ArithmeticExplicitInequalities_4) : CastRingHomSeparableCondition_15 (arithmeticExplicitInequalities_13 T) :=
  h₄ h₂ h₃ _ (h₁ T hT)

end Arithmetic.IntegerAbcCorollaries.ExplicitInequalitiesImpl
