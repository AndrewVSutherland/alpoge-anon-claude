module
public import P.ExplicitAbcCorollaries.PrimrecConstants.ComputableCondition

@[expose] public section

namespace Arithmetic.IntegerAbcCorollaries.ExplicitInequalitiesImpl

open AbcStatement Corollaries

theorem arithmeticExplicitInequalities_33 (h₁ : CoprimeCondition_5) (h₂ : CoprimeCondition_3)
    (h₃ : ArithmeticExplicitInequalities_7) (h₄ : UnivConditionCondition_2) (h₅ : UnivGcdCondition_13)
    (h₆ : UnivGcdCondition_10) (h₇ : CoprimeConditionCondition_2) {K : ℕ → ℕ} {κ C : ℕ}
    (hK : NaturalInequalityAtCondition K) (hN : UnivGcdCondition_3 4 κ C) :
    ArithmeticExplicitInequalities_5 (arithmeticExplicitInequalities_16 (K 0) κ C) :=
  h₇ h₁ h₂ h₃ h₄ h₅ h₆ K κ C hK hN

end Arithmetic.IntegerAbcCorollaries.ExplicitInequalitiesImpl
