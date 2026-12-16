module
public import P.ExplicitAbcCorollaries.PowerFreeValueCounts.ArithmeticCondition
public import P.ExplicitAbcCorollaries.IntegerCorollaries.PrimeConditionCondition

@[expose] public section

namespace Arithmetic.IntegerAbcCorollaries.ExplicitInequalitiesImpl

open AbcStatement Corollaries

def arithmeticExplicitInequalities_29 (K : ℕ → ℕ) : ℕ := (K 9 + 1) ^ 14

def PrimeConditionCondition_13 (B : ℕ) : Prop :=
  ∀ n m : ℕ, PrimeCondition_6 n → ArithmeticAbelianHeightsCondition_11 3 m → (m = n + 1 ∨ n = m + 1) → n ≤ B

def ArithmeticExplicitInequalities_17 : Prop :=
  ∀ K : ℕ, GcdNatAbsCondition (1 / 10) K → PrimeConditionCondition_13 ((K + 1) ^ 14)

end Arithmetic.IntegerAbcCorollaries.ExplicitInequalitiesImpl
