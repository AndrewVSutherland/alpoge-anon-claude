module
public import P.ExplicitAbcCorollaries.PowerFreeValueCounts.ArithmeticCondition
public import P.ExplicitAbcCorollaries.PrimrecConstants.ArithmeticConditionCondition

@[expose] public section

namespace Arithmetic.IntegerAbcCorollaries.ExplicitInequalitiesImpl

open AbcStatement Corollaries Arithmetic.IntegerAbcCorollaries

def arithmeticExplicitInequalities_14 (K : ℕ → ℕ) (j : ℕ) : ℕ := 16 * K (5 * j + 4) ^ 4 * (10 * j + 11)

def arithmeticExplicitInequalities_21 (K : ℕ → ℕ) : ℕ := (5 * K 9) ^ 4

def PrimeConditionNcardCondition (C : ℕ → ℕ) : Prop :=
  ∀ j x : ℕ, 1 ≤ x →
    ({n : ℕ | 1 ≤ n ∧ n ≤ x ∧ PrimeCondition_6 n ∧ PrimeCondition_6 (n + 1)}.ncard : ℝ) ≤
      (C j : ℝ) * (x : ℝ) ^ (1 / ((j : ℝ) + 1))

def ArithmeticExplicitInequalities (B : ℕ) : Prop := ∀ n : ℕ, ArithmeticAbelianHeightsCondition_11 3 n → ArithmeticAbelianHeightsCondition_11 3 (n + 2) → n ≤ B

def NaturalInequalityAtPrimeCondition_2 : Prop :=
  PrimeConditionCondition_11 → NcardLogCondition → NaturalInequalityAtCondition_5 →
    ∀ j K x : ℕ, NaturalInequalityAt (1 / (5 * ((j : ℝ) + 1))) K → 1 ≤ x →
      ({n : ℕ | 1 ≤ n ∧ n ≤ x ∧ PrimeCondition_6 n ∧ PrimeCondition_6 (n + 1)}.ncard : ℝ) ≤
        ((16 * K ^ 4 * (10 * j + 11) : ℕ) : ℝ) * (x : ℝ) ^ (1 / ((j : ℝ) + 1))

def ArithmeticExplicitInequalities_3 : Prop :=
  ∀ K : ℕ, GcdNatAbsCondition (1 / 10) K → ArithmeticExplicitInequalities ((5 * K) ^ 4)

def ComputableCondition_97 : Prop :=
  ∀ K : ℕ → ℕ, Computable K → Computable (arithmeticExplicitInequalities_14 K)

end Arithmetic.IntegerAbcCorollaries.ExplicitInequalitiesImpl
