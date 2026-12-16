module
public import P.ExplicitAbcCorollaries.PrimrecConstants.NcardConditionFibCondition
public import P.ExplicitAbcCorollaries.PowerFreeValueCounts.ArithmeticCondition

@[expose] public section

namespace Arithmetic.IntegerAbcCorollaries.ExplicitInequalitiesImpl

open AbcStatement Corollaries Arithmetic.IntegerAbcCorollaries

def arithmeticExplicitInequalities_28 (k : ℕ) : ℕ := (3600 * k) ^ 2

def arithmeticExplicitInequalities_35 (C : ℕ) : ℕ := 27 * (48 * C + 101)

def nonWallSunSunThreshold (k : ℕ) : ℕ := 2 ^ (arithmeticExplicitInequalities_35 (arithmeticExplicitInequalities_28 k) + 2)

def FibCondition_4 (C : ℕ) : Prop :=
  ∀ n : ℕ, 1 ≤ n →
    ((Nat.fib n / primeFactorsFilter (Nat.fib n) : ℕ) : ℝ) ≤ (C : ℝ) * (Nat.fib n : ℝ) ^ (1 / 16 : ℝ)

def NcardCondition_14 (N₀ : ℕ) : Prop :=
  ∀ N : ℕ, N₀ ≤ N →
    (N : ℝ) ≤ 5 * ({n : ℕ | 1 ≤ n ∧ n ≤ N ∧ ∃ p : ℕ, p ≠ 2 ∧ p ≠ 5 ∧ PrimeFibCondition p n}.ncard : ℝ)

def NonWallSunSunBound (c X₀ : ℕ) : Prop :=
  ∀ X : ℕ, X₀ ≤ X →
    Real.log X ≤
      (c : ℝ) * ({p : ℕ | p ≤ X ∧ p.Prime ∧ p ≠ 5 ∧ ¬ p ^ 2 ∣ Nat.fib (wallSunSunIndex p)}.ncard : ℝ)

def FibConditionCondition_2 : Prop :=
  NaturalRadicalCondition_2 → ∀ k : ℕ, FibNaturalRadicalCondition (1 / 64) k → FibCondition_4 (arithmeticExplicitInequalities_28 k)

def FibConditionNcardConditionCondition : Prop :=
  ∀ C : ℕ, FibCondition_4 C → FibPrimeFactorsCondition → PrimeFactorsNcardCondition → SqrtFibCondition →
    NcardCondition_14 (arithmeticExplicitInequalities_35 C)

def NcardConditionFibCondition : Prop :=
  ∀ N₀ : ℕ, NcardCondition_14 N₀ →
    (∀ p n : ℕ, p ≠ 2 → p ≠ 5 → PrimeFibCondition p n → ¬ p ^ 2 ∣ Nat.fib (wallSunSunIndex p)) →
      SqrtFibCondition → NonWallSunSunBound 10 (2 ^ (N₀ + 2))

def ComputableCondition_116 : Prop := Computable nonWallSunSunThreshold

end Arithmetic.IntegerAbcCorollaries.ExplicitInequalitiesImpl
