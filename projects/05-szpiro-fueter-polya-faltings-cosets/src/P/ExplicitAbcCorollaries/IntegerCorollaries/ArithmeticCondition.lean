module
public import P.ExplicitAbcCorollaries.IntegerCorollaries.NthSquarefree
public import P.DiophantineApplications.PolynomialValueRadicals.QualitativeNaturalAbcCondition
public import P.ExplicitAbcCorollaries.IntegerCorollaries.PrimeConditionCondition

@[expose] public section

namespace Arithmetic.IntegerAbcCorollaries

open AbcStatement Corollaries

def LogFactorialCondition_6 : Prop :=
  ∀ b : ℤ, b ≠ 0 → ∃ c : ℝ, 0 < c ∧ ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
    c * n * Real.log n ≤ primeFactorsSup ((Nat.factorial n : ℤ) + b).natAbs

def NatAbsCondition_6 : Prop :=
  ∀ a : ℕ, 2 ≤ a → ∀ b : ℤ, b ≠ 0 → ∃ c : ℝ, 0 < c ∧ ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
    c * n ≤ primeFactorsSup ((a : ℤ) ^ n + b).natAbs

def NaturalRadicalCondition_3 : Prop := ∀ m : ℕ, naturalRadical m ≤ 4 ^ primeFactorsSup m

def LogFactorialCondition_2 : Prop :=
  ∀ n : ℕ, (n : ℝ) * Real.log n - n ≤ Real.log (Nat.factorial n)

def FactorialConditionCondition_9 : Prop :=
  NaturalRadicalCondition_3 → LogFactorialCondition_2 → (∃ K, FactorialCondition_3 1 K) →
    LogFactorialCondition_6

def ArithmeticCondition_610 : Prop := NaturalRadicalCondition_3 → CorollariesCondition_66 → NatAbsCondition_6

end Arithmetic.IntegerAbcCorollaries
