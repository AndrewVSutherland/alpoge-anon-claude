module
public import P.ExplicitAbcCorollaries.IntegerCorollaries.NthSquarefree
public import P.DiophantineApplications.PolynomialValueRadicals.QualitativeNaturalAbcCondition

@[expose] public section

namespace Arithmetic.IntegerAbcCorollaries

open AbcStatement Corollaries

def IocCondition_4 : Prop :=
  ∀ k : ℕ, 1 ≤ k → ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, ∀ n : ℕ, 1 ≤ n →
    (∏ m ∈ Finset.Ioc n (n + k), (primeFactorsFactorization_2 m : ℝ)) ≤ C * (n : ℝ) ^ (2 + ε)

def NaturalRadicalCondition_5 : Prop :=
  ∀ m : ℕ, 0 < m → primeFactorsFactorization_2 m * naturalRadical m ^ 2 ≤ m ^ 2

def NaturalRadicalCondition_4 : Prop :=
  ∀ (s : Finset ℕ) (f : ℕ → ℕ), naturalRadical (∏ i ∈ s, f i) ≤ ∏ i ∈ s, naturalRadical (f i)

def NaturalRadicalIocCondition_2 : Prop :=
  ∀ k : ℕ, 1 ≤ k → ∀ ε : ℝ, 0 < ε → ∃ c : ℝ, 0 < c ∧ ∀ n : ℕ, 1 ≤ n →
    c * (n : ℝ) ^ ((k : ℝ) - 1 - ε) ≤ naturalRadical (∏ m ∈ Finset.Ioc n (n + k), m)

def ArithmeticCondition_679 : Prop := CastRingHomSeparableCondition_7 → NaturalRadicalIocCondition_2

def IocConditionCondition : Prop :=
  NaturalRadicalCondition_5 → NaturalRadicalCondition_4 → NaturalRadicalIocCondition_2 → IocCondition_4

end Arithmetic.IntegerAbcCorollaries
