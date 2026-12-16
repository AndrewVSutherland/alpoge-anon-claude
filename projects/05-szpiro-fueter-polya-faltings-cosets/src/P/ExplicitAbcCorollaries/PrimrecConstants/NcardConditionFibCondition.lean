module
public import P.ExplicitAbcCorollaries.IntegerCorollaries.NthSquarefree
public import P.ExplicitAbcCorollaries.IntegerCorollaries.PrimeConditionCondition

@[expose] public section

namespace Arithmetic.IntegerAbcCorollaries

open AbcStatement Corollaries

def PrimeFibCondition (p n : ℕ) : Prop :=
  p.Prime ∧ p ∣ Nat.fib n ∧ ¬ p ^ 2 ∣ Nat.fib n ∧ ∀ m : ℕ, 1 ≤ m → m < n → ¬ p ∣ Nat.fib m

def LogPrimeCondition_2 : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∃ X₀ : ℕ, ∀ X : ℕ, X₀ ≤ X →
    c * Real.log X ≤
      ({p : ℕ | p ≤ X ∧ p.Prime ∧ p ≠ 5 ∧ ¬ p ^ 2 ∣ Nat.fib (wallSunSunIndex p)}.ncard : ℝ)

def PrimeFibCondition_2 : Prop :=
  ∀ p : ℕ, p.Prime → p ≠ 2 →
    (Nat.fib p : ZMod p) = 5 ^ (p / 2) ∧ 2 * (Nat.fib (p + 1) : ZMod p) = 1 + 5 ^ (p / 2)

def PrimeZModCondition_46 : Prop :=
  ∀ p : ℕ, p.Prime → p ≠ 2 → p ≠ 5 → ((5 : ZMod p) ^ (p / 2) = 1 ↔ p % 5 = 1 ∨ p % 5 = 4)

def PrimeFibCondition_5 : Prop :=
  ∀ p : ℕ, p.Prime → p ≠ 2 → p ≠ 5 → p ∣ Nat.fib (wallSunSunIndex p)

def ArithmeticCondition_521 : Prop := PrimeFibCondition_2 → PrimeZModCondition_46 → PrimeFibCondition_5

def FibZMODCondition : Prop :=
  ∀ n k : ℕ, 1 ≤ k →
    (Nat.fib (n * k) : ℤ) ≡ k * Nat.fib n * Nat.fib (n + 1) ^ (k - 1) [ZMOD (Nat.fib n : ℤ) ^ 2]

def PrimeFibCondition_4 : Prop :=
  ∀ p n k : ℕ, p.Prime → p ∣ Nat.fib n → ¬ p ^ 2 ∣ Nat.fib n → ¬ p ∣ k → ¬ p ^ 2 ∣ Nat.fib (n * k)

def FibZMODConditionCondition : Prop := FibZMODCondition → PrimeFibCondition_4

def FibCondition_2 : Prop :=
  PrimeFibCondition_5 → PrimeFibCondition_4 →
    ∀ p n : ℕ, p ≠ 2 → p ≠ 5 → PrimeFibCondition p n → ¬ p ^ 2 ∣ Nat.fib (wallSunSunIndex p)

def FibCondition_3 : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, ∀ n : ℕ, 1 ≤ n →
    ((Nat.fib n / primeFactorsFilter (Nat.fib n) : ℕ) : ℝ) ≤ C * (Nat.fib n : ℝ) ^ ε

def FibConditionCondition_3 : Prop :=
  NaturalRadicalCondition_2 → (∀ ε : ℝ, 0 < ε → ∃ K, FibNaturalRadicalCondition ε K) → FibCondition_3

def FibPrimeFactorsCondition : Prop :=
  ∀ n : ℕ, 1 ≤ n → (∀ p : ℕ, ¬ PrimeFibCondition p n) →
    primeFactorsFilter (Nat.fib n) ≤ ∏ l ∈ n.primeFactors, Nat.fib (n / l)

def PrimeFactorsNcardCondition : Prop :=
  ∀ N : ℕ,
    ({n : ℕ | 1 ≤ n ∧ n ≤ N ∧ (7 / 8 : ℝ) ≤ ∑ l ∈ n.primeFactors, (1 / l : ℝ)}.ncard : ℝ) ≤
      16 / 21 * N

def SqrtFibCondition : Prop :=
  ∀ n : ℕ, 1 ≤ n → ((1 + Real.sqrt 5) / 2) ^ n ≤ 3 * (Nat.fib n : ℝ) ∧
    (Nat.fib n : ℝ) ≤ ((1 + Real.sqrt 5) / 2) ^ n

def NcardCondition_13 : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
    c * N ≤ ({n : ℕ | 1 ≤ n ∧ n ≤ N ∧ ∃ p : ℕ, p ≠ 2 ∧ p ≠ 5 ∧ PrimeFibCondition p n}.ncard : ℝ)

def FibConditionNcardConditionCondition_2 : Prop :=
  FibCondition_3 → FibPrimeFactorsCondition → PrimeFactorsNcardCondition → SqrtFibCondition →
    NcardCondition_13

def NcardConditionFibCondition_2 : Prop :=
  NcardCondition_13 →
    (∀ p n : ℕ, p ≠ 2 → p ≠ 5 → PrimeFibCondition p n → ¬ p ^ 2 ∣ Nat.fib (wallSunSunIndex p)) →
      SqrtFibCondition → LogPrimeCondition_2

end Arithmetic.IntegerAbcCorollaries
