module
public import P.AbcPolynomialMethod.AbcStatements.NaturalAndRelativeAbc

@[expose] public section

namespace Corollaries

open AbcStatement

def naturalRadicalNatAbs (n : ℤ) : ℕ := naturalRadical n.natAbs

def PrimeCondition_6 (n : ℕ) : Prop := 0 < n ∧ ∀ p : ℕ, p.Prime → p ∣ n → p ^ 2 ∣ n

def ArithmeticAbelianHeightsCondition_11 (k n : ℕ) : Prop := 0 < n ∧ ∀ l : ℕ, l.Prime → l ∣ n → l ^ k ∣ n

def CorollariesCondition_550 (n : ℕ) : Prop := ∃ x m : ℕ, 2 ≤ m ∧ n = x ^ m

def QualitativeNaturalAbcCondition_2 : Prop := QualitativeNaturalAbc ↔ ArithmeticProofFramework.RationalAbcWithUnspecifiedConstant

def CorollariesCondition_274 : Prop :=
  ∀ δ : ℝ, 0 < δ → ∃ c : ℝ, 0 < c ∧ ∀ x y : ℤ, x ^ 3 ≠ y ^ 2 →
    c * |(x : ℝ)| ^ ((1 : ℝ) / 2 - δ) ≤ |((x ^ 3 - y ^ 2 : ℤ) : ℝ)|

def CorollariesCondition_440 : Prop :=
  ∀ A B k : ℤ, A ≠ 0 → B ≠ 0 → k ≠ 0 →
    {s : ℕ × ℕ × ℕ × ℕ | 2 ≤ s.1 ∧ 2 ≤ s.2.1 ∧ 2 ≤ s.2.2.1 ∧ 2 ≤ s.2.2.2 ∧
      (s.2.2.1, s.2.2.2) ≠ (2, 2) ∧ A * (s.1 : ℤ) ^ s.2.2.1 - B * (s.2.1 : ℤ) ^ s.2.2.2 = k}.Finite

def CorollariesCondition_356 : Prop :=
  ∀ δ : ℝ, 0 < δ → ∃ c : ℝ, 0 < c ∧ ∀ u v : ℕ, 0 < u → u < v → CorollariesCondition_550 u → CorollariesCondition_550 v →
    c * (v : ℝ) ^ ((1 : ℝ) / 6 - δ) ≤ (v : ℝ) - u

def GcdCondition_9 : Prop :=
  ∀ A B C : ℤ, A ≠ 0 → B ≠ 0 → C ≠ 0 →
    {t : ℤ × ℤ × ℤ | ∃ (x y z : ℤ) (p q r : ℕ), 0 < p ∧ 0 < q ∧ 0 < r ∧
      (1 : ℚ) / p + 1 / q + 1 / r < 1 ∧ x * y * z ≠ 0 ∧ Int.gcd (Int.gcd x y) z = 1 ∧
      A * x ^ p + B * y ^ q = C * z ^ r ∧ t = (x ^ p, y ^ q, z ^ r)}.Finite

def GcdCondition_10 : Prop :=
  {t : ℕ × ℕ × ℕ | ∃ x y z p q r : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ 3 ≤ p ∧ 3 ≤ q ∧ 3 ≤ r ∧
    Nat.gcd (Nat.gcd x y) z = 1 ∧ x ^ p + y ^ q = z ^ r ∧ t = (x ^ p, y ^ q, z ^ r)}.Finite

def GcdCondition_8 : Prop :=
  ∀ A B C : ℤ, A ≠ 0 → B ≠ 0 → C ≠ 0 → ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n → ∀ x y z : ℤ,
    x * y * z ≠ 0 → Int.gcd (Int.gcd x y) z = 1 → A * x ^ n + B * y ^ n = C * z ^ n →
      |x * y * z| = 1

def NaturalRadicalCondition_7 : Prop :=
  ∃ k : ℕ, ∀ x y : ℕ, 0 < x → 0 < y → (∀ i ≤ k, naturalRadical (x + i) = naturalRadical (y + i)) → x = y

def PolynomialNatDegreeCondition_8 : Prop :=
  ∀ P : Polynomial ℤ, 2 ≤ P.natDegree →
    {s : ℤ × ℕ | P.eval s.1 = (Nat.factorial s.2 : ℤ)}.Finite

def FactorialCondition_22 : Prop := {s : ℕ × ℕ | Nat.factorial s.1 + 1 = s.2 ^ 2}.Finite

def LogRangeCondition : Prop :=
  ∀ a : ℕ, 2 ≤ a → ∃ c : ℝ, 0 < c ∧ ∃ X₀ : ℕ, ∀ X : ℕ, X₀ ≤ X →
    c * Real.log X ≤ (((Finset.range (X + 1)).filter
      (fun p => p.Prime ∧ ¬ p ∣ a ∧ a ^ (p - 1) % p ^ 2 ≠ 1)).card : ℝ)

def PrimeConditionCondition_28 : Prop := {n : ℕ | PrimeCondition_6 n ∧ PrimeCondition_6 (n + 1) ∧ PrimeCondition_6 (n + 2)}.Finite

def CorollariesCondition_66 : Prop :=
  ∀ a : ℕ, 2 ≤ a → ∀ b : ℤ, b ≠ 0 → ∀ δ : ℝ, 0 < δ → ∃ c : ℝ, 0 < c ∧ ∀ n : ℕ,
    (a : ℤ) ^ n + b ≠ 0 → c * (a : ℝ) ^ ((n : ℝ) * (1 - δ)) ≤ naturalRadicalNatAbs ((a : ℤ) ^ n + b)

def PrimeConditionNatAbsCondition : Prop :=
  ∀ a : ℕ, 2 ≤ a → ∀ b : ℤ, b ≠ 0 → {n : ℕ | PrimeCondition_6 ((a : ℤ) ^ n + b).natAbs}.Finite

def PrimeConditionFactorialCondition : Prop :=
  ∀ b : ℤ, b ≠ 0 → {n : ℕ | PrimeCondition_6 ((Nat.factorial n : ℤ) + b).natAbs}.Finite

def FibNaturalRadicalCondition_2 : Prop :=
  ∀ δ : ℝ, 0 < δ → ∃ c : ℝ, 0 < c ∧ ∀ n : ℕ, 1 ≤ n →
    c * (Nat.fib n : ℝ) ^ (1 - δ) ≤ naturalRadical (Nat.fib n)

def PrimeConditionFibCondition : Prop := {n : ℕ | PrimeCondition_6 (Nat.fib n)}.Finite

def PrimeFibCondition_3 : Prop :=
  {p : ℕ | p.Prime ∧ ∃ n : ℕ, p ∣ Nat.fib n ∧ ¬ p ^ 2 ∣ Nat.fib n}.Infinite

def RangeCondition_18 : Prop :=
  {s : ℕ × ℕ × ℕ × ℕ | 2 ≤ s.1 ∧ 2 ≤ s.2.1 ∧ 3 ≤ s.2.2.1 ∧ 2 ≤ s.2.2.2 ∧
    ∑ i ∈ Finset.range s.2.2.1, s.1 ^ i = s.2.1 ^ s.2.2.2}.Finite

def CorollariesCondition_394 : Prop :=
  ∃ k₀ : ℕ, ∀ k : ℕ, k₀ ≤ k → ∀ q : ℤ, ((3 : ℝ) / 4) ^ k < |((3 : ℝ) / 2) ^ k - q|

def CorollariesCondition_454 : Prop :=
  ∃ k₀ : ℕ, ∀ k : ℕ, k₀ ≤ k → 3 ^ k % 2 ^ k + 3 ^ k / 2 ^ k < 2 ^ k

def NaturalRadicalCondition_9 : Prop :=
  ∀ δ : ℝ, 0 < δ → ∃ κ : ℝ, 0 < κ ∧ ∀ a b : ℕ, 0 < a → 0 < b → naturalRadical a = naturalRadical (a + b) →
    κ * ((a + b : ℕ) : ℝ) ^ ((1 : ℝ) / 2 - δ) ≤ b

def CoprimePrimeCondition_2 : Prop :=
  ∃ C : ℝ, ∀ a b y : ℕ, 0 < a → 0 < b → a.Coprime b →
    (∀ p : ℕ, p.Prime → p ∣ a * b * (a + b) → p ≤ y) → ((a + b : ℕ) : ℝ) ≤ Real.exp (C * y)

def PrimeCondition_32 : Prop :=
  ∀ a : ℕ, 2 ≤ a → ∀ δ : ℝ, 0 < δ → ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n →
    ∃ p : ℕ, p.Prime ∧ p ∣ a ^ n - 1 ∧ (n : ℝ) ^ (2 - δ) ≤ p

def QualitativeNaturalAbcCondition_12 : Prop := QualitativeNaturalAbc → CorollariesCondition_274

def QualitativeNaturalAbcCondition_26 : Prop := QualitativeNaturalAbc → CorollariesCondition_440

def QualitativeNaturalAbcCondition_23 : Prop := QualitativeNaturalAbc → CorollariesCondition_356

def QualitativeNaturalAbcGcdCondition_2 : Prop := QualitativeNaturalAbc → GcdCondition_9

def QualitativeNaturalAbcGcdCondition_3 : Prop := QualitativeNaturalAbc → GcdCondition_10

def QualitativeNaturalAbcGcdCondition : Prop := QualitativeNaturalAbc → GcdCondition_8

def QualitativeNaturalAbcCondition_19 : Prop := QualitativeNaturalAbc → NaturalRadicalCondition_7

def QualitativeNaturalAbcCondition_15 : Prop := QualitativeNaturalAbc → PolynomialNatDegreeCondition_8

def QualitativeNaturalAbcFactorial : Prop := QualitativeNaturalAbc → FactorialCondition_22

def QualitativeNaturalAbcCondition_10 : Prop := QualitativeNaturalAbc → LogRangeCondition

def QualitativeNaturalAbcCondition_11 : Prop := QualitativeNaturalAbc → PrimeConditionCondition_28

def QualitativeNaturalAbcCondition_28 : Prop := QualitativeNaturalAbc → CorollariesCondition_66

def QualitativeNaturalAbcCondition_8 : Prop := QualitativeNaturalAbc → PrimeConditionNatAbsCondition

def QualitativeNaturalAbcCondition_5 : Prop := QualitativeNaturalAbc → PrimeConditionFactorialCondition

def QualitativeNaturalAbcCondition_30 : Prop := QualitativeNaturalAbc → FibNaturalRadicalCondition_2

def QualitativeNaturalAbcCondition_25 : Prop := QualitativeNaturalAbc → PrimeConditionFibCondition

def QualitativeNaturalAbcCondition_22 : Prop := QualitativeNaturalAbc → PrimeFibCondition_3

def QualitativeNaturalAbcRangeCondition : Prop := QualitativeNaturalAbc → RangeCondition_18

def QualitativeNaturalAbcCondition_32 : Prop := QualitativeNaturalAbc → CorollariesCondition_394

def QualitativeNaturalAbcCondition_29 : Prop := QualitativeNaturalAbc → CorollariesCondition_454

def QualitativeNaturalAbcCondition_27 : Prop := QualitativeNaturalAbc → NaturalRadicalCondition_9

def QualitativeNaturalAbcCondition_20 : Prop := QualitativeNaturalAbc → CoprimePrimeCondition_2

def QualitativeNaturalAbcPrimeCondition : Prop := QualitativeNaturalAbc → PrimeCondition_32

end Corollaries
