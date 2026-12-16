module
public import P.DiophantineApplications.AbcStatementSettings.QualitativeNaturalAbcPrimeCondition

@[expose] public section

namespace Corollaries

open AbcStatement

def NaturalRadicalUniqueFactorization : Prop := ∀ m : ℕ, naturalRadical m = UniqueFactorizationMonoid.radical m

def NaturalRadicalCondition : Prop :=
  (∀ m n : ℕ, naturalRadical (m * n) ≤ naturalRadical m * naturalRadical n) ∧ (∀ m k : ℕ, 0 < k → naturalRadical (m ^ k) = naturalRadical m) ∧
    (∀ m : ℕ, 0 < m → naturalRadical m ≤ m) ∧ (∀ m n : ℕ, m ∣ n → n ≠ 0 → naturalRadical m ≤ naturalRadical n)

def NaturalRadicalCondition_2 : Prop := ∀ k n : ℕ, ArithmeticAbelianHeightsCondition_11 k n → naturalRadical n ^ k ≤ n

def PrimeNaturalRadicalCondition : Prop :=
  ∀ m y : ℕ, m ≠ 0 → (∀ p : ℕ, p.Prime → p ∣ m → p ≤ y) → naturalRadical m ≤ 4 ^ y

def NaturalInequalityAtCondition_14 : Prop := ∀ ε K K' : ℝ, K ≤ K' → NaturalInequalityAt ε K → NaturalInequalityAt ε K'

def CorollariesCondition_74 : Prop :=
  ∀ p q r : ℕ, 0 < p → 0 < q → 0 < r → (1 : ℚ) / p + 1 / q + 1 / r < 1 →
    (1 : ℚ) / p + 1 / q + 1 / r ≤ 41 / 42

def PolynomialNatDegreeCondition_15 : Prop :=
  ∀ P : Polynomial ℤ, 2 ≤ P.natDegree → ∃ R : Polynomial ℤ, R.natDegree ≤ P.natDegree - 2 ∧
    ∀ x : ℤ, (P.natDegree : ℤ) ^ P.natDegree * P.leadingCoeff ^ (P.natDegree - 1) * P.eval x =
      (P.natDegree * P.leadingCoeff * x + P.coeff (P.natDegree - 1)) ^ P.natDegree +
        R.eval (P.natDegree * P.leadingCoeff * x + P.coeff (P.natDegree - 1))

def FactorialNatAbsCondition : Prop :=
  ∀ (c z : ℤ) (d n : ℕ), 2 ≤ d → c ≠ 0 → c * (Nat.factorial n : ℤ) = z ^ d → n < 2 * c.natAbs

def FibCondition : Prop :=
  ∀ n : ℕ, (2 * (Nat.fib (n + 1) : ℤ) - Nat.fib n) ^ 2 = 5 * (Nat.fib n : ℤ) ^ 2 + 4 * (-1) ^ n

def PrimeCondition_20 : Prop :=
  ∀ a n p : ℕ, 2 ≤ a → p.Prime → p ∣ a ^ n - 1 → ¬ p ^ 2 ∣ a ^ n - 1 →
    ¬ p ∣ a ∧ a ^ (p - 1) % p ^ 2 ≠ 1

def DivisorsCardCondition_4 : Prop :=
  ∀ h : ℝ, 0 < h → ∃ C : ℝ, ∀ n : ℕ, 1 ≤ n → (n.divisors.card : ℝ) ≤ C * (n : ℝ) ^ h

def primeFactorsFilter (m : ℕ) : ℕ := ∏ p ∈ m.primeFactors.filter (fun p => m.factorization p = 1), p

def MaxGcdCondition (ε K : ℝ) : Prop :=
  ∀ a b c : ℤ, a + b + c = 0 → a ≠ 0 → b ≠ 0 → c ≠ 0 →
    ((max |a| (max |b| |c|) : ℤ) : ℝ) ≤ K * (Int.gcd a b : ℝ) *
      (naturalRadicalNatAbs (a / (Int.gcd a b : ℤ) * (b / (Int.gcd a b : ℤ)) * (c / (Int.gcd a b : ℤ))) : ℝ) ^
        (1 + ε)

def MaxCondition_33 (ε K : ℝ) : Prop :=
  ∀ (A B x y : ℤ) (m n : ℕ), A ≠ 0 → B ≠ 0 → x ≠ 0 → y ≠ 0 → 1 ≤ m → 1 ≤ n →
    A * x ^ m - B * y ^ n ≠ 0 →
    (max |(A : ℝ) * (x : ℝ) ^ m| |(B : ℝ) * (y : ℝ) ^ n|) ^ (1 - (1 + ε) * ((1 : ℝ) / m + 1 / n)) ≤
      K * ((naturalRadicalNatAbs (A * B) : ℝ) * |((A * x ^ m - B * y ^ n : ℤ) : ℝ)|) ^ (1 + ε)

def GcdNatAbsCondition (ε K : ℝ) : Prop :=
  ∀ (A B C u v w : ℤ) (p q r : ℕ), 1 ≤ p → 1 ≤ q → 1 ≤ r → A * B * C * u * v * w ≠ 0 →
    Int.gcd (Int.gcd u v) w = 1 → ArithmeticAbelianHeightsCondition_11 p u.natAbs → ArithmeticAbelianHeightsCondition_11 q v.natAbs → ArithmeticAbelianHeightsCondition_11 r w.natAbs →
    A * u + B * v = C * w →
    (max |(A : ℝ) * u| (max |(B : ℝ) * v| |(C : ℝ) * w|)) ^
        (1 - (1 + ε) * ((1 : ℝ) / p + 1 / q + 1 / r)) ≤ K * |(A : ℝ) * B * C| ^ (2 + ε)

def NaturalRadicalCondition_6 (K : ℝ) : Prop :=
  ∀ x y : ℕ, 0 < x → x < y → (∀ i ≤ 2, naturalRadical (x + i) = naturalRadical (y + i)) → (y : ℝ) ≤ K ^ 2

def FactorialCondition_15 (ε K : ℝ) : Prop :=
  ∀ n m : ℕ, Nat.factorial n + 1 = m ^ 2 → (m : ℝ) ≤ 2 * K * (4 : ℝ) ^ ((n : ℝ) * (1 + ε))

def FactorialCondition_5 (ε K : ℝ) : Prop :=
  ∀ (z r c : ℤ) (d n : ℕ), 1 ≤ d → z ≠ 0 → r ≠ 0 → c ≠ 0 → z ^ d + r = c * (Nat.factorial n : ℤ) →
    |(z : ℝ)| ^ d ≤ K * (|(z : ℝ)| * |(r : ℝ)| * |(c : ℝ)| * (4 : ℝ) ^ n) ^ (1 + ε)

def CorollariesCondition_45 (ε K : ℝ) : Prop :=
  ∀ a n : ℕ, 2 ≤ a → 1 ≤ n →
    (((a ^ n - 1) / primeFactorsFilter (a ^ n - 1) : ℕ) : ℝ) ≤ (K * (a : ℝ) ^ 2) ^ 2 * (a : ℝ) ^ (2 * ε * n)

def PrimeOrderOfCondition (a : ℕ) : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
    c * N ≤ ({n : ℕ | 1 ≤ n ∧ n ≤ N ∧ ∃ p : ℕ, p.Prime ∧ p ∣ a ^ n - 1 ∧ ¬ p ^ 2 ∣ a ^ n - 1 ∧
      orderOf (a : ZMod p) = n}.ncard : ℝ)

def PrimeConditionCondition_26 (K : ℝ) : Prop :=
  ∀ n : ℕ, PrimeCondition_6 n → PrimeCondition_6 (n + 1) → PrimeCondition_6 (n + 2) → ((n + 1 : ℕ) : ℝ) ≤ K ^ 4

def CorollariesCondition_47 (ε K : ℝ) : Prop :=
  ∀ (a : ℕ) (b : ℤ) (n : ℕ), 2 ≤ a → b ≠ 0 → (a : ℤ) ^ n + b ≠ 0 →
    (a : ℝ) ^ n ≤ K * |(b : ℝ)| * ((a : ℝ) * |(b : ℝ)| * naturalRadicalNatAbs ((a : ℤ) ^ n + b)) ^ (1 + ε)

def FactorialCondition_3 (ε K : ℝ) : Prop :=
  ∀ (b : ℤ) (n : ℕ), b ≠ 0 → (Nat.factorial n : ℤ) + b ≠ 0 →
    (Nat.factorial n : ℝ) ≤
      K * |(b : ℝ)| * ((4 : ℝ) ^ n * |(b : ℝ)| * naturalRadicalNatAbs ((Nat.factorial n : ℤ) + b)) ^ (1 + ε)

def FibNaturalRadicalCondition (ε K : ℝ) : Prop :=
  ∀ n : ℕ, 1 ≤ n →
    (Nat.fib n : ℝ) ^ 2 ≤ 4 * K * (30 * (Nat.fib n : ℝ) * naturalRadical (Nat.fib n)) ^ (1 + ε)

def RangeCondition_16 (K : ℝ) : Prop :=
  ∀ x y n q : ℕ, 2 ≤ x → 2 ≤ y → 3 ≤ n → 2 ≤ q → ∑ i ∈ Finset.range n, x ^ i = y ^ q →
    (x : ℝ) ^ n ≤ (4 * K) ^ 17

def CoprimeCondition_4 (ε K : ℝ) : Prop :=
  ∀ (a b k : ℕ) (q : ℤ), 2 ≤ b → b < a → a.Coprime b → 1 ≤ k →
    (a : ℝ) ^ (-((k : ℝ) * ε)) / (K * (2 * (a : ℝ) * b) ^ (1 + ε)) ≤
      |((a : ℝ) / b) ^ k - q| ^ (1 + ε)

def NaturalRadicalCondition_8 (ε K : ℝ) : Prop :=
  ∀ a b : ℕ, 0 < a → 0 < b → naturalRadical a = naturalRadical (a + b) → ((a + b : ℕ) : ℝ) ≤ K * (b : ℝ) ^ (2 + ε)

def ArithmeticCondition_275 (ε K : ℝ) : Prop :=
  ∀ a b y : ℕ, 0 < a → 0 < b → a.Coprime b → (∀ p : ℕ, p.Prime → p ∣ a * b * (a + b) → p ≤ y) →
    ((a + b : ℕ) : ℝ) ≤ K * (4 : ℝ) ^ ((y : ℝ) * (1 + ε))

def CoprimePrimeCondition (ε K : ℝ) : Prop :=
  ∀ v w t p : ℕ, 0 < v → 0 < w → v.Coprime w → p.Prime → p ^ t ∣ w →
    ((v + w : ℕ) : ℝ) ≤ K * ((naturalRadical (v * (v + w)) : ℝ) * p * ((w : ℝ) / (p : ℝ) ^ t)) ^ (1 + ε)

def NaturalInequalityAtCondition_23 : Prop :=
  NaturalRadicalCondition → ∀ ε K : ℝ, 0 < ε → NaturalInequalityAt ε K → MaxGcdCondition ε K

def MaxConditionCondition_5 : Prop :=
  NaturalRadicalCondition → ∀ ε K : ℝ, 0 < ε → MaxGcdCondition ε K → MaxCondition_33 ε K

def CorollariesCondition_161 : Prop :=
  NaturalRadicalCondition → NaturalRadicalCondition_2 → ∀ ε K : ℝ, 0 < ε → MaxGcdCondition ε K → GcdNatAbsCondition ε K

def NaturalInequalityAtCondition_15 : Prop := NaturalRadicalCondition → ∀ K : ℝ, NaturalInequalityAt (1 / 2) K → NaturalRadicalCondition_6 K

def NaturalInequalityAtFactorial : Prop :=
  NaturalRadicalCondition → PrimeNaturalRadicalCondition → ∀ ε K : ℝ, 0 < ε → NaturalInequalityAt ε K → FactorialCondition_15 ε K

def FactorialConditionCondition_6 : Prop :=
  NaturalRadicalCondition → PrimeNaturalRadicalCondition → ∀ ε K : ℝ, 0 < ε → MaxGcdCondition ε K →
    FactorialCondition_5 ε K

def NaturalInequalityAtCondition_24 : Prop :=
  NaturalRadicalCondition → NaturalRadicalCondition_2 → ∀ ε K : ℝ, 0 < ε → 1 ≤ K → NaturalInequalityAt ε K → CorollariesCondition_45 ε K

def NaturalInequalityAtCondition_22 : Prop :=
  NaturalRadicalCondition → NaturalRadicalCondition_2 → ∀ K : ℝ, NaturalInequalityAt (1 / 6) K → PrimeConditionCondition_26 K

def CorollariesCondition_139 : Prop :=
  NaturalRadicalCondition → ∀ ε K : ℝ, 0 < ε → MaxGcdCondition ε K → CorollariesCondition_47 ε K

def FactorialConditionCondition_7 : Prop :=
  NaturalRadicalCondition → PrimeNaturalRadicalCondition → ∀ ε K : ℝ, 0 < ε → MaxGcdCondition ε K → FactorialCondition_3 ε K

def FibConditionCondition : Prop :=
  NaturalRadicalCondition → FibCondition → ∀ ε K : ℝ, 0 < ε → MaxGcdCondition ε K → FibNaturalRadicalCondition ε K

def NaturalInequalityAtRangeCondition : Prop :=
  NaturalRadicalCondition → ∀ K : ℝ, NaturalInequalityAt (1 / 17) K → RangeCondition_16 K

def CoprimeConditionCondition : Prop :=
  NaturalRadicalCondition → ∀ ε K : ℝ, 0 < ε → 1 ≤ K → MaxGcdCondition ε K → CoprimeCondition_4 ε K

def NaturalInequalityAtCondition_21 : Prop :=
  NaturalRadicalCondition → ∀ ε K : ℝ, 0 < ε → NaturalInequalityAt ε K → NaturalRadicalCondition_8 ε K

def NaturalInequalityAtCondition_18 : Prop :=
  PrimeNaturalRadicalCondition → ∀ ε K : ℝ, 0 < ε → NaturalInequalityAt ε K → ArithmeticCondition_275 ε K

def NaturalInequalityAtCondition_25 : Prop :=
  NaturalRadicalCondition → ∀ ε K : ℝ, 0 < ε → NaturalInequalityAt ε K → CoprimePrimeCondition ε K

def CorollariesCondition_138 : Prop := NaturalRadicalUniqueFactorization → QualitativeNaturalAbcCondition_2

def MaxConditionCondition_4 : Prop := (∀ ε : ℝ, 0 < ε → ∃ K, MaxCondition_33 ε K) → CorollariesCondition_274

def MaxConditionCondition_6 : Prop := (∃ K, MaxCondition_33 (1 / 11) K) → CorollariesCondition_440

def MaxConditionCondition_8 : Prop := (∀ ε : ℝ, 0 < ε → ∃ K, MaxCondition_33 ε K) → CorollariesCondition_356

def GcdConditionCondition_2 : Prop := CorollariesCondition_74 → (∃ K, GcdNatAbsCondition (1 / 83) K) → GcdCondition_9

def GcdConditionCondition_3 : Prop := GcdCondition_9 → GcdCondition_10

def GcdConditionCondition_4 : Prop := (∃ K, GcdNatAbsCondition (1 / 6) K) → GcdCondition_8

def CorollariesCondition_131 : Prop := (∃ K, NaturalRadicalCondition_6 K) → NaturalRadicalCondition_7

def FactorialConditionCondition_4 : Prop := (∃ ε K : ℝ, FactorialCondition_15 ε K) → FactorialCondition_22

def FactorialConditionCondition_11 : Prop :=
  PolynomialNatDegreeCondition_15 → FactorialNatAbsCondition → (∀ ε : ℝ, 0 < ε → ∃ K, FactorialCondition_5 ε K) →
    PolynomialNatDegreeCondition_8

def CorollariesCondition_192 : Prop :=
  (∀ ε : ℝ, 0 < ε → ∃ K, CorollariesCondition_45 ε K) → ∀ a : ℕ, 2 ≤ a → PrimeOrderOfCondition a

def PrimeConditionCondition_19 : Prop :=
  PrimeCondition_20 → (∀ a : ℕ, 2 ≤ a → PrimeOrderOfCondition a) → LogRangeCondition

def CorollariesCondition_186 : Prop := (∃ K, PrimeConditionCondition_26 K) → PrimeConditionCondition_28

def CorollariesCondition_266 : Prop := (∀ ε : ℝ, 0 < ε → ∃ K, CorollariesCondition_47 ε K) → CorollariesCondition_66

def CorollariesCondition_206 : Prop := NaturalRadicalCondition_2 → CorollariesCondition_66 → PrimeConditionNatAbsCondition

def FactorialConditionCondition_5 : Prop :=
  NaturalRadicalCondition_2 → (∃ K, FactorialCondition_3 (1 / 4) K) → PrimeConditionFactorialCondition

def CorollariesCondition_212 : Prop :=
  (∀ ε : ℝ, 0 < ε → ∃ K, FibNaturalRadicalCondition ε K) → FibNaturalRadicalCondition_2

def CorollariesCondition_271 : Prop := NaturalRadicalCondition_2 → FibNaturalRadicalCondition_2 → PrimeConditionFibCondition

def CorollariesCondition_204 : Prop := NaturalRadicalCondition_2 → FibNaturalRadicalCondition_2 → PrimeFibCondition_3

def RangeConditionCondition_2 : Prop := (∃ K, RangeCondition_16 K) → RangeCondition_18

def CoprimeConditionCondition_3 : Prop := (∃ K, 0 < K ∧ CoprimeCondition_4 (1 / 4) K) → CorollariesCondition_394

def CorollariesCondition_114 : Prop := CorollariesCondition_394 → CorollariesCondition_454

def CorollariesCondition_239 : Prop :=
  (∀ ε : ℝ, 0 < ε → ∃ K, NaturalRadicalCondition_8 ε K) → NaturalRadicalCondition_9

def ArithmeticConditionCondition_41 : Prop := (∃ ε K : ℝ, 0 < ε ∧ ArithmeticCondition_275 ε K) → CoprimePrimeCondition_2

def PrimeConditionCondition_14 : Prop := DivisorsCardCondition_4 → CorollariesCondition_66 → PrimeCondition_32

end Corollaries
