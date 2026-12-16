import Mathlib

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3

/-! Ten explicit integer consequences of abc, with tower-type constants, as one conjunction: (1) the moments of
the gaps between consecutive squarefree numbers converge, with an explicit rate; then explicit bounds for the
powerful parts of products of consecutive integers, for the number of consecutive powerful pairs, for cube-full
`n` with `n + 2` cube-full, for powerful numbers next to cube-full ones, for the largest prime factors of `n! + b`
and of `aⁿ + b`, for `S`-parts of polynomial values, and for factorials as products of close numbers; (10) for
`X ≥ X₀`, at least `(log X) / 10` primes `p ≤ X`, `p ≠ 5`, have `p ^ 2 ∤ F_(p - (p/5))` (non-Wall–Sun–Sun primes).
Proved in the source as `Arithmetic.IntegerAbcCorollaries.ExplicitInequalitiesImpl.explicitAbcConsequences`
(project 05). -/

noncomputable section

namespace ExplicitAbcConsequences

open Polynomial Filter Topology

open scoped Nat

def tower : ℕ → ℕ → ℕ
  | 0, x => x
  | h + 1, x => 2 ^ tower h x

def abcStatementTower_8 (n : ℕ) : ℕ := tower 3 (36 * n + 180)

def abcStatementTower_4 (q t : ℕ) : ℕ := tower 3 (4 * (1 + 50 * (q + 6) ^ 2 * (t + 2)))

def PrimeCondition_6 (n : ℕ) : Prop := 0 < n ∧ ∀ p : ℕ, p.Prime → p ∣ n → p ^ 2 ∣ n

def ArithmeticAbelianHeightsCondition_11 (k n : ℕ) : Prop := 0 < n ∧ ∀ l : ℕ, l.Prime → l ∣ n → l ^ k ∣ n

def primeFactorsSup (m : ℕ) : ℕ := m.primeFactors.sup id

noncomputable def nthSquarefree (n : ℕ) : ℕ := Nat.nth Squarefree n

noncomputable def squarefreeGap (n : ℕ) : ℕ := nthSquarefree (n + 1) - nthSquarefree n

noncomputable def squarefreeGapMoment (A : ℝ) (N : ℕ) : ℝ :=
  (∑ n ∈ Finset.range (Nat.count Squarefree (N + 1)), (squarefreeGap n : ℝ) ^ A) / N

def primeFactorsFactorization_2 (m : ℕ) : ℕ :=
  ∏ p ∈ m.primeFactors with 2 ≤ m.factorization p, p ^ m.factorization p

def idealInProof_18 (S : Finset ℕ) (m : ℕ) : ℕ := ∏ p ∈ S with p.Prime, p ^ m.factorization p

def wallSunSunIndex (p : ℕ) : ℕ := if p % 5 = 1 ∨ p % 5 = 4 then p - 1 else p + 1

def arithmeticExplicitInequalities_4 (T : ℕ → ℕ → ℕ) (d H j : ℕ) : ℕ := 3 ^ (d * T (d + 1) j * (1 + H))

def factorialInProof_60 (T : ℕ → ℕ → ℕ) (k j : ℕ) : ℕ :=
  arithmeticExplicitInequalities_4 T k (Nat.factorial (k + 1)) j + 1

def arithmeticExplicitInequalities_30 (c : ℕ → ℕ → ℕ) (k j : ℕ) : ℕ := c k (2 * j + 1) ^ 2 * (k + 1) ^ (2 * k)

def factorialInProof_71 (T : ℕ → ℕ → ℕ) (k j : ℕ) : ℕ :=
  arithmeticExplicitInequalities_30 (factorialInProof_60 T) k j

def arithmeticExplicitInequalities_31 (R : ℕ → ℕ → ℕ → ℕ) (d H j : ℕ) : ℕ := (d + 1) * H * R d H j

def arithmeticExplicitInequalities_13 (T : ℕ → ℕ → ℕ) (d H j : ℕ) : ℕ := arithmeticExplicitInequalities_31 (arithmeticExplicitInequalities_4 T) d H j

def arithmeticExplicitInequalities_7 (c : ℕ → ℕ → ℕ) (k : ℕ) : ℕ := (4 ^ (60 * k) * c (60 * k) 1) ^ 2 + 1

def arithmeticExplicitInequalities_22 (k : ℕ) : ℕ := (60 * k) ^ 2 + 100

def arithmeticExplicitInequalities_6 (k : ℕ) : ℕ := 2 * arithmeticExplicitInequalities_22 k ^ k + 5 * (1200 * k) ^ k

def factorialInProof_82 (g j : ℕ) : ℕ :=
  128 * (g + 1) ^ 2 * (j + 1) ^ 2 + 1 + g +
    8 * (j + 1) * Nat.factorial (8 * (g + 1) * (j + 1) + 1) ^ 2

def arithmeticExplicitInequalities_26 (a j : ℕ) : ℕ := 8 * 2 ^ (a + 3) * (2 * arithmeticExplicitInequalities_6 (a + 2)) * (j + 1) + 1

def squarefreeGapRate (c : ℕ → ℕ → ℕ) (a j : ℕ) : ℕ :=
  8 * (j + 1) * arithmeticExplicitInequalities_7 c (a + 2) ^ (a + 1) +
    ∑ g ∈ Finset.range (arithmeticExplicitInequalities_26 a j + 1),
      factorialInProof_82 g (2 * (j + 1) * arithmeticExplicitInequalities_26 a j ^ (a + 1))

def SquarefreeGapMomentRate (c : ℕ → ℕ → ℕ) : Prop :=
  ∀ (a : ℕ) (A : ℝ), 0 < A → A ≤ a → ∃ L : ℝ, Tendsto (squarefreeGapMoment A) atTop (𝓝 L) ∧
    ∀ j N : ℕ, squarefreeGapRate c a j ≤ N → |squarefreeGapMoment A N - L| ≤ 1 / ((j : ℝ) + 1)

def IocCondition (C : ℕ → ℕ → ℕ) : Prop :=
  ∀ k : ℕ, 1 ≤ k → ∀ j n : ℕ, 1 ≤ n →
    (∏ m ∈ Finset.Ioc n (n + k), (primeFactorsFactorization_2 m : ℝ)) ≤ (C k j : ℝ) * (n : ℝ) ^ (2 + 1 / ((j : ℝ) + 1))

def CastRingHomSeparableCondition_15 (C : ℕ → ℕ → ℕ → ℕ) : Prop :=
  ∀ f : ℤ[X], (f.map (Int.castRingHom ℚ)).Separable → 2 ≤ f.natDegree → ∀ H : ℕ,
    (∀ i, |f.coeff i| ≤ (H : ℤ)) → ∀ (S : Finset ℕ) (j : ℕ) (m : ℤ), m ≠ 0 → f.eval m ≠ 0 →
      (idealInProof_18 S (f.eval m).natAbs : ℝ) ≤
        ((∏ p ∈ S with p.Prime, p : ℕ) : ℝ) * (C f.natDegree H j : ℝ) *
          |(m : ℝ)| ^ (1 + 1 / ((j : ℝ) + 1))

def arithmeticExplicitInequalities_29 (K : ℕ → ℕ) : ℕ := (K 9 + 1) ^ 14

def PrimeConditionCondition_13 (B : ℕ) : Prop :=
  ∀ n m : ℕ, PrimeCondition_6 n → ArithmeticAbelianHeightsCondition_11 3 m → (m = n + 1 ∨ n = m + 1) → n ≤ B

def arithmeticExplicitInequalities_14 (K : ℕ → ℕ) (j : ℕ) : ℕ := 16 * K (5 * j + 4) ^ 4 * (10 * j + 11)

def arithmeticExplicitInequalities_21 (K : ℕ → ℕ) : ℕ := (5 * K 9) ^ 4

def PrimeConditionNcardCondition (C : ℕ → ℕ) : Prop :=
  ∀ j x : ℕ, 1 ≤ x →
    ({n : ℕ | 1 ≤ n ∧ n ≤ x ∧ PrimeCondition_6 n ∧ PrimeCondition_6 (n + 1)}.ncard : ℝ) ≤
      (C j : ℝ) * (x : ℝ) ^ (1 / ((j : ℝ) + 1))

def ArithmeticExplicitInequalities (B : ℕ) : Prop := ∀ n : ℕ, ArithmeticAbelianHeightsCondition_11 3 n → ArithmeticAbelianHeightsCondition_11 3 (n + 2) → n ≤ B

def arithmeticExplicitInequalities_8 (K₀ B : ℕ) : ℕ := B + 1 + 2400 * ((K₀ + 1) * B ^ 3) ^ 2

def arithmeticExplicitInequalities_10 (K₀ a B : ℕ) : ℕ := B + 2 * ((K₀ + 1) * B ^ 3 * a ^ 2)

def arithmeticExplicitInequalities_27 (m k : ℕ) : ℕ := (1 + k * m) ^ k

def arithmeticExplicitInequalities_25 (m k K₀ : ℕ) : ℕ :=
  (1 + arithmeticExplicitInequalities_27 m k) *
    ((K₀ + 1) ^ k * (arithmeticExplicitInequalities_27 m k * k ^ k) ^ (k + 1)) ^ k

def arithmeticExplicitInequalities_24 (k : ℕ) : ℕ := 4 ^ ((k + 1) * k)

def arithmeticExplicitInequalities_19 (m k K₀ : ℕ) : ℕ :=
  4 * arithmeticExplicitInequalities_25 m k K₀ * arithmeticExplicitInequalities_24 k ^ 2 + 2 * k ^ k

def rangeInProof_20 (K : ℕ → ℕ) (m : ℕ) : ℕ :=
  1 + ∑ k ∈ Finset.range (m + 2), arithmeticExplicitInequalities_19 m k (K (k - 1))

def NatAbsLogCondition (N : ℕ → ℕ) : Prop :=
  ∀ b : ℤ, b ≠ 0 → ∀ n : ℕ, N b.natAbs ≤ n →
    (n : ℝ) * Real.log n ≤ 6 * (primeFactorsSup ((n ! : ℤ) + b).natAbs : ℝ)

def NatAbsCondition_3 (N : ℕ → ℕ → ℕ) : Prop :=
  ∀ a : ℕ, 2 ≤ a → ∀ b : ℤ, b ≠ 0 → ∀ n : ℕ, N a b.natAbs ≤ n →
    n ≤ 8 * primeFactorsSup ((a : ℤ) ^ n + b).natAbs

def CardCondition_25 (N : ℕ → ℕ) : Prop :=
  ∀ m n : ℕ, N m ≤ n → ∀ s : Finset ℕ, 2 ≤ s.card → ∏ a ∈ s, a = n ! →
    ∃ a ∈ s, ∃ b ∈ s, a + m < b

def arithmeticExplicitInequalities_28 (k : ℕ) : ℕ := (3600 * k) ^ 2

def arithmeticExplicitInequalities_35 (C : ℕ) : ℕ := 27 * (48 * C + 101)

def nonWallSunSunThreshold (k : ℕ) : ℕ := 2 ^ (arithmeticExplicitInequalities_35 (arithmeticExplicitInequalities_28 k) + 2)

def NonWallSunSunBound (c X₀ : ℕ) : Prop :=
  ∀ X : ℕ, X₀ ≤ X →
    Real.log X ≤
      (c : ℝ) * ({p : ℕ | p ≤ X ∧ p.Prime ∧ p ≠ 5 ∧ ¬ p ^ 2 ∣ Nat.fib (wallSunSunIndex p)}.ncard : ℝ)

def Statement : Prop :=
  SquarefreeGapMomentRate (factorialInProof_60 abcStatementTower_4) ∧ IocCondition (factorialInProof_71 abcStatementTower_4) ∧
    PrimeConditionNcardCondition (arithmeticExplicitInequalities_14 abcStatementTower_8) ∧ ArithmeticExplicitInequalities (arithmeticExplicitInequalities_21 abcStatementTower_8) ∧
    PrimeConditionCondition_13 (arithmeticExplicitInequalities_29 abcStatementTower_8) ∧
    NatAbsLogCondition (arithmeticExplicitInequalities_8 (abcStatementTower_8 0)) ∧
    NatAbsCondition_3 (arithmeticExplicitInequalities_10 (abcStatementTower_8 0)) ∧ CastRingHomSeparableCondition_15 (arithmeticExplicitInequalities_13 abcStatementTower_4) ∧
    CardCondition_25 (rangeInProof_20 abcStatementTower_8) ∧
    NonWallSunSunBound 10 (nonWallSunSunThreshold (abcStatementTower_8 63))

end ExplicitAbcConsequences
