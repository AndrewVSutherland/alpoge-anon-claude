module
public import P.ExplicitAbcCorollaries.PowerFreeValueCounts.ArithmeticCondition
public import P.ExplicitAbcCorollaries.IntegerCorollaries.ArithmeticCondition
public import P.ExplicitAbcCorollaries.PrimrecConstants.ArithmeticCondition

@[expose] public section

namespace Arithmetic.IntegerAbcCorollaries.ExplicitInequalitiesImpl

open AbcStatement Corollaries

open scoped Nat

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

def RangeCardCondition (K : ℕ → ℕ) : Prop :=
  ∀ m k : ℕ, 2 ≤ k → ∀ D : Finset ℕ, D ⊆ Finset.range (m + 1) → D.card = k →
    ∀ x n : ℕ, 1 ≤ x → ∏ d ∈ D, (x + d) = n ! → n ≤ arithmeticExplicitInequalities_19 m k (K (k - 1))

end Arithmetic.IntegerAbcCorollaries.ExplicitInequalitiesImpl
