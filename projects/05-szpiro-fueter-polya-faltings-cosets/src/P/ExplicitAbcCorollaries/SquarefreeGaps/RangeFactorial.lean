module
public import P.ExplicitAbcCorollaries.SquarefreeGaps.SquarefreeConditionCondition
public import P.ExplicitAbcCorollaries.SquarefreeGaps.NaturalRadicalIocCondition

@[expose] public section

namespace Arithmetic.IntegerAbcCorollaries.ExplicitInequalitiesImpl

def arithmeticExplicitInequalities_7 (c : ℕ → ℕ → ℕ) (k : ℕ) : ℕ := (4 ^ (60 * k) * c (60 * k) 1) ^ 2 + 1

def arithmeticExplicitInequalities_22 (k : ℕ) : ℕ := (60 * k) ^ 2 + 100

def arithmeticExplicitInequalities_6 (k : ℕ) : ℕ := 2 * arithmeticExplicitInequalities_22 k ^ k + 5 * (1200 * k) ^ k

def PrimeCondition_29 (z n : ℕ) : Prop := ∀ p : ℕ, p.Prime → p ≤ z → ¬ p ^ 2 ∣ n

def PrimeConditionCondition_10 (z g m : ℕ) : Prop :=
  PrimeCondition_29 z m ∧ PrimeCondition_29 z (m + g) ∧
    ∀ i : ℕ, 1 ≤ i → i < g → ¬ PrimeCondition_29 z (m + i)

def factorialInProof_82 (g j : ℕ) : ℕ :=
  128 * (g + 1) ^ 2 * (j + 1) ^ 2 + 1 + g +
    8 * (j + 1) * Nat.factorial (8 * (g + 1) * (j + 1) + 1) ^ 2

def arithmeticExplicitInequalities_26 (a j : ℕ) : ℕ := 8 * 2 ^ (a + 3) * (2 * arithmeticExplicitInequalities_6 (a + 2)) * (j + 1) + 1

def squarefreeGapRate (c : ℕ → ℕ → ℕ) (a j : ℕ) : ℕ :=
  8 * (j + 1) * arithmeticExplicitInequalities_7 c (a + 2) ^ (a + 1) +
    ∑ g ∈ Finset.range (arithmeticExplicitInequalities_26 a j + 1),
      factorialInProof_82 g (2 * (j + 1) * arithmeticExplicitInequalities_26 a j ^ (a + 1))

end Arithmetic.IntegerAbcCorollaries.ExplicitInequalitiesImpl
