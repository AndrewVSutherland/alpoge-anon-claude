module
public import P.ExplicitAbcCorollaries.SquarefreeGaps.RangeFactorial

@[expose] public section

namespace Arithmetic.IntegerAbcCorollaries.ExplicitInequalitiesImpl

def SquarefreePrimeCondition_2 (c : ℕ → ℕ → ℕ) : Prop :=
  ∀ k : ℕ, 1 ≤ k → ∀ x t m : ℕ, arithmeticExplicitInequalities_7 c k ≤ x → arithmeticExplicitInequalities_22 k ≤ t → x ≤ m → m ≤ 2 * x →
    (∀ i : ℕ, 1 ≤ i → i ≤ t → ¬ Squarefree (m + i)) →
      ∃ (n : ℕ) (a p : Fin k → ℕ), m < n ∧ n ≤ m + t ∧ (∀ j, a j < 60 * k) ∧
        (∀ j, (p j).Prime) ∧ Function.Injective p ∧ (∀ j, t < 10 * p j) ∧
        ∏ j, p j ^ 2 ≤ x ∧ ∀ j, p j ^ 2 ∣ n + a j

def CardConditionCondition_21 : Prop :=
  ∀ c : ℕ → ℕ → ℕ, NaturalRadicalIocCondition c → SquarefreePrimeCondition → SquarefreeNaturalRadicalCondition →
    CardFilterCondition_2 → CardCondition_38 → SquarefreePrimeCondition_2 c

def SquarefreeNcardCondition_6 (c : ℕ → ℕ → ℕ) : Prop :=
  ∀ k : ℕ, 1 ≤ k → ∀ x t : ℕ, arithmeticExplicitInequalities_7 c k ≤ x → 1 ≤ t →
    ({m : ℕ | x ≤ m ∧ m ≤ 2 * x ∧ Squarefree m ∧
        ∀ i : ℕ, 1 ≤ i → i ≤ t → ¬ Squarefree (m + i)}.ncard : ℝ) ≤
      (arithmeticExplicitInequalities_6 k : ℝ) * x / (t : ℝ) ^ k

def SquarefreeConditionCondition_2 : Prop :=
  ∀ c : ℕ → ℕ → ℕ, SquarefreePrimeCondition_2 c → SquarefreeCondition_3 → PrimeInjectiveCondition_3 →
    ArithmeticCondition_93 → SquarefreeNcardCondition_6 c

def SquarefreeNcardCondition (c : ℕ → ℕ → ℕ) : Prop :=
  ∀ k : ℕ, 1 ≤ k → ∀ N t : ℕ, 1 ≤ t →
    ({m : ℕ | arithmeticExplicitInequalities_7 c k ≤ m ∧ m ≤ N ∧ Squarefree m ∧
        ∀ i : ℕ, 1 ≤ i → i ≤ t → ¬ Squarefree (m + i)}.ncard : ℝ) ≤
      2 * (arithmeticExplicitInequalities_6 k : ℝ) * N / (t : ℝ) ^ k

def ArithmeticExplicitInequalities_14 : Prop := ∀ c : ℕ → ℕ → ℕ, SquarefreeNcardCondition_6 c → SquarefreeNcardCondition c

end Arithmetic.IntegerAbcCorollaries.ExplicitInequalitiesImpl
