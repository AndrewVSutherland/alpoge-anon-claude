module
public import P.ExplicitAbcCorollaries.SquarefreeGaps.RangeFactorial

@[expose] public section

namespace Arithmetic.IntegerAbcCorollaries.ExplicitInequalitiesImpl

def NcardCondition_2 : Prop :=
  ∀ (P : ℕ → Prop) (q : ℕ), 0 < q → (∀ m, P (m + q) ↔ P m) → ∀ N : ℕ,
    |({m : ℕ | 1 ≤ m ∧ m ≤ N ∧ P m}.ncard : ℝ) - ({m : ℕ | m < q ∧ P m}.ncard : ℝ) / q * N| ≤
      2 * q

def FactorialCondition_7 : Prop :=
  ∀ z g m : ℕ, PrimeConditionCondition_10 z g (m + z.factorial ^ 2) ↔ PrimeConditionCondition_10 z g m

def SquarefreeNcardCondition_2 : Prop :=
  ∀ z g N : ℕ, 1 ≤ z → 1 ≤ g →
    |({m : ℕ | 1 ≤ m ∧ m ≤ N ∧ Squarefree m ∧ sInfSquarefree m = g}.ncard : ℝ) -
        ({m : ℕ | 1 ≤ m ∧ m ≤ N ∧ PrimeConditionCondition_10 z g m}.ncard : ℝ)| ≤
      ((g : ℝ) + 1) * ((N : ℝ) / z + Real.sqrt (N + g))

def SquarefreeConditionCondition : Prop := SquarefreeCondition_2 → PrimeNcardCondition → SquarefreeNcardCondition_2

def SquarefreeNcardCondition_3 : Prop :=
  ∀ g : ℕ, 1 ≤ g → ∀ j N N' : ℕ, factorialInProof_82 g j ≤ N → factorialInProof_82 g j ≤ N' →
    |({m : ℕ | 1 ≤ m ∧ m ≤ N ∧ Squarefree m ∧ sInfSquarefree m = g}.ncard : ℝ) / N -
        ({m : ℕ | 1 ≤ m ∧ m ≤ N' ∧ Squarefree m ∧ sInfSquarefree m = g}.ncard : ℝ) / N'| ≤
      1 / ((j : ℝ) + 1)

def NcardConditionFactorialCondition : Prop :=
  NcardCondition_2 → FactorialCondition_7 → SquarefreeNcardCondition_2 → SquarefreeNcardCondition_3

end Arithmetic.IntegerAbcCorollaries.ExplicitInequalitiesImpl
