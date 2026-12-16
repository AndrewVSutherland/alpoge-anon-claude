module
public import P.ExplicitAbcCorollaries.IntegerCorollaries.NthSquarefree
public import P.ExplicitAbcCorollaries.IntegerCorollaries.PrimeConditionCondition

@[expose] public section

namespace Arithmetic.IntegerAbcCorollaries

open AbcStatement Corollaries

def PrimeConditionNcardCondition_5 : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, ∀ x : ℕ, 1 ≤ x →
    ({n : ℕ | 1 ≤ n ∧ n ≤ x ∧ PrimeCondition_6 n ∧ PrimeCondition_6 (n + 1)}.ncard : ℝ) ≤ C * (x : ℝ) ^ ε

def ArithmeticCondition_606 : Prop := {n : ℕ | ArithmeticAbelianHeightsCondition_11 3 n ∧ ArithmeticAbelianHeightsCondition_11 3 (n + 2)}.Finite

def PrimeConditionCondition_11 : Prop := ∀ n : ℕ, PrimeCondition_6 n → ∃ a b : ℕ, n = a ^ 2 * b ^ 3

def ArithmeticCondition_406 : Prop :=
  ∀ a b c d a' c' : ℕ, 0 < a → 0 < b → 0 < d → d ^ 3 * c ^ 2 = b ^ 3 * a ^ 2 + 1 →
    d ^ 3 * c' ^ 2 = b ^ 3 * a' ^ 2 + 1 → a < a' → 2 * a ≤ a'

def NcardLogCondition : Prop :=
  ∀ b d X : ℕ, 0 < b → 0 < d →
    {a : ℕ | 1 ≤ a ∧ a ≤ X ∧ ∃ c : ℕ, d ^ 3 * c ^ 2 = b ^ 3 * a ^ 2 + 1}.ncard ≤
      Nat.log 2 X + 1

def ArithmeticConditionCondition_108 : Prop := ArithmeticCondition_406 → NcardLogCondition

def NaturalInequalityAtCondition_5 : Prop :=
  ∀ ε K : ℝ, 0 < ε → NaturalInequalityAt ε K → ∀ n a b c d : ℕ, 0 < n → n = a ^ 2 * b ^ 3 →
    n + 1 = c ^ 2 * d ^ 3 → ((b * d : ℕ) : ℝ) ^ ((1 + ε) / 2) ≤ K * ((n + 1 : ℕ) : ℝ) ^ ε

def QualitativeNaturalAbcCondition_14 : Prop :=
  PrimeConditionCondition_11 → NcardLogCondition → NaturalInequalityAtCondition_5 → QualitativeNaturalAbc → PrimeConditionNcardCondition_5

def ArithmeticConditionCondition_115 : Prop := (∃ K, GcdNatAbsCondition (1 / 10) K) → ArithmeticCondition_606

end Arithmetic.IntegerAbcCorollaries
