import P.DiophantineApplications.FourTermFunctionFields.IsNondegenerateZeroSum
import P.DiophantineApplications.FourTermFunctionFields.Lam

noncomputable section
namespace Arithmetic.LevelSeven
open Arithmetic.FourTermSeventhPowers Arithmetic.PadicValuationGraphs

def FullImpl : Prop := ∀ M : ℕ, Odd M → {s : Fin 4 → ℤ | IsNondegenerateZeroSum s ∧ Finset.univ.gcd s = 1 ∧
  ∀ i (l : ℕ), l.Prime → ¬ l ∣ M → (l : ℤ) ∣ s i → (l : ℤ) ^ 7 ∣ s i}.Finite
def UnivGcdCondition_9 : Prop := ∀ c : Fin 4 → ℤ, {s : Fin 4 → ℤ | IsNondegenerateZeroSum s ∧ ∃ (x : Fin 4 → ℤ) (k : Fin 4 → ℕ),
  (∀ i, 7 ≤ k i ∧ s i = c i * x i ^ k i) ∧ Finset.univ.gcd x = 1 ∧
  ((∃ i, k i ≠ 8) ∨ ∀ i, Odd (c i))}.Finite

def NullConditionOddCondition_2 : Prop := SquarefreeNatDegreeCondition_3 fun u => LowStepFtopData u (fun _ => {n | n = 0 ∨ 7 ≤ n}) →
  ¬ NullCondition u {s | IsNondegenerateZeroSum s ∧ ∃ i j k, i ≠ j ∧ 2 ^ 7 ∣ s i ∧ 2 ^ 7 ∣ s j ∧ Odd (s k)}
def ConeNullConditionCondition_2 : Prop := SquarefreeNatDegreeCondition_3 fun u => ∀ T, Cone T → LowStepFtopData u T →
  NullCondition u {s | IsNondegenerateZeroSum s ∧ ∃ i j k, i ≠ j ∧ Even (s i) ∧ Even (s j) ∧ Odd (s k)} → ∀ i, 8 ∈ T i

def FullCondition_11 : Prop := BaseConditionCondition → SubmonoidEndBaseConditionCondition_3 → NullConditionOddCondition_2
def FullCondition_6 : Prop := BaseConditionCondition → SubmonoidEndBaseConditionCondition_2 → ConeNullConditionCondition_2
def FullCondition_12 : Prop := ComputableIrreducibleCondition → ConeNullConditionCondition → FiniteDimensionalSubalgebraCondition → NullConditionOddCondition → NullConditionOddCondition_2 → FullImpl
def FullCondition_5 : Prop := ComputableIrreducibleCondition → ConeNullConditionCondition → FiniteDimensionalSubalgebraCondition → NullConditionOddCondition → ConeNullConditionCondition_2 → FullImpl → UnivGcdCondition_9

end Arithmetic.LevelSeven
