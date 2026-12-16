module
public import P.SzpiroConjecture.DiophantineCorollaries.CorollariesCondition4
public import Mathlib.Computability.Partrec

@[expose] public section

namespace Corollaries

open AbcStatement

def CoprimeNaturalRadicalCondition_4 (κ C : ℕ → ℕ → ℕ) : Prop :=
  ∀ g : ℕ, 2 ≤ g → ∀ k N : ℕ, 0 < N → N.Coprime g → digitsFilter g N ≤ k →
    (N : ℝ) ≤ C g k * (naturalRadical N : ℝ) ^ (κ g k)

def CoprimeCondition_9 (Q : ℕ → ℕ → ℕ) : Prop :=
  ∀ g : ℕ, 2 ≤ g → ∀ k N y q : ℕ, N.Coprime g → digitsFilter g N ≤ k → 2 ≤ y →
    N = y ^ q → q ≤ Q g k

def CoprimePrimeCondition_4 (L : ℕ → ℕ → ℕ) : Prop :=
  ∀ g : ℕ, 2 ≤ g → ∀ k N : ℕ, 2 ≤ N → N.Coprime g → digitsFilter g N ≤ k →
    ∃ p : ℕ, p.Prime ∧ p ∣ N ∧ Real.log N ≤ L g k * p

def rangeInProof_38 (κ : ℕ → ℕ) (k : ℕ) : ℕ := ∑ n ∈ Finset.range (k + 2), κ n

def rangeFactorial_10 (C κ : ℕ → ℕ) (g k : ℕ) : ℕ :=
  g * (∑ n ∈ Finset.range (k + 2), C n) * g.factorial ^ rangeInProof_38 κ k + g

def maxRange_4 (C κ : ℕ → ℕ) (g k : ℕ) : ℕ :=
  max (rangeInProof_38 κ k) 1 + Nat.log 2 (max (rangeFactorial_10 C κ g k) 1) + 1

def logMax_8 (C κ : ℕ → ℕ) (g k : ℕ) : ℕ :=
  Nat.log 2 (max (rangeFactorial_10 C κ g k) 1) + 1 + 2 * max (rangeInProof_38 κ k) 1

def RangeRangeFactorialCondition_2 : Prop :=
  ∀ κ C : ℕ → ℕ, (∀ n : ℕ, 3 ≤ n → UnivGcdCondition_3 n (κ n) (C n)) →
    CoprimeNaturalRadicalCondition_4 (fun _ k ↦ rangeInProof_38 κ k) (rangeFactorial_10 C κ)

def CoprimeConditionMaxRangeCondition : Prop :=
  ∀ κ C : ℕ → ℕ, (∀ n : ℕ, 3 ≤ n → UnivGcdCondition_3 n (κ n) (C n)) →
    CoprimeCondition_9 (maxRange_4 C κ)

def LogMaxCondition_4 : Prop :=
  ∀ κ C : ℕ → ℕ, (∀ n : ℕ, 3 ≤ n → UnivGcdCondition_3 n (κ n) (C n)) →
    CoprimePrimeCondition_4 (logMax_8 C κ)

def ComputableRangeFactorialCondition : Prop :=
  ∀ κ C : ℕ → ℕ, Computable κ → Computable C →
    Computable₂ (rangeFactorial_10 C κ) ∧ Computable₂ (maxRange_4 C κ) ∧
      Computable₂ (logMax_8 C κ)

def RangeRangeFactorialCondition : Prop :=
  ∀ κ C : ℕ → ℕ, (∀ n : ℕ, 3 ≤ n → UnivGcdCondition_3 n (κ n) (C n)) → CardDigitsFilterCondition →
    CoprimeNaturalRadicalCondition_4 (fun _ k ↦ rangeInProof_38 κ k) (rangeFactorial_10 C κ)

def CoprimeConditionMaxCondition : Prop :=
  ∀ κ C : ℕ → ℕ → ℕ, CoprimeNaturalRadicalCondition_4 κ C →
    CoprimeCondition_9 (fun g k ↦ max (κ g k) 1 + Nat.log 2 (max (C g k) 1) + 1)

def LogMaxCondition_5 : Prop :=
  ∀ κ C : ℕ → ℕ → ℕ, CoprimeNaturalRadicalCondition_4 κ C →
    CoprimePrimeCondition_4 (fun g k ↦ Nat.log 2 (max (C g k) 1) + 1 + 2 * max (κ g k) 1)

end Corollaries
