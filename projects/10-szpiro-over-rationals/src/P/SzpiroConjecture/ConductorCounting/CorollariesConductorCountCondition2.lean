module
public import P.SzpiroConjecture.ConductorCounting.CardConditionCondition

@[expose] public section

namespace Corollaries.ConductorCount

open Corollaries.ConductorCountBounds

def CoprimeCondition_6 : Prop :=
  ∀ f : ℕ → ℤ → ℤ → ℕ, ZMODCondition_2 f →
    rangeFactorizationProd f 0 = 0 ∧ rangeFactorizationProd f 1 = 1 ∧
    ∀ m n : ℕ, m.Coprime n → rangeFactorizationProd f (m * n) = rangeFactorizationProd f m * rangeFactorizationProd f n

def CoprimeConditionZMODCondition : Prop :=
  CoprimeCondition_7 → ZMODCondition_3 → FactorizationProdCondition → CoprimeCondition_6

def PrimeCondition_27 : Prop :=
  ∀ p : ℕ, p.Prime → 5 ≤ p → ∀ A B : ℤ,
    (corollariesInProof_19 p 1 A B : ℝ) =
      -(corollariesConductorCount (CorollariesCondition_26 p 2 A B) + corollariesConductorCount (CorollariesConductorCountCondition_2 p 1 2 A B)) ∧
    corollariesInProof_19 p 2 A B = 0 ∧
    ∀ k : ℕ, 1 ≤ k → (corollariesInProof_19 p (k + 2) A B : ℝ) =
      corollariesConductorCount (CorollariesCondition_26 p (k + 1) A B) - corollariesConductorCount (CorollariesCondition_26 p (k + 2) A B) +
      (if 5 ≤ k then
        corollariesConductorCount (CorollariesCondition_35 p (k - 4) A B) - corollariesConductorCount (CorollariesCondition_35 p (k - 3) A B)
      else 0) + corollariesConductorCount_7 p A B k

def PrimeCondition_42 : Prop :=
  ∀ (f : ℕ → ℤ → ℤ → ℕ) (p : ℕ), p.Prime → 5 ≤ p →
    rangeFactorizationProd f p = -1 / (p : ℝ) ^ 2 ∧
    ∀ k : ℕ, rangeFactorizationProd f (p ^ (k + 2)) = corollariesConductorCount_6 p k * ((p : ℝ) ^ k) ^ ((5 : ℝ) / 6)

def PrimeConditionCondition_30 : Prop := PrimeCondition_27 → PrimeCondition_23 → RangeCondition_6 → PrimeCondition_24 → PrimeCondition_42

def AlgebraMapAdjoinCondition : Prop :=
  ∀ p : ℕ, 5 ≤ p →
    (∀ k : ℕ, 0 ≤ corollariesConductorCount_6 p k ∧ corollariesConductorCount_6 p k ≤ 3 / (p : ℝ) ^ (k + 1)) ∧
    HasSum (fun k : ℕ => corollariesConductorCount_6 p k * ((p : ℝ) ^ k) ^ ((5 : ℝ) / 6))
      (corollariesConductorCount_9 p - 1 + 1 / (p : ℝ) ^ 2) ∧ 1 ≤ corollariesConductorCount_9 p

def RangeCondition_19 : Prop :=
  ∀ (f : ℕ → ℤ → ℤ → ℕ) (p : ℕ), (p = 2 ∨ p = 3) →
    rangeFactorizationProd f p = -1 ∧ (∀ k : ℕ, rangeFactorizationProd f (p ^ (k + 2)) = rangeInProof_43 f p k) ∧
    (∀ k : ℕ, 0 ≤ rangeInProof_43 f p k ∧
      rangeInProof_43 f p k ≤ (p : ℝ) ^ 12 * (p : ℝ) ^ (-(k : ℝ) / 6)) ∧ 0 < rangeInProof_43 f p 0

def RangeConditionCondition_6 : Prop := RangeCorollariesCondition → RangeCondition_19

def PrimeHasSumCondition_2 : Prop :=
  ∀ (f : ℕ → ℤ → ℤ → ℕ) (p : ℕ), p.Prime → 5 ≤ p →
    HasSum (fun e : ℕ => rangeFactorizationProd f (p ^ e)) (corollariesConductorCount_9 p) ∧
    ∀ E : ℕ, ∑ e ∈ Finset.range E, |rangeFactorizationProd f (p ^ e)| * ((p : ℝ) ^ e) ^ ((1 : ℝ) / 36) ≤
      1 + 20 * (p : ℝ) ^ (-(13 : ℝ) / 12)

def PrimeConditionCondition_33 : Prop := PrimeCondition_42 → AlgebraMapAdjoinCondition → PrimeHasSumCondition_2

def HasSumRangeCondition : Prop :=
  ∀ (f : ℕ → ℤ → ℤ → ℕ) (p : ℕ), (p = 2 ∨ p = 3) →
    HasSum (fun e : ℕ => rangeFactorizationProd f (p ^ e)) (rangeInProof_40 f p) ∧ 0 < rangeInProof_40 f p ∧
    ∀ E : ℕ, ∑ e ∈ Finset.range E, |rangeFactorizationProd f (p ^ e)| * ((p : ℝ) ^ e) ^ ((1 : ℝ) / 36) ≤
      (p : ℝ) ^ 17

def RangeConditionCondition_7 : Prop := RangeCondition_19 → HasSumRangeCondition

def IccCondition_3 : Prop :=
  ∀ f : ℕ → ℤ → ℤ → ℕ, ZMODCondition_2 f → ∀ N : ℕ,
    ∑ n ∈ Finset.Icc 1 N, |rangeFactorizationProd f n| * (n : ℝ) ^ ((1 : ℝ) / 36) ≤ corollariesConductorCount_5

def CoprimeConditionIccCondition : Prop :=
  CoprimeCondition_6 → CommSemiringDivisorsCondition → PrimeHasSumCondition_2 → HasSumRangeCondition → IccCondition_3

def MultipliablePrimesCondition_2 : Prop :=
  ∀ f : ℕ → ℤ → ℤ → ℕ, ZMODCondition_2 f →
    Multipliable (fun p : Nat.Primes => towerConstantsMax f p) ∧ ∀ Y : ℝ, 1 ≤ Y →
      |∑ n ∈ Finset.Icc 1 ⌊Y⌋₊, rangeFactorizationProd f n - ∏' p : Nat.Primes, towerConstantsMax f p| ≤
        corollariesConductorCount_5 * Y ^ (-(1 : ℝ) / 36)

def CoprimeConditionIccCondition_2 : Prop :=
  CoprimeCondition_6 → IccCondition_3 → PrimeHasSumCondition_2 → HasSumRangeCondition → MultipliablePrimesCondition_2

def CorollariesConductorCountCondition_18 : Prop :=
  MultipliablePrimesCondition_2 → AlgebraMapAdjoinCondition → HasSumRangeCondition → VolumeToRealCondition → MultipliablePrimesCondition

def CorollariesConductorCountCondition_4 : Prop :=
  MultipliablePrimesCondition_2 → VolumeToRealCondition → ∀ C₁ C₂ : ℕ → ℕ, PrimeConditionCardCondition C₂ → PrimeConditionCardCondition_5 C₁ →
    CardIccCondition C₁ C₂ → PrimeConditionNcardCondition_4 (corollariesInProof_52 C₁ C₂)

def NcardConditionCondition_7 : Prop :=
  0 < corollariesConductorCount_8 → NcardCondition_7 → AsymptoticsIsEquivalentCondition

def CorollariesConductorCountCondition_12 : Prop := ComputableMaxCondition → ComputableMaxCondition_3

end Corollaries.ConductorCount
