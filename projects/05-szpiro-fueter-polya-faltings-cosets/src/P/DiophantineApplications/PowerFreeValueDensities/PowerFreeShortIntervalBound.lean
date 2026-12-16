module
public import P.DiophantineApplications.PowerFreeValueDensities.CorollariesUpdateCondition2

@[expose] public section

noncomputable section

namespace Corollaries.PowerFreeValues

open Polynomial Finset Real Corollaries

def PowerFreeShortIntervalBound (N₀ : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ) : Prop :=
  ∀ f : ℤ[X], (f.map (Int.castRingHom ℚ)).Separable → ∀ H : ℕ, (∀ i, |f.coeff i| ≤ (H : ℤ)) →
    ∀ k : ℕ, 2 ≤ k → ∀ a b N L : ℕ, N₀ f.natDegree H k a b ≤ N → N ≤ L ^ (a + 1) → L ≤ N →
      |(powerFreeCountIoc f k N L : ℝ) - powerFreeDensity f k * L| ≤
        (L : ℝ) / ((b : ℝ) + 1)

def CorollariesUpdateConditionCondition_19 : Prop :=
  ∀ K : ℕ → ℕ → ℕ → ℕ, CastRingHomSeparableCondition_5 K →
    PowerFreeShortIntervalBound (powerFreeShortIntervalThreshold K)

def CastRingHomSeparableCondition_21 : Prop :=
  ∀ f : ℤ[X], (f.map (Int.castRingHom ℚ)).Separable → ∀ H : ℕ, (∀ i, |f.coeff i| ≤ (H : ℤ)) →
    ∀ k : ℕ, 2 ≤ k → (∀ p : ℕ, p.Prime → ∃ m : ℤ, ¬ (p : ℤ) ^ k ∣ f.eval m) →
      corollariesUpdateCondition_13 f.natDegree H k ≤ powerFreeDensity f k

def PowerFreeValueInDyadicBound (N₀ : ℕ → ℕ → ℕ → ℕ) : Prop :=
  ∀ f : ℤ[X], (f.map (Int.castRingHom ℚ)).Separable → ∀ H : ℕ, (∀ i, |f.coeff i| ≤ (H : ℤ)) →
    ∀ k : ℕ, 2 ≤ k → (∀ p : ℕ, p.Prime → ∃ m : ℤ, ¬ (p : ℤ) ^ k ∣ f.eval m) →
      ∀ N : ℕ, N₀ f.natDegree H k ≤ N →
        ∃ m : ℤ, (N : ℤ) < m ∧ m ≤ 2 * N ∧ IsPowerFree k (f.eval m)

def CorollariesUpdateConditionCondition_10 : Prop :=
  ∀ K : ℕ → ℕ → ℕ → ℕ, CastRingHomSeparableCondition_5 K →
    PowerFreeValueInDyadicBound (powerFreeDyadicThreshold K)

open scoped Classical in
def SquarefreeShortIntervalBound (N₀ : ℕ → ℕ → ℕ) : Prop :=
  ∀ a b N L : ℕ, N₀ a b ≤ N → N ≤ L ^ (a + 1) → L ≤ N →
    |(#{m ∈ Ioc N (N + L) | Squarefree m} : ℝ) - 6 / π ^ 2 * (L : ℝ)| ≤
      (L : ℝ) / ((b : ℝ) + 1)

def CorollariesUpdateConditionCondition_6 : Prop :=
  ∀ K : ℕ → ℕ → ℕ → ℕ, CastRingHomSeparableCondition_5 K →
    SquarefreeShortIntervalBound (squarefreeShortIntervalThreshold K)

def SquarefreeInShortIntervalBound (N₀ : ℕ → ℕ) : Prop :=
  ∀ a N L : ℕ, N₀ a ≤ N → N ≤ L ^ (a + 1) → L ≤ N → ∃ m ∈ Ioc N (N + L), Squarefree m

def CorollariesUpdateConditionCondition_28 : Prop :=
  ∀ K : ℕ → ℕ → ℕ → ℕ, CastRingHomSeparableCondition_5 K →
    SquarefreeInShortIntervalBound (fun a => squarefreeShortIntervalThreshold K a 1)

def ComputableCondition_73 : Prop :=
  ∀ K : ℕ → ℕ → ℕ → ℕ, Computable (fun x : ℕ × ℕ × ℕ => K x.1 x.2.1 x.2.2) →
    Computable (fun x : ℕ × ℕ × ℕ × ℕ × ℕ =>
        powerFreeShortIntervalThreshold K x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2) ∧
      Computable (fun x : ℕ × ℕ × ℕ => powerFreeDyadicThreshold K x.1 x.2.1 x.2.2) ∧
      Computable (fun x : ℕ × ℕ => squarefreeShortIntervalThreshold K x.1 x.2)

def CastRingHomSeparableCondition_50 : Prop :=
  ∀ f : ℤ[X], (f.map (Int.castRingHom ℚ)).Separable → ∀ H : ℕ, (∀ i, |f.coeff i| ≤ (H : ℤ)) →
    ∃ (u v : ℤ[X]) (D : ℤ), D ≠ 0 ∧ |D| ≤ (corollariesUpdateCondition_3 f.natDegree H : ℤ) ∧
      u * f + v * derivative f = Polynomial.C D

def CoeffNatDegreeCondition_2 : Prop :=
  ∀ (f : ℤ[X]) (H J l : ℕ), f ≠ 0 → (∀ i, |f.coeff i| ≤ (H : ℤ)) →
    (rangeInProof_28 f J l).natDegree = J * f.natDegree ∧
      ∑ i ∈ range (J * f.natDegree + 1), |((rangeInProof_28 f J l).coeff i : ℝ)| ≤
        corollariesUpdateCondition_12 f.natDegree H J l

def CastRingHomSeparableCondition_37 : Prop :=
  ∀ (f : ℤ[X]) (H J : ℕ), (f.map (Int.castRingHom ℚ)).Separable →
    (∀ i, |f.coeff i| ≤ (H : ℤ)) →
      ((rangeInProof_28 f J (corollariesUpdateCondition_8 H)).map (Int.castRingHom ℚ)).Separable

open scoped Classical in
def CastRingHomSeparableCondition_80 : Prop :=
  ∀ K : ℕ → ℕ → ℕ → ℕ, CastRingHomSeparableCondition_5 K → ∀ f : ℤ[X],
    (f.map (Int.castRingHom ℚ)).Separable → ∀ H : ℕ, (∀ i, |f.coeff i| ≤ (H : ℤ)) →
      ∀ (J : ℕ) (m : ℤ) (P : ℝ), 1 ≤ P → (∀ i < J, f.eval (m + (i * corollariesUpdateCondition_8 H : ℕ)) ≠ 0) →
        P ^ #{i ∈ range J | ∃ p : ℕ, p.Prime ∧ P < p ∧
            (p : ℤ) ^ 2 ∣ f.eval (m + (i * corollariesUpdateCondition_8 H : ℕ))} ≤
          corollariesUpdateCondition_18 K f.natDegree H J * (|(m : ℝ)| + 1) ^ 2

def CorollariesUpdateConditionCondition_25 : Prop :=
  CoeffNatDegreeCondition_2 → CastRingHomSeparableCondition_37 → CastRingHomSeparableCondition_80

def SquarefreeIccCondition : Prop :=
  ∀ f : ℤ[X], (f.map (Int.castRingHom ℚ)).Separable → ∀ H : ℕ, (∀ i, |f.coeff i| ≤ (H : ℤ)) →
    ∀ k : ℕ, 2 ≤ k → ∀ z : ℕ, corollariesUpdateCondition_3 f.natDegree H + f.natDegree ≤ z →
      0 ≤ (∏ p ∈ (range (z + 1)).filter Nat.Prime,
          (1 - (rootCountMod f (p ^ k) : ℝ) / (p : ℝ) ^ k)) - powerFreeDensity f k ∧
        (∏ p ∈ (range (z + 1)).filter Nat.Prime,
          (1 - (rootCountMod f (p ^ k) : ℝ) / (p : ℝ) ^ k)) - powerFreeDensity f k ≤
          (f.natDegree : ℝ) / z

def CorollariesUpdateConditionCondition_24 : Prop := CastRingHomSeparableCondition_50 → PrimeDerivativeCondition → SquarefreeIccCondition

open scoped Classical in
def IocRangeCondition_2 : Prop :=
  ∀ (f : ℤ[X]) (k z N L : ℕ),
    |(#{m ∈ Ioc (N : ℤ) (N + L) | ∀ p ∈ (range (z + 1)).filter Nat.Prime,
          ¬ (p : ℤ) ^ k ∣ f.eval m} : ℝ) -
        L * ∏ p ∈ (range (z + 1)).filter Nat.Prime,
          (1 - (rootCountMod f (p ^ k) : ℝ) / (p : ℝ) ^ k)| ≤ 4 ^ (k * z)

open scoped Classical in
def CastRingHomSeparableCondition_85 : Prop :=
  ∀ K : ℕ → ℕ → ℕ → ℕ, CastRingHomSeparableCondition_5 K → ∀ f : ℤ[X],
    (f.map (Int.castRingHom ℚ)).Separable → ∀ H : ℕ, (∀ i, |f.coeff i| ≤ (H : ℤ)) →
      ∀ a b N L : ℕ, corollariesUpdateCondition_7 K f.natDegree H a b ≤ N → N ≤ L ^ (a + 1) → L ≤ N →
        (#{m ∈ Ioc (N : ℤ) (N + L) | ∃ p : ℕ, p.Prime ∧ corollariesUpdateCondition_17 f.natDegree H b < p ∧
            (p : ℤ) ^ 2 ∣ f.eval m} : ℝ) ≤ (L : ℝ) / (3 * ((b : ℝ) + 1))

def CorollariesUpdateConditionCondition_5 : Prop :=
  CastRingHomSeparableCondition_50 → DerivativePolynomialCondition → IocRangeCondition → CastRingHomSeparableCondition_80 →
    CastRingHomSeparableCondition_85

def CorollariesUpdateConditionCondition_12 : Prop :=
  SquarefreeIccCondition → IocRangeCondition_2 → CastRingHomSeparableCondition_85 → CorollariesUpdateConditionCondition_19

def CorollariesUpdateConditionCondition_22 : Prop :=
  CastRingHomSeparableCondition_50 → PrimeDerivativeCondition → CastRingHomSeparableCondition_21

def CorollariesUpdateConditionCondition_23 : Prop :=
  CorollariesUpdateConditionCondition_19 → CastRingHomSeparableCondition_21 → CorollariesUpdateConditionCondition_10

def CorollariesUpdateConditionCondition_20 : Prop :=
  CorollariesUpdateConditionCondition_19 → RangeFilterPolynomialCondition → CorollariesUpdateConditionCondition_6

def CorollariesUpdateConditionCondition_27 : Prop :=
  CorollariesUpdateConditionCondition_6 → CorollariesUpdateConditionCondition_28

end Corollaries.PowerFreeValues
