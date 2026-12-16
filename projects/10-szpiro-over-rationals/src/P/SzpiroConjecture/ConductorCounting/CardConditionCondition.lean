module
public import P.SzpiroConjecture.ConductorCounting.CommSemiringDivisorsCondition

@[expose] public section

namespace Corollaries.ConductorCount

open Corollaries.ConductorCountBounds

def NatAbsPrimeCondition : Prop :=
  ∀ A B : ℤ, negCubicDiscr A B ≠ 0 →
    natAbsPrimeFactors_2 A B * natAbsInProof_6 A B = (negCubicDiscr A B).natAbs ∧
    ∀ p : ℕ, p.Prime → (natAbsInProof_6 A B).factorization p = corollariesInProof_31 p A B ∧
      corollariesInProof_31 p A B + corollariesInProof_14 p A B = padicValIntInProof_2 p A B ∧
      (natAbsPrimeFactors_2 A B).factorization p = corollariesInProof_14 p A B ∧
      (5 ≤ p → (CorollariesCondition_20 p A B ↔ 1 ≤ corollariesInProof_31 p A B))

def FactorizationProdCondition : Prop :=
  ∀ (f : ℕ → ℤ → ℤ → ℕ) (n : ℕ) (A B : ℤ), |factorizationProd n A B| ≤ 1 ∧
    (1 ≤ n → 0 < factorizationProd_2 f n A B ∧ factorizationProd_2 f n A B ≤ n)

def PrimeZMODCondition : Prop :=
  ∀ f : ℕ → ℤ → ℤ → ℕ, ZMODCondition_2 f → ∀ p : ℕ, p.Prime → ∀ e : ℕ,
    ∀ A B A' B' : ℤ, A ≡ A' [ZMOD (p : ℤ) ^ (6 * e)] → B ≡ B' [ZMOD (p : ℤ) ^ (6 * e)] →
      corollariesInProof_19 p e A B = corollariesInProof_19 p e A' B' ∧
      (corollariesInProof_19 p e A B ≠ 0 → corollariesConductorCount_2 f p e A B = corollariesConductorCount_2 f p e A' B')

def ZMODCondition_3 : Prop :=
  ∀ f : ℕ → ℤ → ℤ → ℕ, ZMODCondition_2 f → ∀ n : ℕ,
    ∀ A B A' B' : ℤ, A ≡ A' [ZMOD (n : ℤ) ^ 6] → B ≡ B' [ZMOD (n : ℤ) ^ 6] →
      factorizationProd n A B = factorizationProd n A' B' ∧
      (factorizationProd n A B ≠ 0 → factorizationProd_2 f n A B = factorizationProd_2 f n A' B')

def PrimeZMODConditionZMODCondition : Prop := PrimeZMODCondition → ZMODCondition_3

def NatAbsDivisorsCondition_2 : Prop :=
  ∀ A B : ℤ, negCubicDiscr A B ≠ 0 →
    (∀ n : ℕ, 1 ≤ n → factorizationProd n A B ≠ 0 → n ∣ 36 * (negCubicDiscr A B).natAbs ^ 3) ∧
    ((36 * (negCubicDiscr A B).natAbs ^ 3).divisors.filter fun n => factorizationProd n A B ≠ 0).card ≤
      9 * 3 ^ (natAbsPrimeFactors_2 A B).primeFactors.card

def CorollariesConductorCountCondition_17 : Prop := NatAbsPrimeCondition → CommSemiringDivisorsCondition → NatAbsDivisorsCondition_2

def NatAbsDivisorsCondition : Prop :=
  ∀ (f : ℕ → ℤ → ℤ → ℕ) (A B : ℤ), negCubicDiscr A B ≠ 0 → ∀ φ : ℝ → ℝ,
    ∑ n ∈ (36 * (negCubicDiscr A B).natAbs ^ 3).divisors,
        (factorizationProd n A B : ℝ) * φ (factorizationProd_2 f n A B) =
      corollariesConductorCount (PrimeCondition A B) *
        φ (((|negCubicDiscr A B| : ℤ) : ℝ) / corollariesConductorCount_3 f A B)

def CorollariesConductorCountCondition_8 : Prop := NatAbsPrimeCondition → CommSemiringDivisorsCondition → NatAbsDivisorsCondition

def PrimeConditionIccCondition : Prop :=
  ∀ (f : ℕ → ℤ → ℤ → ℕ) (X Y : ℝ), 1 ≤ Y → ∀ A B : ℤ, negCubicDiscr A B ≠ 0 →
    |corollariesConductorCount (PrimeCondition A B ∧ (corollariesConductorCount_3 f A B : ℝ) ≤ X) -
        ∑ n ∈ Finset.Icc 1 ⌊Y⌋₊, factorizationProd_3 f X n A B| ≤
      corollariesConductorCount (FactorizationProdCondition_2 f X Y A B) * (9 * 3 ^ (natAbsPrimeFactors_2 A B).primeFactors.card)

def CorollariesConductorCountCondition_10 : Prop :=
  NatAbsDivisorsCondition → NatAbsDivisorsCondition_2 → FactorizationProdCondition → PrimeConditionIccCondition

def PrimeConditionCondition_38 : Prop :=
  ∀ A B : ℤ, negCubicDiscr A B ≠ 0 → ∃ (d : ℕ) (A' B' : ℤ), 1 ≤ d ∧ A = (d : ℤ) ^ 4 * A' ∧
    B = (d : ℤ) ^ 6 * B' ∧ PrimeCondition A' B'

def PrimeConditionCondition_45 : Prop :=
  ∀ (f : ℕ → ℤ → ℤ → ℕ) (d : ℕ) (A' B' : ℤ), 1 ≤ d → PrimeCondition A' B' →
    negCubicDiscr A' B' ≠ 0 → ∀ n : ℕ, 1 ≤ n →
      factorizationProd n ((d : ℤ) ^ 4 * A') ((d : ℤ) ^ 6 * B') ≠ 0 →
      n ∣ 36 * d * natAbsInProof_6 A' B' ^ 3 ∧
      factorizationProd_2 f n ((d : ℤ) ^ 4 * A') ((d : ℤ) ^ 6 * B') ≤ natAbsInProof_6 A' B'

def CorollariesConductorCountCondition_11 : Prop := NatAbsPrimeCondition → PrimeConditionCondition_45

def PrimeConditionPrimeFactorsCondition : Prop :=
  ∀ (f : ℕ → ℤ → ℤ → ℕ) (X Y : ℝ), 1 ≤ X → 1 ≤ Y → ∀ A B : ℤ, FactorizationProdCondition_2 f X Y A B →
    ∃ (d : ℕ) (A' B' : ℤ), 1 ≤ d ∧ A = (d : ℤ) ^ 4 * A' ∧ B = (d : ℤ) ^ 6 * B' ∧
      PrimeCondition A' B' ∧ negCubicDiscr A' B' ≠ 0 ∧
      (d : ℝ) ^ 12 * natAbsPrimeFactors_2 A' B' ≤ X ∧
      Y < 36 * (d : ℝ) * (natAbsInProof_6 A' B' : ℝ) ^ 3 ∧
      (natAbsPrimeFactors_2 A B).primeFactors.card ≤
        (d * natAbsPrimeFactors_2 A' B').primeFactors.card

def CorollariesConductorCountCondition_13 : Prop :=
  PrimeConditionCondition_38 → PrimeConditionCondition_45 → NatAbsPrimeCondition → PrimeConditionPrimeFactorsCondition

def PrimeConditionCardCondition_4 (C₁ C₂ : ℕ → ℕ) : Prop :=
  ∀ n : ℕ, ∀ X T : ℝ, 1 ≤ X → 0 < T → ∀ S : Finset (ℤ × ℤ),
    (∀ q ∈ S, PrimeCondition q.1 q.2 ∧ negCubicDiscr q.1 q.2 ≠ 0 ∧
      (natAbsPrimeFactors_2 q.1 q.2 : ℝ) ≤ X ∧ T < natAbsInProof_6 q.1 q.2) →
    (S.card : ℝ) ≤ corollariesInProof_21 n * X ^ ((1 : ℝ) / 2 + 1 / ((n : ℝ) + 1)) +
      2 * (C₁ n + C₂ n) * X ^ ((5 : ℝ) / 6 + 1 / ((n : ℝ) + 1)) * T ^ (-(1 : ℝ) / 12)

def CardConditionCondition_31 : Prop :=
  NatAbsPrimeCondition → PrimeConditionCardCondition_2 → ∀ C₁ C₂ : ℕ → ℕ, CardCondition_20 C₁ → PrimeConditionCardCondition C₂ →
    PrimeConditionCardCondition_4 C₁ C₂

def CardCondition_70 (C₁ C₂ : ℕ → ℕ) : Prop :=
  ∀ (f : ℕ → ℤ → ℤ → ℕ) (n : ℕ) (X Y : ℝ), 1 ≤ Y → Y ≤ X → ∀ S : Finset (ℤ × ℤ),
    (∀ q ∈ S, FactorizationProdCondition_2 f X Y q.1 q.2) →
    (S.card : ℝ) ≤
      corollariesInProof_73 C₁ C₂ n * X ^ ((5 : ℝ) / 6 + 1 / ((n : ℝ) + 1)) * Y ^ (-(1 : ℝ) / 36)

def CardConditionCondition_20 : Prop :=
  PrimeConditionPrimeFactorsCondition → ∀ C₁ C₂ : ℕ → ℕ, PrimeConditionCardCondition_4 C₁ C₂ → CardCondition_70 C₁ C₂

def PrimeFactorsCardCondition_6 : Prop :=
  ∀ (f : ℕ → ℤ → ℤ → ℕ) (n : ℕ) (X Y : ℝ), 1 ≤ X → 1 ≤ Y → ∀ A B : ℤ, FactorizationProdCondition_2 f X Y A B →
    (3 : ℝ) ^ (natAbsPrimeFactors_2 A B).primeFactors.card ≤
      (arithmeticExplicitInequalities_3 n : ℝ) ^ 2 * X ^ (2 / ((n : ℝ) + 1))

def CorollariesConductorCountCondition_3 : Prop := PrimeConditionPrimeFactorsCondition → PrimeFactorsCardCondition → PrimeFactorsCardCondition_6

def PrimeConditionCardCondition_5 (C : ℕ → ℕ) : Prop :=
  ∀ n : ℕ, ∀ X : ℝ, 1 ≤ X → ∀ S : Finset (ℤ × ℤ),
    (∀ q ∈ S, PrimeCondition q.1 q.2 ∧ negCubicDiscr q.1 q.2 ≠ 0 ∧
      (natAbsPrimeFactors_2 q.1 q.2 : ℝ) ≤ X ∧ X ^ 2 < ((|q.1| ^ 3 : ℤ) : ℝ)) →
    (S.card : ℝ) ≤ (corollariesInProof_21 n + C n) * X ^ ((2 : ℝ) / 3 + 1 / ((n : ℝ) + 1))

def CardConditionCondition_27 : Prop := PrimeConditionCardCondition_2 → ∀ C : ℕ → ℕ, CardCondition_20 C → PrimeConditionCardCondition_5 C

def ZMODConditionCorollariesCondition : Prop :=
  ∀ f : ℕ → ℤ → ℤ → ℕ, ZMODCondition_2 f → ∀ (n : ℕ) (X : ℝ), 1 ≤ n → (n : ℝ) ≤ X →
    ∀ U : Finset (ℤ × ℤ),
      (∀ q ∈ U, negCubicDiscr q.1 q.2 ≠ 0 ∧ ((|q.1| ^ 3 : ℤ) : ℝ) ≤ X ^ 2) →
      (∀ q : ℤ × ℤ, negCubicDiscr q.1 q.2 ≠ 0 → ((|q.1| ^ 3 : ℤ) : ℝ) ≤ X ^ 2 →
        ((|negCubicDiscr q.1 q.2| : ℤ) : ℝ) ≤ n * X → q ∈ U) →
      |∑ q ∈ U, factorizationProd_3 f X n q.1 q.2 - corollariesConductorCount_4 * rangeFactorizationProd f n * X ^ ((5 : ℝ) / 6)| ≤
        48 * (n : ℝ) ^ 13 * X ^ ((2 : ℝ) / 3)

def ZMODConditionCondition : Prop := CardNcardCondition → ZMODCondition_3 → FactorizationProdCondition → ZMODConditionCorollariesCondition

def CardIccCondition (C₁ C₂ : ℕ → ℕ) : Prop :=
  ∀ f : ℕ → ℤ → ℤ → ℕ, ZMODCondition_2 f → ∀ (n : ℕ) (X Y : ℝ), 1 ≤ Y → Y ≤ X →
    ∀ S : Finset (ℤ × ℤ),
      (∀ q : ℤ × ℤ, q ∈ S ↔ q ∈ primeCondition_5 f X ∧ ((|q.1| ^ 3 : ℤ) : ℝ) ≤ X ^ 2) →
      |(S.card : ℝ) -
          corollariesConductorCount_4 * (∑ m ∈ Finset.Icc 1 ⌊Y⌋₊, rangeFactorizationProd f m) * X ^ ((5 : ℝ) / 6)| ≤
        48 * Y ^ 14 * X ^ ((2 : ℝ) / 3) + 9 * (arithmeticExplicitInequalities_3 n : ℝ) ^ 2 * corollariesInProof_73 C₁ C₂ n *
          X ^ ((5 : ℝ) / 6 + 3 / ((n : ℝ) + 1)) * Y ^ (-(1 : ℝ) / 36)

def CardConditionCondition_19 : Prop :=
  PrimeConditionIccCondition → ZMODConditionCorollariesCondition → CorollariesCondition_30 → PrimeFactorsCardCondition_6 →
    ∀ C₁ C₂ : ℕ → ℕ, CardCondition_70 C₁ C₂ → CardIccCondition C₁ C₂

end Corollaries.ConductorCount
