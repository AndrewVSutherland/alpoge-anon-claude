module
public import P.SzpiroConjecture.DiscriminantVolumes.NegCubicDiscr

@[expose] public section

namespace Corollaries.ConductorCountBounds

open AbcStatement

def CardCondition_20 (C : ℕ → ℕ) : Prop :=
  ∀ n : ℕ, ∀ X Z : ℝ, 1 ≤ X → 1 ≤ Z → ∀ S : Finset (ℤ × ℤ),
    (∀ q ∈ S, PrimeConditionCondition X Z q.1 q.2) →
    (S.card : ℝ) ≤ C n * X ^ (1 + 1 / ((n : ℝ) + 1)) * Z ^ (-(1 : ℝ) / 6)

def CardCondition_59 : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, ∀ X Z : ℝ, 1 ≤ X → 1 ≤ Z → ∀ S : Finset (ℤ × ℤ),
    (∀ q ∈ S, PrimeConditionCondition X Z q.1 q.2) → (S.card : ℝ) ≤ C * X ^ (1 + ε) * Z ^ (-(1 : ℝ) / 6)

def CardConditionMaxCondition : Prop :=
  ∀ K C : ℕ → ℕ, NumberFieldFinrankCondition_22 K → CoprimeNaturalRadicalCondition C → CardCondition_20 (maxInProof_21 K C)

def QualitativeNaturalAbcCardCondition : Prop := QualitativeNaturalAbc → MvPolynomialCardCondition_19 → CardCondition_59

def PrimeConditionCardCondition (C : ℕ → ℕ) : Prop :=
  ∀ n : ℕ, ∀ X : ℝ, 1 ≤ X → ∀ S : Finset (ℤ × ℤ),
    (∀ q ∈ S, PrimeCondition q.1 q.2 ∧ negCubicDiscr q.1 q.2 ≠ 0 ∧
      (natAbsPrimeFactors_2 q.1 q.2 : ℝ) ≤ X) →
    (S.card : ℝ) ≤ C n * X ^ ((5 : ℝ) / 6 + 1 / ((n : ℝ) + 1))

def NumberFieldFinrankCondition_8 : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, ∀ X : ℝ, 1 ≤ X → ∀ S : Finset (ℤ × ℤ),
    (∀ q ∈ S, PrimeCondition q.1 q.2 ∧ negCubicDiscr q.1 q.2 ≠ 0 ∧
      (natAbsPrimeFactors_2 q.1 q.2 : ℝ) ≤ X) →
    (S.card : ℝ) ≤ C * X ^ ((5 : ℝ) / 6 + ε)

def MaxCondition_11 : Prop :=
  ∀ K C : ℕ → ℕ, NumberFieldFinrankCondition_22 K → CoprimeNaturalRadicalCondition C → PrimeConditionCardCondition (allDegreesFormRange (maxInProof_21 K C))

def QualitativeNaturalAbcCondition_24 : Prop := QualitativeNaturalAbc → MvPolynomialCardCondition_19 → NumberFieldFinrankCondition_8

def PrimeConditionMaxNumCondition (C : ℕ → ℕ) : Prop :=
  ∀ n : ℕ, ∀ X Z : ℝ, 1 ≤ X → 1 ≤ Z → ∀ S : Finset (ℤ × ℤ),
    (∀ q ∈ S, PrimeCondition q.1 q.2 ∧ negCubicDiscr q.1 q.2 ≠ 0 ∧
      (natAbsPrimeFactors_2 q.1 q.2 : ℝ) ≤ X ∧ Z ≤ (maxNumInProof_2 q.1 q.2 : ℝ)) →
    (S.card : ℝ) ≤ C n * X ^ (1 + 1 / ((n : ℝ) + 1)) * Z ^ (-(1 : ℝ) / 6)

def PrimeConditionMaxNumCondition_2 : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, ∀ X Z : ℝ, 1 ≤ X → 1 ≤ Z → ∀ S : Finset (ℤ × ℤ),
    (∀ q ∈ S, PrimeCondition q.1 q.2 ∧ negCubicDiscr q.1 q.2 ≠ 0 ∧
      (natAbsPrimeFactors_2 q.1 q.2 : ℝ) ≤ X ∧ Z ≤ (maxNumInProof_2 q.1 q.2 : ℝ)) →
    (S.card : ℝ) ≤ C * X ^ (1 + ε) * Z ^ (-(1 : ℝ) / 6)

def MaxCondition_35 : Prop :=
  ∀ K C : ℕ → ℕ, NumberFieldFinrankCondition_22 K → CoprimeNaturalRadicalCondition C →
    PrimeConditionMaxNumCondition (corollariesInProof_78 (maxInProof_21 K C) (allDegreesFormRange (maxInProof_21 K C)))

def QualitativeNaturalAbcCondition_33 : Prop := QualitativeNaturalAbc → MvPolynomialCardCondition_19 → PrimeConditionMaxNumCondition_2

def PrimeConditionCardCondition_3 (C : ℕ → ℕ) : Prop :=
  ∀ σ : ℤ, (σ = 1 ∨ σ = -1) → ∀ n : ℕ, ∀ X : ℝ, 1 ≤ X → ∃ S : Finset (ℤ × ℤ),
    (∀ q : ℤ × ℤ, q ∈ S ↔ PrimeCondition q.1 q.2 ∧ 0 < σ * negCubicDiscr q.1 q.2 ∧
      ((σ * negCubicDiscr q.1 q.2 : ℤ) : ℝ) ≤ X) ∧
    |(S.card : ℝ) - volumeToReal σ / corollariesInProof_44 * X ^ ((5 : ℝ) / 6)| ≤
      C n * X ^ ((2 : ℝ) / 3 + 1 / ((n : ℝ) + 1))

def PrimeConditionCardCondition_6 : Prop :=
  ∀ σ : ℤ, (σ = 1 ∨ σ = -1) → ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, ∀ X : ℝ, 1 ≤ X →
    ∃ S : Finset (ℤ × ℤ),
      (∀ q : ℤ × ℤ, q ∈ S ↔ PrimeCondition q.1 q.2 ∧ 0 < σ * negCubicDiscr q.1 q.2 ∧
        ((σ * negCubicDiscr q.1 q.2 : ℤ) : ℝ) ≤ X) ∧
      |(S.card : ℝ) - volumeToReal σ / corollariesInProof_44 * X ^ ((5 : ℝ) / 6)| ≤ C * X ^ ((2 : ℝ) / 3 + ε)

def MaxCondition_34 : Prop :=
  ∀ K C : ℕ → ℕ, NumberFieldFinrankCondition_22 K → CoprimeNaturalRadicalCondition C → PrimeConditionCardCondition_3 (corollariesInProof_56 (maxInProof_21 K C))

def QualitativeNaturalAbcCondition_18 : Prop := QualitativeNaturalAbc → MvPolynomialCardCondition_19 → PrimeConditionCardCondition_6

end Corollaries.ConductorCountBounds
