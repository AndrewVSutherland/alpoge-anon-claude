module
public import P.SzpiroConjecture.DiscriminantVolumes.QualitativeNaturalAbcCondition

@[expose] public section

namespace Corollaries.ConductorCountBounds

open AbcStatement MeasureTheory

def VolumeToRealCondition : Prop :=
  ∀ σ : ℤ, (σ = 1 ∨ σ = -1) →
    volume (corollariesInProof_28 σ 1) ≠ ⊤ ∧ 0 < volumeToReal σ ∧ volumeToReal σ ≤ 1 ∧
    ∀ X : ℝ, 0 < X → (volume (corollariesInProof_28 σ X)).toReal = volumeToReal σ * X ^ ((5 : ℝ) / 6)

def VolumeENNRealCondition : Prop :=
  ∀ σ : ℤ, (σ = 1 ∨ σ = -1) → ∀ X Z : ℝ, 0 < X → X ≤ Z →
    volume {p : ℝ × ℝ | p ∈ corollariesInProof_28 σ X ∧ Z < |p.1| ^ 3} ≤
      ENNReal.ofReal (X * Z ^ (-(1 : ℝ) / 6))

def NcardCondition_3 : Prop :=
  ∀ σ : ℤ, (σ = 1 ∨ σ = -1) → ∀ X : ℝ, 0 ≤ X → ∀ A : ℤ,
    {B : ℤ | 0 < σ * negCubicDiscr A B ∧ ((σ * negCubicDiscr A B : ℤ) : ℝ) ≤ X}.Finite ∧
    |(({B : ℤ | 0 < σ * negCubicDiscr A B ∧ ((σ * negCubicDiscr A B : ℤ) : ℝ) ≤ X}.ncard : ℕ) : ℝ) -
      volumeToReal_2 σ X A| ≤ 2

def IccVolumeCondition : Prop :=
  ∀ σ : ℤ, (σ = 1 ∨ σ = -1) → ∀ X Z : ℝ, 1 ≤ X → 1 ≤ Z →
    |∑ A ∈ Finset.Icc (-(⌊Z ^ ((1 : ℝ) / 3)⌋₊ : ℤ)) (⌊Z ^ ((1 : ℝ) / 3)⌋₊ : ℤ),
        volumeToReal_2 σ X A - (volume (corollariesInProof_72 σ X Z)).toReal| ≤ 4 * X ^ ((1 : ℝ) / 2)

def CorollariesCondition_30 : Prop := ∀ (σ : ℤ) (X Z : ℝ), (corollariesInProof_20 σ X Z).Finite

def NcardVolumeCondition : Prop :=
  ∀ σ : ℤ, (σ = 1 ∨ σ = -1) → ∀ X Z : ℝ, 1 ≤ X → 1 ≤ Z →
    |(((corollariesInProof_20 σ X Z).ncard : ℕ) : ℝ) - (volume (corollariesInProof_72 σ X Z)).toReal| ≤
      8 * (Z ^ ((1 : ℝ) / 3) + X ^ ((1 : ℝ) / 2))

def NcardConditionCondition_5 : Prop := NcardCondition_3 → IccVolumeCondition → CorollariesCondition_30 → NcardVolumeCondition

def PrimeConditionNcardCondition_2 : Prop :=
  ∀ σ : ℤ, (σ = 1 ∨ σ = -1) → ∀ X Z : ℝ, 0 ≤ Z → ∀ M : ℕ, X < ((M : ℝ) + 1) ^ 12 →
    (({q : ℤ × ℤ | q ∈ corollariesInProof_20 σ X Z ∧ PrimeCondition q.1 q.2}.ncard : ℕ) : ℤ) =
      ∑ d ∈ Finset.Icc 1 M, ArithmeticFunction.moebius d *
        (((corollariesInProof_20 σ (X / (d : ℝ) ^ 12) (Z / (d : ℝ) ^ 12)).ncard : ℕ) : ℤ)

def IccArithmeticFunctionCondition_3 : Prop :=
  ∀ M : ℕ, 1 ≤ M →
    |∑ d ∈ Finset.Icc 1 M, (ArithmeticFunction.moebius d : ℝ) / (d : ℝ) ^ 10 - 1 / corollariesInProof_44| ≤
      1 / (M : ℝ) ^ 9

def PrimeConditionNcardCondition_3 : Prop :=
  ∀ σ : ℤ, (σ = 1 ∨ σ = -1) → ∀ X : ℝ, 1 ≤ X →
    |(({q : ℤ × ℤ | q ∈ corollariesInProof_20 σ X (X ^ 2) ∧ PrimeCondition q.1 q.2}.ncard : ℕ) : ℝ) -
        volumeToReal σ / corollariesInProof_44 * X ^ ((5 : ℝ) / 6)| ≤
      (512 * volumeToReal σ + 20) * X ^ ((2 : ℝ) / 3)

def CorollariesCondition_157 : Prop :=
  VolumeToRealCondition → VolumeENNRealCondition → NcardVolumeCondition → CorollariesCondition_30 → PrimeConditionNcardCondition_2 →
    IccArithmeticFunctionCondition_3 → PrimeConditionNcardCondition_3

def PrimeConditionCardCondition_7 (C : ℕ → ℕ) : Prop :=
  ∀ σ : ℤ, (σ = 1 ∨ σ = -1) → ∀ n : ℕ, ∀ X : ℝ, 1 ≤ X → ∀ S : Finset (ℤ × ℤ),
    (∀ q ∈ S, PrimeCondition q.1 q.2 ∧ 0 < σ * negCubicDiscr q.1 q.2 ∧
      ((σ * negCubicDiscr q.1 q.2 : ℤ) : ℝ) ≤ X ∧ X ^ 2 < ((|q.1| ^ 3 : ℤ) : ℝ)) →
    (S.card : ℝ) ≤ C n * X ^ ((2 : ℝ) / 3 + 1 / ((n : ℝ) + 1))

def CardConditionCondition_30 : Prop := ∀ C : ℕ → ℕ, CardCondition_20 C → PrimeConditionCardCondition_7 C

def CorollariesCondition_124 : Prop :=
  ∀ C : ℕ → ℕ, PrimeConditionNcardCondition_3 → VolumeToRealCondition → CorollariesCondition_30 → PrimeConditionCardCondition_7 C →
    PrimeConditionCardCondition_3 (corollariesInProof_56 C)

end Corollaries.ConductorCountBounds
