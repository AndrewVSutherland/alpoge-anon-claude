module
public import P.SzpiroConjecture.ConductorCounting.PrimeConditionConductorCondition

@[expose] public section

namespace Corollaries.ConductorCount

open Corollaries.ConductorCountBounds MeasureTheory

def ZMODNcardCondition : Prop :=
  ∀ σ : ℤ, (σ = 1 ∨ σ = -1) → ∀ V : ℝ, 0 ≤ V → ∀ m : ℕ, 1 ≤ m → ∀ A b : ℤ,
    |(({B : ℤ | B ≡ b [ZMOD m] ∧ 0 < σ * negCubicDiscr A B ∧
        ((σ * negCubicDiscr A B : ℤ) : ℝ) ≤ V}.ncard : ℕ) : ℝ) - volumeToReal_2 σ V A / m| ≤ 2

def MonotoneOnIicCondition : Prop :=
  ∀ σ : ℤ, (σ = 1 ∨ σ = -1) → ∀ V : ℝ, 0 ≤ V →
    (∀ a : ℝ, 0 ≤ volumeToReal_2 σ V a ∧ volumeToReal_2 σ V a ≤ V ^ ((1 : ℝ) / 2)) ∧
    ∃ c : ℝ, MonotoneOn (volumeToReal_2 σ V) (Set.Iic c) ∧ AntitoneOn (volumeToReal_2 σ V) (Set.Ici c)

def MonotoneOnIicCondition_2 : Prop :=
  ∀ (g : ℝ → ℝ) (M c : ℝ), (∀ x, 0 ≤ g x ∧ g x ≤ M) → MonotoneOn g (Set.Iic c) →
    AntitoneOn g (Set.Ici c) → ∀ m : ℕ, 1 ≤ m → ∀ a l r : ℤ,
      |∑ A ∈ Finset.Icc l r with A ≡ a [ZMOD m], g A - (∑ A ∈ Finset.Icc l r, g A) / m| ≤ 4 * M

def ZMODNcardCondition_2 : Prop :=
  ∀ σ : ℤ, (σ = 1 ∨ σ = -1) → ∀ V Z : ℝ, 1 ≤ V → V ≤ Z → ∀ m : ℕ, 1 ≤ m → ∀ a b : ℤ,
    |(({q : ℤ × ℤ | q ∈ corollariesInProof_20 σ V Z ∧ q.1 ≡ a [ZMOD m] ∧ q.2 ≡ b [ZMOD m]}.ncard : ℕ) :
        ℝ) - volumeToReal σ * V ^ ((5 : ℝ) / 6) / (m : ℝ) ^ 2| ≤
      8 * (Z ^ ((1 : ℝ) / 3) + V ^ ((1 : ℝ) / 2) + V * Z ^ (-(1 : ℝ) / 6))

def ZMODNcardConditionCondition : Prop :=
  ZMODNcardCondition → MonotoneOnIicCondition → MonotoneOnIicCondition_2 → IccVolumeCondition → VolumeToRealCondition → VolumeENNRealCondition →
    CorollariesCondition_30 → ZMODNcardCondition_2

def CardNcardCondition : Prop :=
  ∀ V Z : ℝ, 0 < V → V ≤ Z → 1 ≤ Z → ∀ m : ℕ, 1 ≤ m → ∀ a b : ℤ, ∀ S : Finset (ℤ × ℤ),
    (∀ q : ℤ × ℤ, q ∈ S ↔ negCubicDiscr q.1 q.2 ≠ 0 ∧ ((|negCubicDiscr q.1 q.2| : ℤ) : ℝ) ≤ V ∧
      ((|q.1| ^ 3 : ℤ) : ℝ) ≤ Z ∧ q.1 ≡ a [ZMOD m] ∧ q.2 ≡ b [ZMOD m]) →
    |(S.card : ℝ) - corollariesConductorCount_4 * V ^ ((5 : ℝ) / 6) / (m : ℝ) ^ 2| ≤
      16 * (Z ^ ((1 : ℝ) / 3) + V ^ ((1 : ℝ) / 2) + V * Z ^ (-(1 : ℝ) / 6))

def LiftPrimeCondition : Prop := ZMODNcardCondition_2 → VolumeToRealCondition → CardNcardCondition

def IccArithmeticFunctionCondition : Prop :=
  ∀ (m k l : ℕ) (φ : ℤ → ℤ → ℝ), ZMODCondition_4 m φ →
    ∑ a ∈ Finset.range (m * k), ∑ b ∈ Finset.range (m * l), φ a b =
      k * l * ∑ a ∈ Finset.range m, ∑ b ∈ Finset.range m, φ a b

def CoprimeCondition_7 : Prop :=
  ∀ (m n : ℕ) (φ ψ : ℤ → ℤ → ℝ), 1 ≤ m → 1 ≤ n → m.Coprime n → ZMODCondition_4 m φ →
    ZMODCondition_4 n ψ →
    rangeInProof_10 (m * n) (fun A B => φ A B * ψ A B) = rangeInProof_10 m φ * rangeInProof_10 n ψ

def PrimeCondition_23 : Prop :=
  ∀ p : ℕ, p.Prime → 5 ≤ p → ∀ n M : ℕ, 1 ≤ n → n ≤ M →
    rangeInProof_10 (p ^ M) (fun A B => corollariesConductorCount (CorollariesCondition_26 p n A B)) =
      (1 - 1 / (p : ℝ)) / (p : ℝ) ^ n

def PrimeConditionCondition_32 : Prop := IccArithmeticFunctionCondition → PrimeCondition_23

def RangeCondition_6 : Prop :=
  ∀ p : ℕ, 1 ≤ p → ∀ i j M : ℕ, i ≤ M → j ≤ M →
    rangeInProof_10 (p ^ M) (fun A B => corollariesConductorCount (CorollariesConductorCountCondition_2 p i j A B)) = 1 / (p : ℝ) ^ (i + j)

def PrimeCondition_24 : Prop :=
  ∀ p : ℕ, p.Prime → 5 ≤ p → ∀ n M : ℕ, 1 ≤ n → n + 6 ≤ M →
    rangeInProof_10 (p ^ M) (fun A B => corollariesConductorCount (CorollariesCondition_35 p n A B)) =
      (1 - 1 / (p : ℝ)) / (p : ℝ) ^ (n + 5)

def PrimeConditionCondition_36 : Prop := IccArithmeticFunctionCondition → PrimeCondition_23 → PrimeCondition_24

def RangeCorollariesCondition : Prop :=
  ∀ p : ℕ, (p = 2 ∨ p = 3) → ∀ k M : ℕ, k ≤ M →
    rangeInProof_10 (p ^ M)
        (fun A B => corollariesConductorCount (CorollariesConductorCountCondition p A B ∧ (p : ℤ) ^ k ∣ negCubicDiscr A B)) ≤
      (p : ℝ) ^ 12 / (p : ℝ) ^ k

def CommSemiringDivisorsCondition : Prop :=
  ∀ (R : Type) [CommSemiring R] (g : ℕ → ℕ → R), (∀ p, g p 0 = 1) → ∀ M : ℕ, M ≠ 0 →
    ∑ n ∈ M.divisors, n.factorization.prod g =
      ∏ p ∈ M.primeFactors, ∑ e ∈ Finset.range (M.factorization p + 1), g p e

end Corollaries.ConductorCount
