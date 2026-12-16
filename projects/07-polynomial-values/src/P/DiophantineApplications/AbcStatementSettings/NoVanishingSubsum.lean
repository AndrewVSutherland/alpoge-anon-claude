module
public import P.DiophantineApplications.AbcStatementSettings.Pair
public import P.DiophantineApplications.AbcStatementSettings.QualitativeNaturalAbcPrimeCondition

@[expose] public section

namespace Corollaries

open AbcStatement MvPolynomial

def NoVanishingSubsum {n : ℕ} (a : Fin n → ℤ) : Prop :=
  ∀ s : Finset (Fin n), s.Nonempty → s ≠ Finset.univ → ∑ i ∈ s, a i ≠ 0

def UnivGcdCondition_3 (n : ℕ) (κ C : ℝ) : Prop :=
  ∀ a : Fin n → ℤ, ∑ i, a i = 0 → Finset.univ.gcd a = 1 → NoVanishingSubsum a →
    ∀ i, |(a i : ℝ)| ≤ C * (naturalRadical (∏ j, a j).natAbs : ℝ) ^ κ

def CorollariesCondition_249 : Prop := ∀ n : ℕ, 3 ≤ n → ∃ κ C : ℝ, UnivGcdCondition_3 n κ C

def UnivCondition_9 : Prop :=
  ∀ r s : ℕ, ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → ∀ (x : Fin r → ℕ) (y : Fin s → ℕ),
    (∀ i, 0 < x i) → (∀ j, 0 < y j) → ∑ i, x i ^ N = ∑ j, y j ^ N →
      Finset.univ.val.map x = Finset.univ.val.map y

def MvPolynomialInjectiveCondition_2 : Prop :=
  ∃ f : MvPolynomial (Fin 2) ℚ, Function.Injective fun p : ℚ × ℚ => eval ![p.1, p.2] f

def OddInjectiveCondition : Prop :=
  ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → Odd N → Function.Injective fun p : ℚ × ℚ => p.1 ^ N + 3 * p.2 ^ N

def UnivGcdCondition_18 : Prop :=
  ∀ N : ℕ, 13 ≤ N → {v : Fin 4 → ℤ | v 0 ^ N + v 1 ^ N = v 2 ^ N + v 3 ^ N ∧
    Finset.univ.gcd v = 1 ∧ NoVanishingSubsum ![v 0 ^ N, v 1 ^ N, -v 2 ^ N, -v 3 ^ N]}.Finite

def MvPolynomialIsHomogeneousCondition_97 : Prop :=
  ∀ n : ℕ, 3 ≤ n → ∀ e : ℝ, 0 < e → ∃ (G : MvPolynomial (Fin n) ℤ) (k : ℕ),
    G.IsHomogeneous k ∧ ¬ (∑ i, X i) ∣ G ∧
    {u : Fin n → ℤ | ∑ i, u i = 0 ∧ Finset.univ.gcd u = 1 ∧ (∀ i, u i ≠ 0) ∧
      (∃ p : Fin n → ℕ, (∀ i, 1 ≤ p i) ∧ ∑ i, (1 : ℝ) / p i ≤ 1 - e ∧
        ∀ i, ArithmeticAbelianHeightsCondition_11 (p i) (u i).natAbs) ∧ eval u G ≠ 0}.Finite

def CorollariesCondition_634 : Prop := ∃ κ C : ℝ, κ < 13 / 4 ∧ UnivGcdCondition_3 4 κ C

def PairConditionCondition_3 : Prop := PairCondition_2 → CorollariesCondition_249

def UnivConditionCondition_3 : Prop := CorollariesCondition_249 → UnivCondition_9

def CorollariesCondition_639 : Prop := CorollariesCondition_249 → MvPolynomialInjectiveCondition_2

def CorollariesCondition_648 : Prop := CorollariesCondition_634 → UnivGcdCondition_18

def CorollariesCondition_630 : Prop := MvPolynomialIsHomogeneousCondition_15 → MvPolynomialIsHomogeneousCondition_97

def CorollariesCondition_603 : Prop :=
  ∀ (n : ℕ) (κ κ' C : ℝ), κ ≤ κ' → 0 ≤ C → UnivGcdCondition_3 n κ C → UnivGcdCondition_3 n κ' C

def UnivGcdCondition_26 : Prop :=
  ∀ (n N : ℕ) (c x : Fin n → ℤ), (∀ i, c i ≠ 0) → Finset.univ.gcd x = 1 →
    Finset.univ.gcd (fun i => c i * x i ^ N) ∣ ∏ i, c i

def UnivGcdCondition_19 (n : ℕ) (κ C : ℝ) : Prop :=
  ∀ (c x : Fin n → ℤ) (N : ℕ), (∀ i, c i ≠ 0) → ∑ i, c i * x i ^ N = 0 →
    Finset.univ.gcd x = 1 → NoVanishingSubsum (fun i => c i * x i ^ N) →
    ∀ H : ℝ, (∀ j, |(x j : ℝ)| ≤ H) →
      ∀ i, |(x i : ℝ)| ^ N ≤ |((∏ j, c j : ℤ) : ℝ)| * C * (|((∏ j, c j : ℤ) : ℝ)| * H ^ n) ^ κ

def CorollariesCondition_591 : Prop :=
  ∀ (n : ℕ) (κ C : ℝ), 0 ≤ κ → UnivGcdCondition_26 → UnivGcdCondition_3 n κ C → UnivGcdCondition_19 n κ C

def UnivGcdCondition_23 (n : ℕ) (κ : ℝ) : Prop :=
  ∀ c : Fin n → ℤ, (∀ i, c i ≠ 0) → ∀ N : ℕ, (n : ℝ) * κ < N →
    {x : Fin n → ℤ | ∑ i, c i * x i ^ N = 0 ∧ Finset.univ.gcd x = 1 ∧
      NoVanishingSubsum (fun i => c i * x i ^ N)}.Finite

def CorollariesCondition_504 : Prop :=
  ∀ (n : ℕ) (κ C : ℝ), 0 ≤ κ → UnivGcdCondition_19 n κ C → UnivGcdCondition_23 n κ

def PairwiseDisjointBiUnionCondition : Prop :=
  ∀ (n : ℕ) (a : Fin n → ℤ), (∀ i, a i ≠ 0) → ∑ i, a i = 0 →
    ∃ B : Finset (Finset (Fin n)), (B : Set (Finset (Fin n))).PairwiseDisjoint id ∧
      B.biUnion id = Finset.univ ∧ ∀ b ∈ B, b.Nonempty ∧ ∑ i ∈ b, a i = 0 ∧
        ∀ s ⊆ b, s.Nonempty → s ≠ b → ∑ i ∈ s, a i ≠ 0

def UnivConditionCondition_5 : Prop :=
  ∀ (n : ℕ) (a : Fin n → ℤ), 0 < n → (∀ i, a i = 1 ∨ a i = -1) → ∑ i, a i = 0 →
    NoVanishingSubsum a → n = 2

def CorollariesCondition_562 : Prop :=
  CorollariesCondition_591 → UnivGcdCondition_26 → CorollariesCondition_603 → PairwiseDisjointBiUnionCondition → UnivConditionCondition_5 →
    UnivConditionCondition_3

def CorollariesCondition_623 : Prop :=
  CorollariesCondition_591 → UnivGcdCondition_26 → CorollariesCondition_603 → CorollariesCondition_504 → CorollariesCondition_648

def CorollariesCondition_499 : Prop := ∀ N : ℕ, 2 ≤ N → ∀ q : ℚ, q ^ N ≠ 3 ∧ q ^ N ≠ -3

def CorollariesCondition_576 : Prop :=
  CorollariesCondition_591 → UnivGcdCondition_26 → CorollariesCondition_603 → PairwiseDisjointBiUnionCondition → CorollariesCondition_499 →
    CorollariesCondition_249 → OddInjectiveCondition

def CorollariesCondition_580 : Prop := OddInjectiveCondition → MvPolynomialInjectiveCondition_2

def NaturalRadicalCondition_10 : Prop :=
  ∀ k m : ℕ, 1 ≤ k → ArithmeticAbelianHeightsCondition_11 k m → (naturalRadical m : ℝ) ≤ (m : ℝ) ^ ((1 : ℝ) / k)

def NaturalRadicalNatAbsCondition : Prop :=
  ∀ (n : ℕ) (u : Fin n → ℤ), naturalRadical (∏ i, u i).natAbs ≤ ∏ i, naturalRadical (u i).natAbs

def CorollariesCondition_611 : Prop :=
  NaturalRadicalCondition_10 → NaturalRadicalNatAbsCondition → CorollariesCondition_630

end Corollaries
