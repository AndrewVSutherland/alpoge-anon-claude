module
public import P.ExplicitAbcCorollaries.PowerFreeValueCounts.IocConditionCondition

@[expose] public section

namespace Arithmetic.IntegerAbcCorollaries

open AbcStatement Corollaries Filter Topology

def TendstoRangeCountCondition_2 : Prop := ∀ A : ℝ, 0 < A → ∃ L : ℝ, Tendsto (squarefreeGapMoment A) atTop (𝓝 L)

noncomputable def sInfSquarefree (m : ℕ) : ℕ := sInf {g : ℕ | 1 ≤ g ∧ Squarefree (m + g)}

def SquarefreeCondition_2 : Prop :=
  ∀ m g : ℕ, 1 ≤ g →
    (sInfSquarefree m = g ↔ Squarefree (m + g) ∧ ∀ i : ℕ, 1 ≤ i → i < g → ¬ Squarefree (m + i))

def RangeCountIccCondition : Prop :=
  ∀ (A : ℝ) (N : ℕ),
    squarefreeGapMoment A N = (∑ m ∈ Finset.Icc 1 N with Squarefree m, (sInfSquarefree m : ℝ) ^ A) / N

def SquarefreePrimeCondition : Prop :=
  ∀ y t : ℕ, 1 ≤ t → (∀ i : ℕ, 1 ≤ i → i ≤ t → ¬ Squarefree (y + i)) →
    (t : ℝ) ≤ 7 * ({i : ℕ | 1 ≤ i ∧ i ≤ t ∧ ∃ p : ℕ, p.Prime ∧ t < 10 * p ∧ p ^ 2 ∣ y + i}.ncard : ℝ)

def SquarefreeNaturalRadicalCondition : Prop :=
  ∀ M q : ℕ, 0 < M → Squarefree q → q ^ 2 ∣ M → q * naturalRadical M ≤ M

def SquarefreeCondition_3 : Prop :=
  ∀ m t : ℕ, 1 ≤ m → (∀ i : ℕ, 1 ≤ i → i ≤ t → ¬ Squarefree (m + i)) → t < m

def CardFilterCondition_2 : Prop :=
  ∀ (J t : ℕ) (S : Finset ℕ), 1 ≤ J → J ^ 2 ≤ t → (∀ i ∈ S, 1 ≤ i ∧ i ≤ t) → (t : ℝ) ≤ 7 * S.card →
    ∃ b : ℕ, b + J ≤ t ∧ (J : ℝ) / 7 - 1 ≤ ((S.filter (fun i => b < i ∧ i ≤ b + J)).card : ℝ)

def CardCondition_38 : Prop :=
  ∀ (s : Finset ℕ) (k : ℕ), 4 * k ≤ s.card → (∀ p ∈ s, 1 ≤ p) →
    ∃ u ⊆ s, u.card = k ∧ (∏ p ∈ u, p) ^ 4 ≤ ∏ p ∈ s, p

def SquarefreePrimeCondition_3 : Prop :=
  ∀ k : ℕ, 1 ≤ k → ∃ x₀ t₀ : ℕ, ∀ x t m : ℕ, x₀ ≤ x → t₀ ≤ t → x ≤ m → m ≤ 2 * x →
    (∀ i : ℕ, 1 ≤ i → i ≤ t → ¬ Squarefree (m + i)) →
      ∃ (n : ℕ) (a p : Fin k → ℕ), m < n ∧ n ≤ m + t ∧ (∀ j, a j < 60 * k) ∧
        (∀ j, (p j).Prime) ∧ Function.Injective p ∧ (∀ j, t < 10 * p j) ∧
        ∏ j, p j ^ 2 ≤ x ∧ ∀ j, p j ^ 2 ∣ n + a j

def CardConditionCondition_29 : Prop :=
  SquarefreePrimeCondition → SquarefreeNaturalRadicalCondition → NaturalRadicalIocCondition_2 → CardFilterCondition_2 →
    CardCondition_38 → SquarefreePrimeCondition_3

def PrimeInjectiveCondition_3 : Prop :=
  ∀ (k : ℕ) (p a : Fin k → ℕ) (x L : ℕ), (∀ i, (p i).Prime) → Function.Injective p →
    ({n : ℕ | x ≤ n ∧ n ≤ x + L ∧ ∀ i, p i ^ 2 ∣ n + a i}.ncard : ℝ) ≤
      (L + 1) / ((∏ i, p i ^ 2 : ℕ) : ℝ) + 1

def ArithmeticCondition_93 : Prop :=
  ∀ y : ℝ, 1 ≤ y → ∀ T : Finset ℕ, (∀ m ∈ T, y < m) → ∑ m ∈ T, 1 / (m : ℝ) ^ 2 ≤ 2 / y

def SquarefreeNcardCondition_5 : Prop :=
  ∀ k : ℕ, 1 ≤ k → ∃ C : ℝ, ∃ x₀ : ℕ, ∀ x t : ℕ, x₀ ≤ x → 1 ≤ t →
    ({m : ℕ | x ≤ m ∧ m ≤ 2 * x ∧ Squarefree m ∧ ∀ i : ℕ, 1 ≤ i → i ≤ t → ¬ Squarefree (m + i)}.ncard : ℝ) ≤
      C * x / (t : ℝ) ^ k

def SquarefreeConditionCondition_3 : Prop :=
  SquarefreePrimeCondition_3 → SquarefreeCondition_3 → PrimeInjectiveCondition_3 → ArithmeticCondition_93 → SquarefreeNcardCondition_5

def SquarefreeNcardCondition_4 : Prop :=
  ∀ k : ℕ, 1 ≤ k → ∃ C : ℝ, ∃ x₀ : ℕ, 1 ≤ x₀ ∧ ∀ N t : ℕ, 1 ≤ t →
    ({m : ℕ | x₀ ≤ m ∧ m ≤ N ∧ Squarefree m ∧ ∀ i : ℕ, 1 ≤ i → i ≤ t → ¬ Squarefree (m + i)}.ncard : ℝ) ≤
      C * N / (t : ℝ) ^ k

def ArithmeticCondition_284 : Prop := SquarefreeNcardCondition_5 → SquarefreeNcardCondition_4

def TendstoNcardCondition : Prop :=
  ∀ (P : ℕ → Prop) (q : ℕ), 0 < q → (∀ m, P (m + q) ↔ P m) →
    Tendsto (fun N : ℕ => ({m : ℕ | 1 ≤ m ∧ m ≤ N ∧ P m}.ncard : ℝ) / N) atTop
      (𝓝 (({m : ℕ | m < q ∧ P m}.ncard : ℝ) / q))

def TendstoNcardCondition_2 : Prop :=
  ∀ P : ℕ → Prop, (∀ η : ℝ, 0 < η → ∃ (Q : ℕ → Prop) (δ : ℝ),
      Tendsto (fun N : ℕ => ({m : ℕ | 1 ≤ m ∧ m ≤ N ∧ Q m}.ncard : ℝ) / N) atTop (𝓝 δ) ∧
      ∃ N₁ : ℕ, ∀ N : ℕ, N₁ ≤ N → ({m : ℕ | 1 ≤ m ∧ m ≤ N ∧ ¬ (P m ↔ Q m)}.ncard : ℝ) ≤ η * N) →
    ∃ L : ℝ, Tendsto (fun N : ℕ => ({m : ℕ | 1 ≤ m ∧ m ≤ N ∧ P m}.ncard : ℝ) / N) atTop (𝓝 L)

def PrimeNcardCondition : Prop :=
  ∀ z g N : ℕ, 1 ≤ z →
    ({m : ℕ | 1 ≤ m ∧ m ≤ N ∧ ∃ i ≤ g, ∃ p : ℕ, p.Prime ∧ z < p ∧ p ^ 2 ∣ m + i}.ncard : ℝ) ≤
      (g + 1) * ((N : ℝ) / z + Real.sqrt (N + g))

def TendstoSquarefreeCondition : Prop :=
  ∀ g : ℕ, 1 ≤ g → ∃ δ : ℝ,
    Tendsto (fun N : ℕ => ({m : ℕ | 1 ≤ m ∧ m ≤ N ∧ Squarefree m ∧ sInfSquarefree m = g}.ncard : ℝ) / N) atTop (𝓝 δ)

def SquarefreeConditionCondition_4 : Prop :=
  SquarefreeCondition_2 → TendstoNcardCondition → TendstoNcardCondition_2 → PrimeNcardCondition → TendstoSquarefreeCondition

def SquarefreeConditionCondition_8 : Prop :=
  RangeCountIccCondition → SquarefreeCondition_2 → SquarefreeNcardCondition_4 → TendstoSquarefreeCondition → TendstoRangeCountCondition_2

end Arithmetic.IntegerAbcCorollaries
