module
public import P.EffectiveHeightBounds.FormHeights.ComputableConditionCondition2
public import P.EffectiveHeightBounds.FormHeights.NumberFieldLinearIndependent

@[expose] public section

noncomputable section
namespace Arithmetic.Roth.Subspace
open NumberField

def NumberFieldFinrankCondition_163 (A : ℕ → ℕ → ℕ → ℕ) : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (d : ℕ), Module.finrank ℚ K = d →
    ∀ (m : ℕ) (c β : Fin m → K) (k : ℤ), (∀ l, β l ≠ 0) → c ≠ 0 → ∑ l, c l * β l ^ k = 0 →
      ∃ i j, i ≠ j ∧ c i ≠ 0 ∧ c j ≠ 0 ∧
        |(k : ℝ)| * formHeight ![β i / β j] ≤
          2 * ((m : ℝ) ^ 2 + 2) * ∑ l, (formHeight ![c l] + formHeight ![β l]) +
            rangeSup A m d * (1 + Real.log |(discr K : ℝ)|)

def NumberFieldFinrankCondition_65 (algebraMapInProof : ℕ → ℕ) : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (d : ℕ), Module.finrank ℚ K = d → ∀ γ : K, γ ≠ 0 →
    (∀ m : ℕ, 0 < m → γ ^ m ≠ 1) → 1 ≤ (algebraMapInProof d : ℝ) * formHeight ![γ]

def NumberFieldPolynomialCondition_18 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (e : ℕ) (P : Polynomial K), P.natDegree ≤ e → ∀ k : ℤ,
    formHeight ![P.eval (k : K)] ≤ formHeight (fun j : Fin (e + 1) => P.coeff j) +
      e * Real.log (|(k : ℝ)| + 1) + Real.log ((e : ℝ) + 1)

def NumberFieldFormHeightCondition_5 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (n : ℕ) (α : Fin n → K) (l : Fin n), formHeight ![α l] ≤ formHeight α

def LogCondition_30 : Prop :=
  ∀ u a b : ℝ, 0 ≤ u → 0 ≤ b → u ≤ a + b * Real.log (u + 1) → u ≤ 2 * a + b ^ 2

def algebraMapInProof_16 (A : ℕ → ℕ → ℕ → ℕ) (algebraMapInProof : ℕ → ℕ) (n e d : ℕ) : ℕ :=
  2 * algebraMapInProof d * (2 * (n ^ 2 + 2) * (n + 1 + n * e) + rangeSup A n d) + (algebraMapInProof d * (2 * (n ^ 2 + 2) * n * e)) ^ 2

end Arithmetic.Roth.Subspace
