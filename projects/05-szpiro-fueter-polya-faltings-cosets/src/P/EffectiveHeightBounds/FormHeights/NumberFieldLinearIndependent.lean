module
public import P.EffectiveHeightBounds.FormHeights.ComputableComputableCondition2

@[expose] public section

noncomputable section
namespace Arithmetic.Roth.Subspace
open NumberField

def NumberFieldExpCondition_8 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (σ : F →+* ℂ) (β : F), β ≠ 0 →
    Real.exp (-((Module.finrank ℚ F : ℝ) * formHeight ![β])) ≤ ‖σ β‖

def NumberFieldFormHeightCondition_8 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (n : ℕ) (α : Fin n → F) (x : Fin n → ℤ), x ≠ 0 →
    formHeight ![∑ i, α i * (x i : F)] ≤ formHeight α + Real.log (n * arithmeticRoth_4 x)

def NumberFieldFormHeightCondition_9 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (m : ℕ) (α : Fin (m + 1) → F) (y x : Fin (m + 1) → ℤ),
    y ≠ 0 → y ⬝ᵥ x = 0 → ∃ (α' : Fin m → F) (x' : Fin m → ℤ),
      ∑ i, α' i * (x' i : F) = ∑ i, α i * (x i : F) ∧ arithmeticRoth_4 x' ≤ arithmeticRoth_4 x ∧
        formHeight α' ≤ formHeight α + Real.log (2 * arithmeticRoth_4 y)

def consSingle_2 {F : Type} [Field F] {n : ℕ} (α : Fin n → F) : Fin (n + 1) → Fin n → F :=
  Fin.cons α fun j => Pi.single j 1

def succInProof_6 {n : ℕ} (i₀ : Fin n) : Fin n → Fin (n + 1) := fun i => if i = i₀ then 0 else i.succ

def NumberFieldLinearIndependent_6 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (n : ℕ) (α : Fin n → F) (i₀ : Fin n), α i₀ ≠ 0 →
    LinearIndependent F (fun i => consSingle_2 α (succInProof_6 i₀ i)) ∧ listHeightLog_2 (consSingle_2 α) = formHeightLog α ∧
      ∀ (σ : F →+* ℂ) (x : Fin n → ℤ),
        ∏ i : Fin n, ‖∑ j : Fin n, σ (consSingle_2 α (succInProof_6 i₀ i) j) * (x j : ℂ)‖ ≤
          ‖∑ j, σ (α j) * (x j : ℂ)‖ * arithmeticRoth_4 x ^ (n - 1)

def NumberFieldFormHeightCondition : Prop :=
  (∀ (F : Type) [Field F] [NumberField F] (n : ℕ) (α : Fin n → F), 0 ≤ formHeight α ∧ 1 + formHeight α ≤ formHeightLog α) ∧
    ∀ (n : ℕ) (x : Fin n → ℤ), x ≠ 0 → 1 ≤ arithmeticRoth_4 x

def maxInProof_31 (A : ℕ → ℕ → ℕ → ℕ → ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0, _, _ => 0
  | 1, d, _ => d
  | m + 2, d, t =>
    max (d * (m + 3 + A (m + 2) (m + 3) d t)) (maxInProof_31 A (m + 1) d t * (2 + A (m + 2) (m + 3) d t))

end Arithmetic.Roth.Subspace
