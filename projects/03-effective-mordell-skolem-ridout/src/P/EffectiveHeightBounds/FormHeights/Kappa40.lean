module
public import P.EffectiveHeightBounds.FormHeights.ComputableComputableCondition

@[expose] public section

noncomputable section
namespace Arithmetic.Roth.Subspace
open NumberField

def NumberFieldFinitePlaceCondition_49 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (n R : ℕ) (L : Fin R → Fin n → K) (T : Finset (FinitePlace K))
    (infinitePlaceInProof_42 : InfinitePlace K → Fin n → Fin R) (submoduleZMod_2 : FinitePlace K → Fin n → Fin R) (x : Fin n → K), x ≠ 0 →
    (∀ w i, L (infinitePlaceInProof_42 w i) ⬝ᵥ x ≠ 0) → (∀ v ∈ T, ∀ i, L (submoduleZMod_2 v i) ⬝ᵥ x ≠ 0) →
      0 < lhs L T infinitePlaceInProof_42 submoduleZMod_2 x ∧
        Real.log (lhs L T infinitePlaceInProof_42 submoduleZMod_2 x) = -((Module.finrank ℚ K : ℝ) * infinitePlaceMult_4 L T infinitePlaceInProof_42 submoduleZMod_2 x)

def NumberFieldRelativeLogHeight : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (n : ℕ) (x : Fin n → K), x ≠ 0 → 0 < relativeLogHeight x

def NumberFieldFinitePlaceCondition_8 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (n R : ℕ) (L : Fin R → Fin n → K) (T : Finset (FinitePlace K)),
    0 ≤ listHeight L ∧ 0 ≤ Real.log |(discr K : ℝ)| ∧ 0 ≤ Real.log (idealAbsNorm T) ∧ ∀ r, affineHeight (L r) ≤ listHeight L

def NumberFieldUnivConditionCondition : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (n : ℕ), 2 ≤ n → ∀ x : Fin (n + 1) → K, ∑ i, x i = 0 →
    NoVanishingSubsum x → ∃ (T : Finset (FinitePlace K)) (infinitePlaceInProof_42 : InfinitePlace K → Fin n → Fin (n + 1))
      (submoduleZMod_2 : FinitePlace K → Fin n → Fin (n + 1)), Frames (succInProof n) T infinitePlaceInProof_42 submoduleZMod_2 ∧
      Real.log (idealAbsNorm T) / (Module.finrank ℚ K : ℝ) = logRadical x ∧
      ((n : ℝ) + 1) * affineHeight x - n * Real.log n ≤ infinitePlaceMult_4 (succInProof n) T infinitePlaceInProof_42 submoduleZMod_2 (fun j : Fin n => x j.succ)

def NumberFieldUnivConditionCondition_2 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (n : ℕ), 1 ≤ n → ∀ x : Fin (n + 1) → K, ∑ i, x i = 0 →
    NoVanishingSubsum x →
      affineHeight (fun j : Fin n => x j.succ) ≤ affineHeight x ∧ affineHeight x ≤ affineHeight (fun j : Fin n => x j.succ) + Real.log n

def NumberFieldSuccCondition : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (n : ℕ), listHeightLog (succInProof (K := K) n) = 1 + Real.log |(discr K : ℝ)|

def maxInProof_59 (A : ℕ → ℕ → ℕ → ℕ → ℕ) (n R d t : ℕ) : ℕ :=
  max (A n R d (2 * t + 1)) (2 * (t + 1) * n.choose 2 + 1)

def kappa40 (A : ℕ → ℕ → ℕ → ℕ) (n d t : ℕ) : ℕ :=
  A n d ((t + 1) * (n.choose 2 + 1)) + 2 * n * n

end Arithmetic.Roth.Subspace
