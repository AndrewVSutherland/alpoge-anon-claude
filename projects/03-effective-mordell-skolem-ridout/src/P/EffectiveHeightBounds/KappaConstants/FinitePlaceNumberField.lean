module
public import P.EffectiveHeightBounds.FormHeights.Kappa40

@[expose] public section

noncomputable section
namespace Arithmetic.Roth.Subspace
open NumberField

def NumberFieldCondition_24 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (n q : ℕ) (L : Fin q → Fin n → K) (x : Fin n → K), 0 ≤ finitePlaceMin L x

def NumberFieldCondition_21 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (n q : ℕ) (L : Fin q → Fin n → K), 1 ≤ n → n ≤ q → InjectiveLinearIndependentCondition L →
    ∀ j, L j ≠ 0

def NumberFieldFinitePlaceCondition_9 (C : ℕ → ℕ → ℕ) : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (n q : ℕ) (L : Fin q → Fin n → K), 1 ≤ n → n < q → InjectiveLinearIndependentCondition L →
    ∀ x : Fin n → K, x ≠ 0 → (∀ j, L j ⬝ᵥ x ≠ 0) →
    ∃ (T : Finset (FinitePlace K)) (infinitePlaceInProof_42 : InfinitePlace K → Fin n → Fin q) (submoduleZMod_2 : FinitePlace K → Fin n → Fin q),
      Frames L T infinitePlaceInProof_42 submoduleZMod_2 ∧
      (q : ℝ) * affineHeight x ≤ infinitePlaceMult_4 L T infinitePlaceInProof_42 submoduleZMod_2 x + finitePlaceMin L x -
        (n.choose 2 : ℝ) * (Real.log (idealAbsNorm T) / (Module.finrank ℚ K : ℝ)) + C n q * listHeightLog L

def maxInProof_32 (A : ℕ → ℕ → ℕ → ℕ → ℕ) (C : ℕ → ℕ → ℕ) (n q d t : ℕ) : ℕ :=
  max (A n q d (2 * t + 1)) (2 * (t + 1) * C n q + 1)

end Arithmetic.Roth.Subspace
