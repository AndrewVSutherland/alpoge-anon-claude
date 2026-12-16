module
public import Mathlib

@[expose] public section

noncomputable section
namespace Arithmetic.Roth.Subspace
open NumberField

variable {K : Type} [Field K] [NumberField K] {n : ℕ}

def infiniteNorm (w : InfinitePlace K) (x : Fin n → K) : ℝ := ⨆ i : Fin n, w (x i)

def finiteNorm (v : FinitePlace K) (x : Fin n → K) : ℝ := ⨆ i : Fin n, v (x i)

def relativeLogHeight (x : Fin n → K) : ℝ :=
  (∏ w : InfinitePlace K, infiniteNorm w x ^ w.mult) * ∏ᶠ v : FinitePlace K, finiteNorm v x

def affineHeight (x : Fin n → K) : ℝ := Real.log (relativeLogHeight x) / (Module.finrank ℚ K : ℝ)

def formHeight (l : Fin n → K) : ℝ := affineHeight (Fin.cons 1 l : Fin (n + 1) → K)

def listHeight {R : ℕ} (L : Fin R → Fin n → K) : ℝ := ⨆ r : Fin R, formHeight (L r)

def idealAbsNorm (T : Finset (FinitePlace K)) : ℝ :=
  ∏ v ∈ T, (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ)

def prodMemF {R : ℕ} (L : Fin R → Fin n → K) (T : Finset (FinitePlace K)) : ℝ :=
  1 + listHeight L + Real.log |(discr K : ℝ)| + Real.log (idealAbsNorm T)

def lhs {R : ℕ} (L : Fin R → Fin n → K) (T : Finset (FinitePlace K))
    (infinitePlaceInProof_42 : InfinitePlace K → Fin n → Fin R) (submoduleZMod_2 : FinitePlace K → Fin n → Fin R) (x : Fin n → K) : ℝ :=
  (∏ w : InfinitePlace K, ∏ i : Fin n, (w (L (infinitePlaceInProof_42 w i) ⬝ᵥ x) / infiniteNorm w x) ^ w.mult) *
    ∏ v ∈ T, ∏ i : Fin n, v (L (submoduleZMod_2 v i) ⬝ᵥ x) / finiteNorm v x

def Frames {R : ℕ} (L : Fin R → Fin n → K) (T : Finset (FinitePlace K))
    (infinitePlaceInProof_42 : InfinitePlace K → Fin n → Fin R) (submoduleZMod_2 : FinitePlace K → Fin n → Fin R) : Prop :=
  (∀ w, LinearIndependent K fun i => L (infinitePlaceInProof_42 w i)) ∧ ∀ v ∈ T, LinearIndependent K fun i => L (submoduleZMod_2 v i)

def NumberFieldFinrankCondition_245 (n R d t A : ℕ) : Prop :=
  ∀ (K : Type) [Field K] [NumberField K], Module.finrank ℚ K = d →
    ∀ (L : Fin R → Fin n → K) (T : Finset (FinitePlace K))
      (infinitePlaceInProof_42 : InfinitePlace K → Fin n → Fin R) (submoduleZMod_2 : FinitePlace K → Fin n → Fin R), Frames L T infinitePlaceInProof_42 submoduleZMod_2 →
    ∀ x : Fin n → K, x ≠ 0 →
      lhs L T infinitePlaceInProof_42 submoduleZMod_2 x ≤ relativeLogHeight x ^ (-((n : ℝ) + 1 / ((t : ℝ) + 1))) → (A : ℝ) * prodMemF L T < affineHeight x →
      ∃ y : Fin n → K, y ≠ 0 ∧ y ⬝ᵥ x = 0 ∧ affineHeight y ≤ A * prodMemF L T

def ArithmeticRothCondition_18 : Prop := ∀ n R d t : ℕ, 2 ≤ n → ∃ A : ℕ, NumberFieldFinrankCondition_245 n R d t A

def ArithmeticRothCondition_6 (A : ℕ → ℕ → ℕ → ℕ → ℕ) : Prop := ∀ n R d t : ℕ, 2 ≤ n → NumberFieldFinrankCondition_245 n R d t (A n R d t)

def ComputableCondition_18 : Prop :=
  ∃ A : ℕ × ℕ × ℕ × ℕ → ℕ, Computable A ∧ ArithmeticRothCondition_6 fun n R d t => A (n, R, d, t)

def NumberFieldFinrankCondition_248 (n R d t A B : ℕ) : Prop :=
  ∀ (K : Type) [Field K] [NumberField K], Module.finrank ℚ K = d →
    ∀ (L : Fin R → Fin n → K) (T : Finset (FinitePlace K))
      (infinitePlaceInProof_42 : InfinitePlace K → Fin n → Fin R) (submoduleZMod_2 : FinitePlace K → Fin n → Fin R), Frames L T infinitePlaceInProof_42 submoduleZMod_2 →
    ∀ x : Fin n → K, x ≠ 0 →
      lhs L T infinitePlaceInProof_42 submoduleZMod_2 x ≤ relativeLogHeight x ^ (-((n : ℝ) + 1 / ((t : ℝ) + 1))) → (A : ℝ) * prodMemF L T < affineHeight x →
      ∃ y : Fin n → K, y ≠ 0 ∧ y ⬝ᵥ x = 0 ∧ affineHeight y ≤ B * (1 + listHeight L)

def ArithmeticRothCondition_27 : Prop := ∃ B : ℕ → ℕ, ∀ n R d t : ℕ, 2 ≤ n → ∃ A : ℕ, NumberFieldFinrankCondition_248 n R d t A (B n)

def ArithmeticRothCondition_10 (A : ℕ → ℕ → ℕ → ℕ → ℕ) (B : ℕ → ℕ) : Prop :=
  ∀ n R d t : ℕ, 2 ≤ n → NumberFieldFinrankCondition_248 n R d t (A n R d t) (B n)

def ComputableCondition_19 : Prop :=
  ∃ (A : ℕ × ℕ × ℕ × ℕ → ℕ) (B : ℕ → ℕ), Computable A ∧ Computable B ∧
    ArithmeticRothCondition_10 (fun n R d t => A (n, R, d, t)) B

def arithmeticRoth_4 (x : Fin n → ℤ) : ℝ := ⨆ i : Fin n, |(x i : ℝ)|

def listHeightLog_2 {F : Type} [Field F] [NumberField F] {R : ℕ} (L : Fin R → Fin n → F) : ℝ :=
  1 + listHeight L + Real.log |(discr F : ℝ)|

def NumberFieldFinrankCondition_115 (n R d t A : ℕ) : Prop :=
  ∀ (F : Type) [Field F] [NumberField F], Module.finrank ℚ F = d → ∀ (σ : F →+* ℂ)
    (L : Fin R → Fin n → F) (f : Fin n → Fin R), LinearIndependent F (fun i => L (f i)) →
    ∀ x : Fin n → ℤ, x ≠ 0 →
      ∏ i : Fin n, ‖∑ j : Fin n, σ (L (f i) j) * (x j : ℂ)‖ ≤ arithmeticRoth_4 x ^ (-(1 / ((t : ℝ) + 1))) →
      (A : ℝ) * listHeightLog_2 L < Real.log (arithmeticRoth_4 x) →
      ∃ y : Fin n → ℤ, y ≠ 0 ∧ y ⬝ᵥ x = 0 ∧ Real.log (arithmeticRoth_4 y) ≤ A * listHeightLog_2 L

def ArithmeticRothCondition_31 : Prop := ∀ n R d t : ℕ, 2 ≤ n → ∃ A : ℕ, NumberFieldFinrankCondition_115 n R d t A

def ArithmeticRothCondition_4 (A : ℕ → ℕ → ℕ → ℕ → ℕ) : Prop := ∀ n R d t : ℕ, 2 ≤ n → NumberFieldFinrankCondition_115 n R d t (A n R d t)

def ComputableCondition_15 : Prop :=
  ∃ A : ℕ × ℕ × ℕ × ℕ → ℕ, Computable A ∧ ArithmeticRothCondition_4 fun n R d t => A (n, R, d, t)

end Arithmetic.Roth.Subspace
