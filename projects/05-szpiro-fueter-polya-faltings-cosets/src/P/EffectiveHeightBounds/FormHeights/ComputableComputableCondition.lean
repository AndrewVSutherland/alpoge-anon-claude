module
public import P.EffectiveHeightBounds.FormHeights.InfiniteNorm

@[expose] public section

noncomputable section
namespace Arithmetic.Roth.Subspace
open NumberField

variable {K : Type} [Field K] [NumberField K] {n : ℕ}

def listHeightLog {R : ℕ} (L : Fin R → Fin n → K) : ℝ := 1 + listHeight L + Real.log |(discr K : ℝ)|

def infinitePlaceMult_4 {R : ℕ} (L : Fin R → Fin n → K) (T : Finset (FinitePlace K))
    (infinitePlaceInProof_42 : InfinitePlace K → Fin n → Fin R) (submoduleZMod_2 : FinitePlace K → Fin n → Fin R) (x : Fin n → K) : ℝ :=
  ((∑ w : InfinitePlace K, ∑ i : Fin n, (w.mult : ℝ) * Real.log (infiniteNorm w x / w (L (infinitePlaceInProof_42 w i) ⬝ᵥ x))) +
    ∑ v ∈ T, ∑ i : Fin n, Real.log (finiteNorm v x / v (L (submoduleZMod_2 v i) ⬝ᵥ x))) / (Module.finrank ℚ K : ℝ)

def NumberFieldFinrankCondition_228 (n R d t A : ℕ) : Prop :=
  ∀ (K : Type) [Field K] [NumberField K], Module.finrank ℚ K = d →
    ∀ (L : Fin R → Fin n → K) (x : Fin n → K), x ≠ 0 →
      (∀ y : Fin n → K, y ≠ 0 → affineHeight y ≤ A * listHeightLog L → y ⬝ᵥ x ≠ 0) → (A : ℝ) * listHeightLog L < affineHeight x →
      ∀ (T : Finset (FinitePlace K)) (infinitePlaceInProof_42 : InfinitePlace K → Fin n → Fin R) (submoduleZMod_2 : FinitePlace K → Fin n → Fin R),
        Frames L T infinitePlaceInProof_42 submoduleZMod_2 →
        infinitePlaceMult_4 L T infinitePlaceInProof_42 submoduleZMod_2 x ≤ ((n : ℝ) + 1 / ((t : ℝ) + 1)) * affineHeight x +
          (n.choose 2 : ℝ) * (Real.log (idealAbsNorm T) / (Module.finrank ℚ K : ℝ))

def ComputableCondition_29 : Prop := ∀ n R d t : ℕ, 2 ≤ n → ∃ A : ℕ, NumberFieldFinrankCondition_228 n R d t A
def ComputableCondition_12 (A : ℕ → ℕ → ℕ → ℕ → ℕ) : Prop := ∀ n R d t : ℕ, 2 ≤ n → NumberFieldFinrankCondition_228 n R d t (A n R d t)
def ComputableComputableCondition_2 : Prop :=
  ∃ A : ℕ × ℕ × ℕ × ℕ → ℕ, Computable A ∧ ComputableCondition_12 fun n R d t => A (n, R, d, t)

def NumberFieldFinrankCondition_263 (n R d t A B : ℕ) : Prop :=
  ∀ (K : Type) [Field K] [NumberField K], Module.finrank ℚ K = d →
    ∀ (L : Fin R → Fin n → K) (x : Fin n → K), x ≠ 0 →
      (∀ y : Fin n → K, y ≠ 0 → affineHeight y ≤ B * (1 + listHeight L) → y ⬝ᵥ x ≠ 0) → (A : ℝ) * listHeightLog L < affineHeight x →
      ∀ (T : Finset (FinitePlace K)) (infinitePlaceInProof_42 : InfinitePlace K → Fin n → Fin R) (submoduleZMod_2 : FinitePlace K → Fin n → Fin R),
        Frames L T infinitePlaceInProof_42 submoduleZMod_2 →
        infinitePlaceMult_4 L T infinitePlaceInProof_42 submoduleZMod_2 x ≤ ((n : ℝ) + 1 / ((t : ℝ) + 1)) * affineHeight x +
          (n.choose 2 : ℝ) * (Real.log (idealAbsNorm T) / (Module.finrank ℚ K : ℝ))

def ComputableCondition_26 : Prop := ∃ B : ℕ → ℕ, ∀ n R d t : ℕ, 2 ≤ n → ∃ A : ℕ, NumberFieldFinrankCondition_263 n R d t A (B n)
def ComputableCondition_11 (A : ℕ → ℕ → ℕ → ℕ → ℕ) (B : ℕ → ℕ) : Prop :=
  ∀ n R d t : ℕ, 2 ≤ n → NumberFieldFinrankCondition_263 n R d t (A n R d t) (B n)
def ComputableComputableCondition_3 : Prop :=
  ∃ (A : ℕ × ℕ × ℕ × ℕ → ℕ) (B : ℕ → ℕ), Computable A ∧ Computable B ∧
    ComputableCondition_11 (fun n R d t => A (n, R, d, t)) B

def logRadical (x : Fin (n + 1) → K) : ℝ :=
  (∑ᶠ v : FinitePlace K, if ∃ i j, v (x i) ≠ v (x j) then
      Real.log (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ) else 0) / (Module.finrank ℚ K : ℝ)

def NoVanishingSubsum (x : Fin (n + 1) → K) : Prop :=
  ∀ I : Finset (Fin (n + 1)), I.Nonempty → I ≠ Finset.univ → ∑ i ∈ I, x i ≠ 0

def succInProof (n : ℕ) : Fin (n + 1) → Fin n → K :=
  fun r j => if r = 0 ∨ r = j.succ then 1 else 0

def NumberFieldFinrankCondition_260 (n d t A : ℕ) : Prop :=
  ∀ (K : Type) [Field K] [NumberField K], Module.finrank ℚ K = d →
    ∀ x : Fin (n + 1) → K, ∑ i, x i = 0 → NoVanishingSubsum x →
      (A : ℝ) * listHeightLog (succInProof (K := K) n) < affineHeight (fun j : Fin n => x j.succ) →
      ∀ (T : Finset (FinitePlace K)) (infinitePlaceInProof_42 : InfinitePlace K → Fin n → Fin (n + 1))
        (submoduleZMod_2 : FinitePlace K → Fin n → Fin (n + 1)), Frames (succInProof n) T infinitePlaceInProof_42 submoduleZMod_2 →
        infinitePlaceMult_4 (succInProof n) T infinitePlaceInProof_42 submoduleZMod_2 (fun j : Fin n => x j.succ) ≤
          ((n : ℝ) + 1 / ((t : ℝ) + 1)) * affineHeight (fun j : Fin n => x j.succ) +
            (n.choose 2 : ℝ) * (Real.log (idealAbsNorm T) / (Module.finrank ℚ K : ℝ))

def ComputableCondition_41 : Prop := ∀ n d t : ℕ, 2 ≤ n → ∃ A : ℕ, NumberFieldFinrankCondition_260 n d t A
def ComputableCondition_6 (A : ℕ → ℕ → ℕ → ℕ) : Prop := ∀ n d t : ℕ, 2 ≤ n → NumberFieldFinrankCondition_260 n d t (A n d t)
def ComputableComputableCondition : Prop :=
  ∃ A : ℕ × ℕ × ℕ → ℕ, Computable A ∧ ComputableCondition_6 fun n d t => A (n, d, t)

def InjectiveLinearIndependentCondition {q : ℕ} (L : Fin q → Fin n → K) : Prop :=
  ∀ s : Fin n → Fin q, Function.Injective s → LinearIndependent K fun i => L (s i)

def finitePlaceMin {q : ℕ} (L : Fin q → Fin n → K) (x : Fin n → K) : ℝ :=
  (∑ᶠ v : FinitePlace K, min ((n.choose 2 : ℝ) * Real.log (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ))
      (∑ j : Fin q, Real.log (finiteNorm v x * finiteNorm v (L j) / v (L j ⬝ᵥ x)))) / (Module.finrank ℚ K : ℝ)

def NumberFieldFinrankCondition_255 (n q d t A : ℕ) : Prop :=
  ∀ (K : Type) [Field K] [NumberField K], Module.finrank ℚ K = d →
    ∀ L : Fin q → Fin n → K, InjectiveLinearIndependentCondition L → ∀ x : Fin n → K, x ≠ 0 →
      (∀ y : Fin n → K, y ≠ 0 → affineHeight y ≤ A * listHeightLog L → y ⬝ᵥ x ≠ 0) → (A : ℝ) * listHeightLog L < affineHeight x →
      ((q : ℝ) - n - 1 / ((t : ℝ) + 1)) * affineHeight x ≤ finitePlaceMin L x

def ComputableCondition_42 : Prop := ∀ n q d t : ℕ, 2 ≤ n → ∃ A : ℕ, NumberFieldFinrankCondition_255 n q d t A
def ComputableCondition_7 (A : ℕ → ℕ → ℕ → ℕ → ℕ) : Prop := ∀ n q d t : ℕ, 2 ≤ n → NumberFieldFinrankCondition_255 n q d t (A n q d t)
def ComputableComputableCondition_6 : Prop := ∃ A : ℕ × ℕ × ℕ × ℕ → ℕ, Computable A ∧ ComputableCondition_7 fun n q d t => A (n, q, d, t)

def ManyTermAbcBound (n d t A : ℕ) : Prop :=
  ∀ (K : Type) [Field K] [NumberField K], Module.finrank ℚ K = d →
    ∀ x : Fin (n + 1) → K, ∑ i, x i = 0 → NoVanishingSubsum x →
      affineHeight x ≤ ((n.choose 2 : ℝ) + 1 / ((t : ℝ) + 1)) * logRadical x + A * (1 + Real.log |(discr K : ℝ)|)

def ManyTermAbcExists : Prop := ∀ n d t : ℕ, 2 ≤ n → ∃ A : ℕ, ManyTermAbcBound n d t A
def ManyTermAbcWith (A : ℕ → ℕ → ℕ → ℕ) : Prop := ∀ n d t : ℕ, 2 ≤ n → ManyTermAbcBound n d t (A n d t)
def ManyTermAbcComputable : Prop := ∃ A : ℕ × ℕ × ℕ → ℕ, Computable A ∧ ManyTermAbcWith fun n d t => A (n, d, t)

end Arithmetic.Roth.Subspace
