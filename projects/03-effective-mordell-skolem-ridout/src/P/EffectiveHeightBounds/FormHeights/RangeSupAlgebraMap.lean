module
public import P.EffectiveHeightBounds.FormHeights.ComputableComputableCondition2
public import P.EffectiveHeightBounds.FormHeights.AlgebraMap3

@[expose] public section

noncomputable section
namespace Arithmetic.Roth.Subspace
open NumberField

def evalInProof_11 {K : Type} [Field K] {n m : ℕ} (α : Fin n → K) (P : Fin n → Polynomial K)
    (ι : Fin m → Fin n) (k : ℕ) : Fin m → K :=
  fun l => (P (ι l)).eval (k : K) * α (ι l) ^ k

def logInProof_86 {K : Type} [Field K] [NumberField K] {n : ℕ} (e : ℕ) (α : Fin n → K)
    (P : Fin n → Polynomial K) (k : ℕ) : ℝ :=
  formHeightCoeff e α P + e * Real.log ((k : ℝ) + 1) + Real.log ((e : ℝ) + 1)

def NumberFieldFinitePlaceCondition_32 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (m : ℕ), 2 ≤ m → ∀ y : Fin m → K, (∀ l, y l ≠ 0) →
    ∑ l, y l ≠ 0 → ∀ T : Finset (FinitePlace K),
      (∀ v : FinitePlace K, (∃ l l', v (y l) ≠ v (y l')) → v ∈ T) → ∀ w : InfinitePlace K,
        ∃ (infinitePlaceInProof_42 : InfinitePlace K → Fin m → Fin (m + 1)) (submoduleZMod_2 : FinitePlace K → Fin m → Fin (m + 1)),
          Frames (succInProof m) T infinitePlaceInProof_42 submoduleZMod_2 ∧
            (m : ℝ) * affineHeight y + (w.mult : ℝ) / (Module.finrank ℚ K : ℝ) * Real.log (infiniteNorm w y / w (∑ l, y l)) ≤
              infinitePlaceMult_4 (succInProof m) T infinitePlaceInProof_42 submoduleZMod_2 y

open Classical in
def NumberFieldFinitePlaceCondition_34 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (m : ℕ), 2 ≤ m → ∀ y : Fin m → K, (∀ l, y l ≠ 0) →
    ∑ l, y l ≠ 0 → ∀ T : Finset (FinitePlace K),
      (∀ v : FinitePlace K, (∃ l l', v (y l) ≠ v (y l')) → v ∈ T) → ∀ v : FinitePlace K,
        ∃ (infinitePlaceInProof_42 : InfinitePlace K → Fin m → Fin (m + 1)) (submoduleZMod_2 : FinitePlace K → Fin m → Fin (m + 1)),
          Frames (succInProof m) (insert v T) infinitePlaceInProof_42 submoduleZMod_2 ∧
            (m : ℝ) * affineHeight y + Real.log (finiteNorm v y / v (∑ l, y l)) / (Module.finrank ℚ K : ℝ) ≤
              infinitePlaceMult_4 (succInProof m) (insert v T) infinitePlaceInProof_42 submoduleZMod_2 y ∧
            Real.log (idealAbsNorm (insert v T)) ≤
              Real.log (idealAbsNorm T) + Real.log (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ)

def rangeSup_5 (R : ℕ → ℕ → ℕ → ℕ) (n e d : ℕ) : ℕ := (Finset.range (n + 1)).sup fun n' => R n' e d

def NumberFieldFinrankCondition_200 : Prop :=
  ∀ R : ℕ → ℕ → ℕ → ℕ, ComputableCondition_10 R →
    ∀ (K : Type) [Field K] [NumberField K] (n e d : ℕ), Module.finrank ℚ K = d →
      ∀ (α : Fin n → K) (P : Fin n → Polynomial K), ArithmeticRothCondition α →
        (∀ i, (P i).natDegree ≤ e) → ∀ k : ℕ,
          ((rangeSup_5 R n e d : ℝ) + 1) * (1 + formHeightCoeff e α P + Real.log |(discr K : ℝ)|) ≤ k →
          (∃ i, (P i).eval (k : K) ≠ 0) →
          ∃ (m : ℕ) (ι : Fin m → Fin n), Function.Injective ι ∧ (∀ l, (P (ι l)).eval (k : K) ≠ 0) ∧
            (∀ i, (P i).eval (k : K) ≠ 0 → ∃ l, ι l = i) ∧
            ∑ i, (P i).eval (k : K) * α i ^ k = ∑ l, evalInProof_11 α P ι k l ∧
            (∀ l, evalInProof_11 α P ι k l ≠ 0) ∧ ∑ l, evalInProof_11 α P ι k l ≠ 0 ∧
            NoVanishingSubsum (Fin.cons (-(∑ l, evalInProof_11 α P ι k l)) (evalInProof_11 α P ι k) : Fin (m + 1) → K)

def AlgebraMapNumberFieldCondition : Prop :=
  ∀ algebraMapInProof : ℕ → ℕ, NumberFieldFinrankCondition_65 algebraMapInProof →
    ∀ (K : Type) [Field K] [NumberField K] (n e d : ℕ), Module.finrank ℚ K = d → 2 ≤ n →
      ∀ (α : Fin n → K) (P : Fin n → Polynomial K), ArithmeticRothCondition α →
        (∀ i, (P i).natDegree ≤ e) → ∀ (k m : ℕ) (ι : Fin m → Fin n), Function.Injective ι →
          (∀ l, (P (ι l)).eval (k : K) ≠ 0) →
          1 ≤ (algebraMapInProof d : ℝ) * affineHeight α ∧
          affineHeight (evalInProof_11 α P ι k) ≤ k * affineHeight α + m * logInProof_86 e α P k ∧
          (2 ≤ m → (k : ℝ) ≤ algebraMapInProof d * (affineHeight (evalInProof_11 α P ι k) + 2 * logInProof_86 e α P k)) ∧
          (∃ T : Finset (FinitePlace K),
            (∀ v : FinitePlace K, (∃ l l', v (evalInProof_11 α P ι k l) ≠ v (evalInProof_11 α P ι k l')) → v ∈ T) ∧
              Real.log (idealAbsNorm T) ≤ 4 * d * m * logInProof_86 e α P k) ∧
          (∀ (w : InfinitePlace K) (l : Fin m),
            Real.exp (-(d * logInProof_86 e α P k)) ≤ w ((P (ι l)).eval (k : K))) ∧
          (∀ (v : FinitePlace K) (l : Fin m),
            Real.exp (-(d * logInProof_86 e α P k)) ≤ v ((P (ι l)).eval (k : K))) ∧
          0 ≤ logInProof_86 e α P k ∧
          logInProof_86 e α P k ≤
            (1 + e) * (1 + formHeightCoeff e α P + Real.log |(discr K : ℝ)|) + e * Real.log ((k : ℝ) + 1)

def arithmeticRoth_71 (s c n e d t : ℕ) : ℕ :=
  (2 * (6 * c * (t + 1) * d * n ^ 3 * (1 + e)) + (6 * c * (t + 1) * d * n ^ 3 * e) ^ 2 + 1) +
    (2 * (c * s + 2 * c * (1 + e)) + (2 * c * e) ^ 2 + 1)

def LogCondition_26 : Prop :=
  ∀ (a s c n e d t m : ℕ) (k X E Y ha hy N : ℝ), arithmeticRoth_71 s c n e d t ≤ a → (a : ℝ) * X ≤ k →
    1 ≤ d → 1 ≤ m → m ≤ n → 1 ≤ X → 0 ≤ E → 0 ≤ Y → E + Y ≤ (1 + e) * X + e * Real.log (k + 1) →
    1 ≤ (c : ℝ) * ha → hy ≤ k * ha + m * E → (2 ≤ m → k ≤ c * (hy + 2 * E)) → N ≤ 4 * d * m * (E + Y) →
      (2 ≤ m → (s : ℝ) * X < hy) ∧
        d * E + d * hy / (((4 * d * (t + 1) : ℕ) : ℝ) + 1) + (m.choose 2 : ℝ) * N ≤ 1 / ((t : ℝ) + 1) * k * ha

def rangeSup_6 (A : ℕ → ℕ → ℕ → ℕ) (n d t : ℕ) : ℕ :=
  (Finset.range (n + 1)).sup fun m => A m d (4 * d * (t + 1))

def rangeSupAlgebraMap (A R : ℕ → ℕ → ℕ → ℕ) (algebraMapInProof : ℕ → ℕ) (n e d t : ℕ) : ℕ :=
  arithmeticRoth_71 (rangeSup_6 A n d t) (algebraMapInProof d) n e d t + rangeSup_5 R n e d + 1

end Arithmetic.Roth.Subspace
