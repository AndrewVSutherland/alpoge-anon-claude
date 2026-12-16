module
public import P.EffectiveHeightBounds.FormHeights.InfiniteNorm
public import P.EffectiveHeightBounds.FormHeights.ComputableComputableCondition

@[expose] public section

noncomputable section
namespace Arithmetic.Roth.Subspace
open NumberField

variable {K : Type} [Field K] [NumberField K] {n : ℕ}

def formHeightLog (α : Fin n → K) : ℝ := 1 + formHeight α + Real.log |(discr K : ℝ)|

def NumberFieldWeierstrassCurveCondition_17 (n d t A : ℕ) : Prop :=
  ∀ (F : Type) [Field F] [NumberField F], Module.finrank ℚ F = d → ∀ (σ : F →+* ℂ) (α : Fin n → F)
    (x : Fin n → ℤ), ∑ i, σ (α i) * (x i : ℂ) ≠ 0 →
      Real.exp (-((A : ℝ) * formHeightLog α)) * arithmeticRoth_4 x ^ (-((n : ℝ) - 1 + 1 / ((t : ℝ) + 1))) ≤
        ‖∑ i, σ (α i) * (x i : ℂ)‖

def ComputableCondition_81 : Prop := ∀ n d t : ℕ, ∃ A : ℕ, NumberFieldWeierstrassCurveCondition_17 n d t A
def ComputableCondition_24 (A : ℕ → ℕ → ℕ → ℕ) : Prop := ∀ n d t : ℕ, NumberFieldWeierstrassCurveCondition_17 n d t (A n d t)
def ComputableComputableCondition_10 : Prop := ∃ A : ℕ × ℕ × ℕ → ℕ, Computable A ∧ ComputableCondition_24 fun n d t => A (n, d, t)

def roundInProof (r : ℝ) : ℝ := |r - round r|

def NumberFieldFinrankCondition_331 (n d t A : ℕ) : Prop :=
  ∀ (F : Type) [Field F] [NumberField F], Module.finrank ℚ F = d → ∀ (σ : F →+* ℝ) (α : Fin n → F),
    LinearIndependent ℚ (Fin.cons 1 α : Fin (n + 1) → F) → ∀ q : ℤ, q ≠ 0 →
      Real.exp (-((A : ℝ) * formHeightLog α)) ≤
        |(q : ℝ)| ^ (1 + 1 / ((t : ℝ) + 1)) * ∏ i, roundInProof (q * σ (α i))

def ComputableCondition_85 : Prop := ∀ n d t : ℕ, ∃ A : ℕ, NumberFieldFinrankCondition_331 n d t A
def ComputableCondition_35 (A : ℕ → ℕ → ℕ → ℕ) : Prop := ∀ n d t : ℕ, NumberFieldFinrankCondition_331 n d t (A n d t)
def ComputableComputableCondition_11 : Prop := ∃ A : ℕ × ℕ × ℕ → ℕ, Computable A ∧ ComputableCondition_35 fun n d t => A (n, d, t)

def NumberFieldFinrankCondition_318 (k d t A : ℕ) : Prop :=
  ∀ (F : Type) [Field F] [NumberField F], Module.finrank ℚ F = d → ∀ (σ : F →+* ℂ) (α : F)
    (P : Polynomial ℤ), P ≠ 0 → P.natDegree ≤ k → ∀ β : ℂ, Polynomial.aeval β P = 0 → β ≠ σ α →
      Real.exp (-((A : ℝ) * formHeightLog ![α])) *
          (P.map (Int.castRingHom ℂ)).mahlerMeasure ^ (-((k : ℝ) + 1 + 1 / ((t : ℝ) + 1))) ≤
        ‖σ α - β‖

def ComputableCondition_70 : Prop := ∀ k d t : ℕ, ∃ A : ℕ, NumberFieldFinrankCondition_318 k d t A
def ComputableCondition_37 (A : ℕ → ℕ → ℕ → ℕ) : Prop := ∀ k d t : ℕ, NumberFieldFinrankCondition_318 k d t (A k d t)
def ComputableComputableCondition_14 : Prop := ∃ A : ℕ × ℕ × ℕ → ℕ, Computable A ∧ ComputableCondition_37 fun k d t => A (k, d, t)

def FinitePlaceCondition (T : Finset (FinitePlace K)) (x : K) : Prop := x ≠ 0 ∧ ∀ v : FinitePlace K, v ∉ T → v x = 1

def NumberFieldFinrankCondition_324 (n d A : ℕ) : Prop :=
  ∀ (K : Type) [Field K] [NumberField K], Module.finrank ℚ K = d → ∀ (T : Finset (FinitePlace K))
    (a x : Fin n → K), (∀ i, FinitePlaceCondition T (x i)) → ∑ i, a i * x i = 1 →
      (∀ I : Finset (Fin n), I.Nonempty → ∑ i ∈ I, a i * x i ≠ 0) →
      formHeight x ≤ A * (1 + formHeight a + Real.log |(discr K : ℝ)| + Real.log (idealAbsNorm T))

def ComputableCondition_32 : Prop := ∀ n d : ℕ, ∃ A : ℕ, NumberFieldFinrankCondition_324 n d A
def ComputableCondition_23 (A : ℕ → ℕ → ℕ) : Prop := ∀ n d : ℕ, NumberFieldFinrankCondition_324 n d (A n d)
def ComputableComputableCondition_15 : Prop := ∃ A : ℕ × ℕ → ℕ, Computable A ∧ ComputableCondition_23 fun n d => A (n, d)

def primeFactorsInProof (m : ℕ) : ℕ := ∏ p ∈ m.primeFactors, p

def UnivGcdCondition_21 (n A : ℕ) : Prop :=
  ∀ a : Fin (n + 1) → ℤ, ∑ i, a i = 0 → Finset.univ.gcd a = 1 →
    (∀ I : Finset (Fin (n + 1)), I.Nonempty → I ≠ Finset.univ → ∑ i ∈ I, a i ≠ 0) →
      ∀ i, |(a i : ℝ)| ≤ (2 * (primeFactorsInProof (∏ j, (a j).natAbs) : ℝ)) ^ A

def ComputableCondition_31 : Prop := ∀ n : ℕ, ∃ A : ℕ, UnivGcdCondition_21 n A
def ComputableCondition_20 (A : ℕ → ℕ) : Prop := ∀ n : ℕ, UnivGcdCondition_21 n (A n)
def ComputableComputableCondition_9 : Prop := ∃ A : ℕ → ℕ, Computable A ∧ ComputableCondition_20 A

def IntermediateFieldSubmoduleCondition {r : ℕ} (μ : Fin r → K) : Prop :=
  ∀ (L : IntermediateField ℚ K) (c : K), c ≠ 0 → (∀ l ∈ L, c * l ∈ Submodule.span ℚ (Set.range μ)) →
    L = ⊥ ∨ (Module.finrank ℚ L = 2 ∧ ∀ φ : L →+* ℂ, ∃ l : L, φ l ≠ starRingEnd ℂ (φ l))

def NumberFieldFinrankCondition_304 (r d A : ℕ) : Prop :=
  ∀ (K : Type) [Field K] [NumberField K], Module.finrank ℚ K = d → ∀ μ : Fin r → 𝓞 K,
    LinearIndependent ℚ (fun j => (μ j : K)) → IntermediateFieldSubmoduleCondition (fun j => (μ j : K)) →
    ∀ (z : Fin r → ℤ) (m : ℤ), m ≠ 0 → Algebra.norm ℚ (∑ j, (z j : K) * μ j) = m →
      Real.log (arithmeticRoth_4 z) ≤
        A * (1 + formHeight (fun j => (μ j : K)) + Real.log |(discr K : ℝ)| + Real.log |(m : ℝ)|)

def ComputableCondition_140 : Prop := ∀ r d : ℕ, ∃ A : ℕ, NumberFieldFinrankCondition_304 r d A
def ComputableCondition_130 (A : ℕ → ℕ → ℕ) : Prop := ∀ r d : ℕ, NumberFieldFinrankCondition_304 r d (A r d)
def ComputableComputableCondition_17 : Prop := ∃ A : ℕ × ℕ → ℕ, Computable A ∧ ComputableCondition_130 fun r d => A (r, d)

def formHeightCoeff (e : ℕ) (α : Fin n → K) (P : Fin n → Polynomial K) : ℝ :=
  formHeight α + ∑ i, formHeight (fun j : Fin (e + 1) => (P i).coeff j)

def ArithmeticRothCondition (α : Fin n → K) : Prop :=
  (∀ i, α i ≠ 0) ∧ ∀ i j, i ≠ j → ∀ m : ℕ, 0 < m → (α i / α j) ^ m ≠ 1

def NumberFieldFinrankCondition_236 (n e d A : ℕ) : Prop :=
  ∀ (K : Type) [Field K] [NumberField K], Module.finrank ℚ K = d → ∀ (α : Fin n → K) (P : Fin n → Polynomial K),
    ArithmeticRothCondition α → (∀ i, (P i).natDegree ≤ e) → ∀ k : ℤ,
      ∑ i, (P i).eval (k : K) * α i ^ k = 0 → (∃ i, (P i).eval (k : K) ≠ 0) →
      (|k| : ℝ) ≤ A * (1 + formHeightCoeff e α P + Real.log |(discr K : ℝ)|)

def ComputableCondition_71 : Prop := ∀ n e d : ℕ, ∃ A : ℕ, NumberFieldFinrankCondition_236 n e d A
def ComputableCondition_10 (A : ℕ → ℕ → ℕ → ℕ) : Prop := ∀ n e d : ℕ, NumberFieldFinrankCondition_236 n e d (A n e d)
def ComputableComputableCondition_7 : Prop := ∃ A : ℕ × ℕ × ℕ → ℕ, Computable A ∧ ComputableCondition_10 fun n e d => A (n, e, d)

def NumberFieldFinrankCondition_314 (n e d t A : ℕ) : Prop :=
  ∀ (K : Type) [Field K] [NumberField K], Module.finrank ℚ K = d → ∀ (α : Fin n → K) (P : Fin n → Polynomial K),
    ArithmeticRothCondition α → (∀ i, (P i).natDegree ≤ e) → ∀ k : ℕ,
      (A : ℝ) * (1 + formHeightCoeff e α P + Real.log |(discr K : ℝ)|) ≤ k → ∀ (w : InfinitePlace K) (i : Fin n),
      (P i).eval (k : K) ≠ 0 →
      w (α i) ^ k * Real.exp (-(1 / ((t : ℝ) + 1)) * k * affineHeight α) ≤ w (∑ j, (P j).eval (k : K) * α j ^ k)

def ComputableCondition_48 : Prop := ∀ n e d t : ℕ, 2 ≤ n → ∃ A : ℕ, NumberFieldFinrankCondition_314 n e d t A
def ComputableCondition_9 (A : ℕ → ℕ → ℕ → ℕ → ℕ) : Prop := ∀ n e d t : ℕ, 2 ≤ n → NumberFieldFinrankCondition_314 n e d t (A n e d t)
def ComputableComputableCondition_5 : Prop :=
  ∃ A : ℕ × ℕ × ℕ × ℕ → ℕ, Computable A ∧ ComputableCondition_9 fun n e d t => A (n, e, d, t)

def NumberFieldFinrankCondition_321 (n e d t A : ℕ) : Prop :=
  ∀ (K : Type) [Field K] [NumberField K], Module.finrank ℚ K = d → ∀ (α : Fin n → K) (P : Fin n → Polynomial K),
    ArithmeticRothCondition α → (∀ i, (P i).natDegree ≤ e) → ∀ (v : FinitePlace K) (k : ℕ),
      (A : ℝ) * (1 + formHeightCoeff e α P + Real.log |(discr K : ℝ)| +
        Real.log (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ)) ≤ k → ∀ i : Fin n,
      (P i).eval (k : K) ≠ 0 →
      v (α i) ^ k * Real.exp (-(1 / ((t : ℝ) + 1)) * k * affineHeight α) ≤ v (∑ j, (P j).eval (k : K) * α j ^ k)

def ComputableCondition_90 : Prop := ∀ n e d t : ℕ, 2 ≤ n → ∃ A : ℕ, NumberFieldFinrankCondition_321 n e d t A
def ComputableCondition_53 (A : ℕ → ℕ → ℕ → ℕ → ℕ) : Prop :=
  ∀ n e d t : ℕ, 2 ≤ n → NumberFieldFinrankCondition_321 n e d t (A n e d t)
def ComputableComputableCondition_12 : Prop :=
  ∃ A : ℕ × ℕ × ℕ × ℕ → ℕ, Computable A ∧ ComputableCondition_53 fun n e d t => A (n, e, d, t)

def NumberFieldFinrankCondition_309 (n d t A : ℕ) : Prop :=
  ∀ (K : Type) [Field K] [NumberField K], Module.finrank ℚ K = d →
    ∀ a x : Fin (n + 1) → K, (∀ i, a i ≠ 0) → ∑ i, a i * x i = 0 →
      NoVanishingSubsum (fun i => a i * x i) →
      affineHeight x ≤ ((n.choose 2 : ℝ) + 1 / ((t : ℝ) + 1)) * logRadical (fun i => a i * x i) +
        A * (1 + Real.log |(discr K : ℝ)| + affineHeight a)

def ComputableCondition_64 : Prop := ∀ n d t : ℕ, 2 ≤ n → ∃ A : ℕ, NumberFieldFinrankCondition_309 n d t A
def ComputableCondition_45 (A : ℕ → ℕ → ℕ → ℕ) : Prop := ∀ n d t : ℕ, 2 ≤ n → NumberFieldFinrankCondition_309 n d t (A n d t)
def ComputableComputableCondition_8 : Prop := ∃ A : ℕ × ℕ × ℕ → ℕ, Computable A ∧ ComputableCondition_45 fun n d t => A (n, d, t)

def NumberFieldFinrankCondition_334 (n d C : ℕ) : Prop :=
  ∀ (F : Type) [Field F] [NumberField F], Module.finrank ℚ F = d → ∀ α : Fin n → F,
    IntermediateField.adjoin ℚ (Set.range α) = ⊤ → Real.log |(discr F : ℝ)| ≤ C * (1 + formHeight α)

def ComputableCondition_94 : Prop := ∀ n d : ℕ, ∃ C : ℕ, NumberFieldFinrankCondition_334 n d C
def ComputableCondition_8 (C : ℕ → ℕ → ℕ) : Prop := ∀ n d : ℕ, NumberFieldFinrankCondition_334 n d (C n d)
def ComputableComputableCondition_13 : Prop := ∃ C : ℕ × ℕ → ℕ, Computable C ∧ ComputableCondition_8 fun n d => C (n, d)

end Arithmetic.Roth.Subspace
