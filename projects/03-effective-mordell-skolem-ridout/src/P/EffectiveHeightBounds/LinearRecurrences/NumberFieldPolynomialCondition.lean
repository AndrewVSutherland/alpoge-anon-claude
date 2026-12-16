module
public import P.EffectiveHeightBounds.LinearRecurrences.TorsionBound

@[expose] public section

noncomputable section
namespace Arithmetic.Roth.Subspace
open NumberField

def ArithmeticRothCondition_20 : Prop :=
  ∀ (n : ℕ) (x : Fin n → ℂ), ArithmeticRothCondition_2 x → ∀ η : ℝ, 0 < η → ∀ M : ℕ,
    ∃ p : ℕ, M ≤ p ∧ 0 < p ∧ ∀ j, ‖x j ^ p - 1‖ < η

def InjectiveUnivFilterCondition : Prop :=
  ∀ (n : ℕ) (e z : Fin n → ℂ), Function.Injective z → (∀ m, (arithmeticRoth_38 e z m).im = 0) →
    ∀ (R : ℝ) (m : ℕ), (univFilter_7 e z R m).im = 0

def NumberFieldStarRingEndCondition_2 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (σ : K →+* ℂ) (τ : K →+* K),
    (∀ x, σ (τ x) = starRingEnd ℂ (σ x)) → ∀ (a b : K) (h : ℕ), a ≠ 0 → b ≠ 0 →
    formHeightInProof a ≤ h → formHeightInProof b ≤ h → ‖σ a‖ < ‖σ b‖ →
    ‖σ a‖ ≤ (1 - 1 / (arithmeticRoth_25 (Module.finrank ℚ K) h : ℝ)) * ‖σ b‖

def NumberFieldFinrankCondition_86 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (x : K), x ≠ 0 →
    formHeightInProof x < 1 / (arithmeticRoth_29 (Module.finrank ℚ K) : ℝ) → ∃ m : ℕ, 0 < m ∧ x ^ m = 1

def NumberFieldFinrankCondition_102 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (y : K), y ≠ 0 →
    2 * (Module.finrank ℚ K : ℝ) * formHeightInProof y =
      ∑ w : InfinitePlace K, (w.mult : ℝ) * |Real.log (w y)| + ∑ᶠ v : FinitePlace K, |Real.log (v y)|

def NumberFieldCardCondition_7 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K],
    (∀ (ι : Type) (S : Finset ι) (x : ι → K),
      formHeightInProof (∑ i ∈ S, x i) ≤ ∑ i ∈ S, formHeightInProof (x i) + S.card * Real.log 2) ∧
    (∀ (ι : Type) (S : Finset ι) (x : ι → K),
      formHeightInProof (∏ i ∈ S, x i) ≤ ∑ i ∈ S, formHeightInProof (x i)) ∧
    (∀ x : K, 0 ≤ formHeightInProof x) ∧
    (∀ z : ℤ, formHeightInProof (z : K) ≤ Real.log (|(z : ℝ)| + 1)) ∧
    (∀ (τ : K →+* K) (x : K), formHeightInProof (τ x) = formHeightInProof x) ∧
    ∀ (σ : K →+* ℂ) (x : K), ‖σ x‖ ≤ Real.exp (Module.finrank ℚ K * formHeightInProof x)

def SubmoduleSpanCondition_17 : Prop :=
  ∀ (n : ℕ) (ν : Fin n → ℂ), ArithmeticRothCondition_2 ν → ∀ (r β : ℕ) (b : Fin r → Fin n → ℤ),
    (∀ i j, |b i j| ≤ β) →
    (∀ c : Fin n → ℤ, arithmeticRoth_11 ν c = 1 ↔
      ∃ q : ℤ, q ≠ 0 ∧ q • c ∈ Submodule.span ℤ (Set.range b)) →
    ∃ (s : ℕ) (B : Fin n → Fin s → ℤ) (y : Fin s → ℂ), s ≤ n ∧ ArithmeticRothCondition_2 y ∧
      (∀ j i, |B j i| ≤ factorialInProof_28 n β) ∧ (∀ j, ν j = arithmeticRoth_11 y (B j)) ∧
      ∀ x : Fin s → ℂ, ArithmeticRothCondition_2 x → ∀ c : Fin n → ℤ, arithmeticRoth_11 ν c = 1 →
        arithmeticRoth_11 (fun j => arithmeticRoth_11 x (B j)) c = 1

def ArithmeticRothCondition_12 : Prop :=
  ∀ (n : ℕ) (ν z : Fin n → ℂ), ArithmeticRothCondition_2 ν → ArithmeticRothCondition_2 z →
    (∀ c : Fin n → ℤ, arithmeticRoth_11 ν c = 1 → arithmeticRoth_11 z c = 1) →
    ∀ k κ : ℕ, 0 < k → 0 < κ →
    (∀ c : Fin n → ℤ, (∀ j, |c j| ≤ arithmeticRoth_28 n k) → arithmeticRoth_11 ν c ≠ 1 →
      1 / (κ : ℝ) ≤ ‖arithmeticRoth_11 ν c - 1‖) →
    ∀ N₀ : ℕ, ∃ q : ℕ, N₀ ≤ q ∧ q < N₀ + arithmeticRoth_35 n k κ ∧
      ∀ j, ‖ν j ^ q - z j‖ < 1 / (k : ℝ)

def ArithmeticRothCondition_32 : Prop :=
  ∀ (s m : ℕ) (c : Fin m → ℂ) (e : Fin m → Fin s → ℤ),
    (∀ x, ArithmeticRothCondition_2 x → (arithmeticRoth_16 c e x).im = 0) → ∀ (D : ℕ) (t : ℝ), 0 < t →
    ∃ x : Fin s → ℂ, ArithmeticRothCondition_2 x ∧
      (∀ y, ArithmeticRothCondition_2 y → (arithmeticRoth_16 c e x).re + t * arithmeticRoth_43 D x ≤
        (arithmeticRoth_16 c e y).re + t * arithmeticRoth_43 D y) ∧
      ∀ j, x j ^ (D : ℤ) - x j ^ (-(D : ℤ)) =
        -(1 / (t * D)) * ∑ i, (e i j : ℂ) * c i * arithmeticRoth_11 x (e i)

def NumberFieldPolynomialCondition_7 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (σ : K →+* ℂ) (p : Polynomial K) (h : ℕ), p ≠ 0 →
    (∀ i, formHeightInProof (p.coeff i) ≤ h) → ∀ y : ℂ, y ≠ 0 → (p.map σ).eval y = 0 →
    1 / (((p.natDegree : ℝ) + 1) * 3 ^ (2 * Module.finrank ℚ K * h)) ≤ ‖y‖

end Arithmetic.Roth.Subspace
