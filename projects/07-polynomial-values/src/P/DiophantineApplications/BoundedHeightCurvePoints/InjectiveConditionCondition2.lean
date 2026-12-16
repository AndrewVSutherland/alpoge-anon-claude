module
public import P.AbcPolynomialMethod.AbcStatements.Height

@[expose] public section

noncomputable section

namespace Arithmetic.HomogenizeDiscrTheory

open Polynomial Real

def CharZeroDiscrCondition : Prop :=
  ∀ (K : Type) [Field K] [CharZero K] (p : ℤ[X]) (n : ℕ) (α : Fin n → K), p ≠ 0 → AlgebraMapLeadingCoeffCondition p α →
    (p.discr : K) = (p.leadingCoeff : K) ^ (2 * n - 2) * ∏ i, ∏ j ∈ Finset.Ioi i, (α i - α j) ^ 2

def MatrixNatDegreeCondition_3 : Prop :=
  ∀ (γ : Matrix (Fin 2) (Fin 2) ℤ) (n : ℕ) (p : ℤ[X]), p.natDegree ≤ n →
    ∃ q : ℤ[X], q.natDegree ≤ n ∧ mvPolynomialInProof_446 γ n p = q.homogenize n

def MatrixNatDegreeCondition_2 : Prop :=
  ∀ (p : ℤ[X]) (n : ℕ) (α : Fin n → ℂ) (γ : Matrix (Fin 2) (Fin 2) ℤ) (q : ℤ[X]),
    p ≠ 0 → AlgebraMapLeadingCoeffCondition p α → q.natDegree ≤ n → mvPolynomialInProof_446 γ n p = q.homogenize n →
      (heightImpl q : ℝ) ≤ |(p.leadingCoeff : ℝ)| *
        ∏ i, (‖(γ 0 0 : ℂ) - α i * γ 1 0‖ + ‖(γ 0 1 : ℂ) - α i * γ 1 1‖)

def MatrixDetCondition_23 : Prop :=
  ∀ A B C : ℝ, 0 < A → 0 < 4 * A * C - B ^ 2 →
    ∃ γ : Matrix (Fin 2) (Fin 2) ℤ, γ.det = 1 ∧
      A * (γ 0 0 : ℝ) ^ 2 + B * γ 0 0 * γ 1 0 + C * (γ 1 0 : ℝ) ^ 2 ≤
        A * (γ 0 1 : ℝ) ^ 2 + B * γ 0 1 * γ 1 1 + C * (γ 1 1 : ℝ) ^ 2 ∧
      (A * (γ 0 0 : ℝ) ^ 2 + B * γ 0 0 * γ 1 0 + C * (γ 1 0 : ℝ) ^ 2) *
          (A * (γ 0 1 : ℝ) ^ 2 + B * γ 0 1 * γ 1 1 + C * (γ 1 1 : ℝ) ^ 2) ≤
        4 / 3 * (A * C - B ^ 2 / 4)

def ArithmeticCondition_616 : Prop :=
  ∀ (n : ℕ) (α : Fin n → ℂ) (c : Fin n → ℝ) (x y : ℝ),
    arithmeticInProof_114 α c x y = (∑ i, c i) * x ^ 2 + (-2 * ∑ i, c i * (α i).re) * x * y +
      (∑ i, c i * ‖α i‖ ^ 2) * y ^ 2

def InjectiveCondition_7 : Prop :=
  ∀ (n : ℕ) (α : Fin n → ℂ) (c : Fin n → ℝ), 2 ≤ n → Function.Injective α → (∀ i, 0 < c i) →
    0 < arithmeticInProof_167 α c

def MatrixNatDegreeCondition : Prop :=
  ∀ (p : ℤ[X]) (n : ℕ) (α : Fin n → ℂ) (c : Fin n → ℝ) (γ : Matrix (Fin 2) (Fin 2) ℤ),
    2 ≤ n → p.natDegree = n → p.discr ≠ 0 → AlgebraMapLeadingCoeffCondition p α → (∀ i, 0 < c i) → IsUnit γ.det →
      arithmeticInProof_114 α c (γ 0 0) (γ 1 0) ≤ arithmeticInProof_114 α c (γ 0 1) (γ 1 1) →
        1 ≤ (p.leadingCoeff : ℝ) ^ 2 * (∏ i, (c i)⁻¹) * arithmeticInProof_114 α c (γ 0 0) (γ 1 0) ^ (n - 1) *
          arithmeticInProof_114 α c (γ 0 1) (γ 1 1)

def ArithmeticCondition_640 : Prop :=
  ∀ (n : ℕ) (α : Fin n → ℂ) (c : Fin n → ℝ) (u₀ u₁ w₀ w₁ : ℝ), 1 ≤ n → (∀ i, 0 < c i) →
    ∏ i, (c i * (‖(u₀ : ℂ) - α i * u₁‖ + ‖(w₀ : ℂ) - α i * w₁‖) ^ 2) ≤
      (2 * (arithmeticInProof_114 α c u₀ u₁ + arithmeticInProof_114 α c w₀ w₁) / n) ^ n

def NatDegreeDiscrCondition_8 : Prop :=
  ∀ (p : ℤ[X]) (n : ℕ) (α : Fin n → ℂ) (c : Fin n → ℝ), 3 ≤ n → p.natDegree = n → p.discr ≠ 0 →
    AlgebraMapLeadingCoeffCondition p α → (∀ i, 0 < c i) →
      ∃ q : ℤ[X], q.natDegree ≤ n ∧ MatrixIsUnitCondition_5 n p q ∧
        (heightImpl q : ℝ) ≤ 3 ^ n * (|(p.discr : ℝ)| * ioiInProof_5 α c) ^ (1 / ((n : ℝ) - 2))

def InjectiveConditionCondition_2 : Prop :=
  CharZeroDiscrCondition → MatrixNatDegreeCondition_3 → MatrixNatDegreeCondition_2 → MatrixDetCondition_23 → ArithmeticCondition_616 →
    InjectiveCondition_7 → MatrixNatDegreeCondition → ArithmeticCondition_640 → NatDegreeDiscrCondition_8

end Arithmetic.HomogenizeDiscrTheory
