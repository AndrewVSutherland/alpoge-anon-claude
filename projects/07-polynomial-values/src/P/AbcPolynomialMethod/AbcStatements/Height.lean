module
public import P.AbcPolynomialMethod.AbcStatements.NaturalAndRelativeAbc

@[expose] public section

noncomputable section

namespace Arithmetic.HomogenizeDiscrTheory

open Polynomial Real Module

def heightImpl (q : ℤ[X]) : ℕ := q.support.sup fun i => (q.coeff i).natAbs

def mvPolynomialInProof_446 (γ : Matrix (Fin 2) (Fin 2) ℤ) (n : ℕ) (q : ℤ[X]) : MvPolynomial (Fin 2) ℤ :=
  MvPolynomial.aeval (fun k : Fin 2 => MvPolynomial.C (γ k 0) * MvPolynomial.X 0 +
    MvPolynomial.C (γ k 1) * MvPolynomial.X 1) (q.homogenize n)

def MatrixIsUnitCondition_5 (n : ℕ) (p q : ℤ[X]) : Prop :=
  ∃ γ : Matrix (Fin 2) (Fin 2) ℤ, IsUnit γ.det ∧ mvPolynomialInProof_446 γ n p = q.homogenize n

def NatDegreeDiscrCondition_7 (n : ℕ) (C e : ℝ) : Prop :=
  ∀ p : ℤ[X], p.natDegree = n → p.discr ≠ 0 →
    ∃ q : ℤ[X], q.natDegree ≤ n ∧ MatrixIsUnitCondition_5 n p q ∧ (heightImpl q : ℝ) ≤ C * |(p.discr : ℝ)| ^ e

def ArithmeticCondition_367 : Prop := ∀ n : ℕ, 2 ≤ n → ∃ C e : ℝ, NatDegreeDiscrCondition_7 n C e

def ComputableCondition_122 : Prop :=
  ∃ C e : ℕ → ℕ, Computable C ∧ Computable e ∧ ∀ n : ℕ, 2 ≤ n → NatDegreeDiscrCondition_7 n (C n) (e n)

def AlgebraMapLeadingCoeffCondition {K : Type} [Field K] (p : ℤ[X]) {n : ℕ} (α : Fin n → K) : Prop :=
  p.map (Int.castRingHom K) = C (p.leadingCoeff : K) * ∏ i, (X - C (α i))

def formInProof_3 {K : Type} [Field K] (a b c d : K) : K := (a - c) * (b - d) / ((a - d) * (b - c))

def NumberFieldDiscrCondition : Prop :=
  ∀ (p : ℤ[X]) (n : ℕ) (L : Type) [Field L] [NumberField L] (α : Fin n → L),
    p ≠ 0 → p.discr ≠ 0 → AlgebraMapLeadingCoeffCondition p α → IntermediateField.adjoin ℚ (Set.range α) = ⊤ →
      log |(NumberField.discr L : ℝ)| ≤
        finrank ℚ L * (1 + 2 * log (finrank ℚ L)) * log |(p.discr : ℝ)|

def arithmeticInProof_114 {n : ℕ} (α : Fin n → ℂ) (c : Fin n → ℝ) (x y : ℝ) : ℝ :=
  ∑ i, c i * ‖(x : ℂ) - α i * y‖ ^ 2

def arithmeticInProof_167 {n : ℕ} (α : Fin n → ℂ) (c : Fin n → ℝ) : ℝ :=
  (∑ i, c i) * (∑ i, c i * ‖α i‖ ^ 2) - (∑ i, c i * (α i).re) ^ 2

def arithmeticAllDegreesForm_10 {n : ℕ} (α : Fin n → ℂ) (c : Fin n → ℝ) (i j : Fin n) : ℝ :=
  c i * c j * ‖α i - α j‖ ^ 2

def ioiInProof_5 {n : ℕ} (α : Fin n → ℂ) (c : Fin n → ℝ) : ℝ :=
  arithmeticInProof_167 α c ^ (n * (n - 1) / 2) / ∏ i, ∏ j ∈ Finset.Ioi i, arithmeticAllDegreesForm_10 α c i j

def expInProof_65 (n : ℕ) (M D : ℝ) : ℝ :=
  3 ^ n * (|D| * ((n : ℝ) ^ 2 * exp (4 * M)) ^ (n * (n - 1) / 2)) ^ (1 / ((n : ℝ) - 2))

def factorialLog_2 (n : ℕ) (A : ℝ) : ℝ :=
  2 * n * (n - 1) / ((n : ℝ) - 2) * (n.factorial * (2 + A * n.factorial * (1 + 2 * log n.factorial)))
    + 1 / ((n : ℝ) - 2)

def expFactorial_2 (n : ℕ) (A : ℝ) : ℝ :=
  3 ^ n * (n : ℝ) ^ ((n : ℝ) * (n - 1) / (n - 2)) *
    exp (2 * n * (n - 1) / ((n : ℝ) - 2) * (n.factorial * A))

end Arithmetic.HomogenizeDiscrTheory
