module
public import P.DiophantineApplications.BoundedHeightCurvePoints.InjectiveConditionCondition2

@[expose] public section

noncomputable section

namespace Arithmetic.HomogenizeDiscrTheory

open Polynomial Real ComplexConjugate

def CharZeroNatDegreeCondition : Prop :=
  ∀ (K : Type) [Field K] [CharZero K] (p : ℤ[X]) (n : ℕ) (α : Fin n → K), p.natDegree = n →
    p.discr ≠ 0 → AlgebraMapLeadingCoeffCondition p α → Function.Injective α

def InjectiveEquivCondition : Prop :=
  ∀ (p : ℤ[X]) (n : ℕ) (α : Fin n → ℂ), p ≠ 0 → AlgebraMapLeadingCoeffCondition p α → Function.Injective α →
    ∃ σ : Equiv.Perm (Fin n), ∀ i, α (σ i) = conj (α i)

def EquivPermCondition_12 : Prop :=
  ∀ (n : ℕ) (α : Fin n → ℂ) (σ : Equiv.Perm (Fin n)) (M : ℝ), 3 ≤ n → 0 ≤ M →
    Function.Injective α → (∀ i, α (σ i) = conj (α i)) →
    (∀ i j k l : Fin n, i ≠ j → i ≠ k → i ≠ l → j ≠ k → j ≠ l → k ≠ l →
      ‖formInProof_3 (α i) (α j) (α k) (α l)‖ ≤ exp M) →
    ∃ (c : Fin n → ℝ) (s : ℝ), 0 < s ∧ (∀ i, 0 < c i) ∧ (∀ i, c (σ i) = c i) ∧
      ∀ i j, i ≠ j → exp (-2 * M) ≤ s * arithmeticAllDegreesForm_10 α c i j ∧ s * arithmeticAllDegreesForm_10 α c i j ≤ exp (2 * M)

def EquivPermCondition_14 : Prop :=
  ∀ (n : ℕ) (α : Fin n → ℂ) (σ : Equiv.Perm (Fin n)) (c : Fin n → ℝ) (E : ℝ),
    (∀ i, α (σ i) = conj (α i)) → (∀ i, 0 < c i) → (∀ i, c (σ i) = c i) → 0 ≤ E →
      (∀ i j, i ≠ j → arithmeticAllDegreesForm_10 α c i j ≤ E) → arithmeticInProof_167 α c ≤ (n : ℝ) ^ 2 * E

def NatDegreeDiscrCondition_9 : Prop :=
  ∀ (p : ℤ[X]) (n : ℕ) (α : Fin n → ℂ) (M : ℝ), 3 ≤ n → p.natDegree = n → p.discr ≠ 0 →
    AlgebraMapLeadingCoeffCondition p α → 0 ≤ M →
    (∀ i j k l : Fin n, i ≠ j → i ≠ k → i ≠ l → j ≠ k → j ≠ l → k ≠ l →
      ‖formInProof_3 (α i) (α j) (α k) (α l)‖ ≤ exp M) →
    ∃ q : ℤ[X], q.natDegree ≤ n ∧ MatrixIsUnitCondition_5 n p q ∧ (heightImpl q : ℝ) ≤ expInProof_65 n M p.discr

def InjectiveConditionCondition : Prop :=
  NatDegreeDiscrCondition_8 → CharZeroNatDegreeCondition → InjectiveEquivCondition → EquivPermCondition_12 → EquivPermCondition_14 → InjectiveCondition_7 →
    NatDegreeDiscrCondition_9

end Arithmetic.HomogenizeDiscrTheory
