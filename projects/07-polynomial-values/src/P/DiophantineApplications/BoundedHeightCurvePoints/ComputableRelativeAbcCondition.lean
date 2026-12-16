module
public import P.DiophantineApplications.BoundedHeightCurvePoints.InjectiveConditionCondition

@[expose] public section

noncomputable section

namespace Arithmetic.HomogenizeDiscrTheory

open Polynomial Real Module NumberField IsDedekindDomain AbcStatement

def NumberFieldHeightOneSpectrum_128 : Prop :=
  ∀ (L : Type) [Field L] [NumberField L] (p : ℤ[X]) (n : ℕ) (α : Fin n → L)
    (v : HeightOneSpectrum (𝓞 L)) (i j k l : Fin n), p ≠ 0 → AlgebraMapLeadingCoeffCondition p α →
    v.valuation L (p.discr : L) = 1 → i ≠ j → i ≠ k → i ≠ l → j ≠ k → j ≠ l → k ≠ l →
      v.valuation L (formInProof_3 (α i) (α j) (α k) (α l)) = 1 ∧
        v.valuation L (formInProof_3 (α i) (α j) (α k) (α l) - 1) = 1

def NumberFieldHeightOneSpectrum_102 : Prop :=
  ∀ (L : Type) [Field L] [NumberField L] (D : ℤ) (x : L), D ≠ 0 →
    (∀ v : HeightOneSpectrum (𝓞 L), v.valuation L (D : L) = 1 →
      v.valuation L x = 1 ∧ v.valuation L (x - 1) = 1) →
    logarithmicRadical x ≤ log |(D : ℝ)|

def NumberFieldLogCondition_20 : Prop :=
  ∀ (L : Type) [Field L] [NumberField L] (σ : L →+* ℂ) (x : L),
    log ‖σ x‖ ≤ finrank ℚ L * ht x

def NatDegreeNumberFieldCondition : Prop :=
  ∀ (p : ℤ[X]) (n : ℕ), p.natDegree = n → 1 ≤ n →
    ∃ (L : Type) (_ : Field L) (_ : NumberField L) (α : Fin n → L) (σ : L →+* ℂ),
      AlgebraMapLeadingCoeffCondition p α ∧ IntermediateField.adjoin ℚ (Set.range α) = ⊤ ∧ finrank ℚ L ≤ n.factorial ∧
        AlgebraMapLeadingCoeffCondition p fun i => σ (α i)

def RelativeInequalityAtCondition_12 : Prop := ∀ (d : ℕ) (ε A A' : ℝ), RelativeInequalityAt d ε A → A ≤ A' → RelativeInequalityAt d ε A'

def NumberFieldInjectiveCondition_11 : Prop :=
  ∀ (n : ℕ) (A : ℝ), 3 ≤ n → 0 ≤ A → (∀ d, 1 ≤ d → d ≤ n.factorial → RelativeInequalityAt d 1 A) → NumberFieldDiscrCondition →
    ∀ p : ℤ[X], p.natDegree = n → p.discr ≠ 0 →
      ∃ α : Fin n → ℂ, AlgebraMapLeadingCoeffCondition p α ∧
        ∀ i j k l : Fin n, i ≠ j → i ≠ k → i ≠ l → j ≠ k → j ≠ l → k ≠ l →
          ‖formInProof_3 (α i) (α j) (α k) (α l)‖ ≤
            exp (n.factorial * (2 + A * n.factorial * (1 + 2 * log n.factorial)) *
              log |(p.discr : ℝ)| + n.factorial * A)

def ArithmeticCondition_600 : Prop :=
  NatDegreeNumberFieldCondition → CharZeroNatDegreeCondition → NumberFieldHeightOneSpectrum_128 → NumberFieldHeightOneSpectrum_102 → NumberFieldLogCondition_20 →
    NumberFieldInjectiveCondition_11

def FactorialLogCondition_3 : Prop :=
  ∀ (n : ℕ) (A : ℝ) (D : ℤ), 3 ≤ n → 0 ≤ A → D ≠ 0 →
    expInProof_65 n (n.factorial * (2 + A * n.factorial * (1 + 2 * log n.factorial)) *
      log |(D : ℝ)| + n.factorial * A) D ≤ expFactorial_2 n A * |(D : ℝ)| ^ factorialLog_2 n A

def FactorialRelativeInequalityAt_2 : Prop :=
  ∀ (n : ℕ) (A : ℝ), 3 ≤ n → 0 ≤ A → (∀ d, 1 ≤ d → d ≤ n.factorial → RelativeInequalityAt d 1 A) → NumberFieldDiscrCondition →
    NatDegreeDiscrCondition_7 n (expFactorial_2 n A) (factorialLog_2 n A)

def ArithmeticCondition_671 : Prop := NatDegreeDiscrCondition_9 → NumberFieldInjectiveCondition_11 → FactorialLogCondition_3 → FactorialRelativeInequalityAt_2

def ArithmeticCondition_660 : Prop := NatDegreeDiscrCondition_7 2 1 1

def ArithmeticCondition_609 : Prop :=
  ∀ (n : ℕ) (C e C' e' : ℝ), NatDegreeDiscrCondition_7 n C e → 0 ≤ C → C ≤ C' → e ≤ e' → NatDegreeDiscrCondition_7 n C' e'

def UniformCondition_21 : Prop :=
  ArithmeticCondition_660 → RelativeInequalityAtCondition_12 → FactorialRelativeInequalityAt_2 → UniformImpl → NumberFieldDiscrCondition → ArithmeticCondition_367

def ComputableRelativeAbcCondition : Prop :=
  ArithmeticCondition_660 → RelativeInequalityAtCondition_12 → ArithmeticCondition_609 → FactorialRelativeInequalityAt_2 → ComputableRelativeAbc → NumberFieldDiscrCondition →
    ComputableCondition_122

end Arithmetic.HomogenizeDiscrTheory
