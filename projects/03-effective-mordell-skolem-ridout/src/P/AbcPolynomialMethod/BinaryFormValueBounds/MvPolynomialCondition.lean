module
public import P.AbcPolynomialMethod.BinaryFormValueBounds.LogSum

@[expose] public section

noncomputable section
namespace Arithmetic.Roth
open MvPolynomial

def SqrtCondition (n d : ℕ) (κ : ℝ) : Prop := IsRothExponentAdmissible n d κ ∨ (n = 2 ∧ Real.sqrt (2 * d) ≤ κ)

def AdmMvPolynomialCondition_4 (adm : ℕ → ℕ → ℝ → Prop) (C : ℕ → ℕ → ℕ → ℕ) : Prop :=
  ∀ n d t : ℕ, 2 ≤ n → 3 ≤ d → ∀ κ : ℝ, adm n d κ →
    ∀ F : MvPolynomial (Fin 2) ℤ, IsHomogeneousSquarefreeCondition d F → IsCoprimeLogCondition_2 n d κ (1 / ((t : ℝ) + 1)) (C n d t) F

def AdmMvPolynomialCondition_2 (adm : ℕ → ℕ → ℝ → Prop) (C : ℕ → ℕ → ℕ → ℕ) : Prop :=
  ∀ n d t : ℕ, 2 ≤ n → 3 ≤ d → ∀ κ : ℝ, adm n d κ →
    ∀ F : MvPolynomial (Fin 2) ℤ, IsHomogeneousSquarefreeCondition d F → PrimeIsCoprimeCondition_2 n d κ (1 / ((t : ℝ) + 1)) (C n d t) F

def AdmMvPolynomialCondition_3 (adm : ℕ → ℕ → ℝ → Prop) (C : ℕ → ℕ → ℕ → ℕ) : Prop :=
  ∀ n d t : ℕ, 2 ≤ n → 3 ≤ d → ∀ κ : ℝ, adm n d κ →
    ∀ F : MvPolynomial (Fin 2) ℤ, IsHomogeneousSquarefreeCondition d F → PrimeIsCoprimeCondition_3 n d κ (1 / ((t : ℝ) + 1)) (C n d t) F

def ComputableSqrtConditionCondition : Prop := ∃ C : ℕ × ℕ × ℕ → ℕ, Computable C ∧ AdmMvPolynomialCondition_4 SqrtCondition fun n d t => C (n, d, t)

def ComputableSqrtConditionCondition_2 : Prop := ∃ C : ℕ × ℕ × ℕ → ℕ, Computable C ∧ AdmMvPolynomialCondition_2 SqrtCondition fun n d t => C (n, d, t)

def ComputableSqrtConditionCondition_3 : Prop := ∃ C : ℕ × ℕ × ℕ → ℕ, Computable C ∧ AdmMvPolynomialCondition_3 SqrtCondition fun n d t => C (n, d, t)

def MvPolynomialCondition_25 (N C : ℕ → ℕ → ℕ) : Prop :=
  ∀ d t : ℕ, 3 ≤ d → ∀ F : MvPolynomial (Fin 2) ℤ, IsHomogeneousSquarefreeCondition d F →
    IsCoprimeLogCondition_2 (N d t) d 2 (1 / (2 * ((t : ℝ) + 1))) (C d t) F

def MvPolynomialCondition_16 (N C : ℕ → ℕ → ℕ) : Prop :=
  ∀ d t : ℕ, 3 ≤ d → ∀ F : MvPolynomial (Fin 2) ℤ, IsHomogeneousSquarefreeCondition d F →
    PrimeIsCoprimeCondition_2 (N d t) d 2 (1 / (2 * ((t : ℝ) + 1))) (C d t) F

theorem iffIff_18 (C : ℕ → ℕ → ℕ → ℕ) : MvPolynomialCondition_17 C ↔ AdmMvPolynomialCondition_4 RangeConditionSqrtCondition C := Iff.rfl

theorem iffIff_19 (C : ℕ → ℕ → ℕ → ℕ) : MvPolynomialCondition_15 C ↔ AdmMvPolynomialCondition_2 RangeConditionSqrtCondition C := Iff.rfl

theorem iffIff_28 (C : ℕ → ℕ → ℕ → ℕ) : MvPolynomialCondition_14 C ↔ AdmMvPolynomialCondition_3 RangeConditionSqrtCondition C := Iff.rfl

theorem sqrtConditionLeSub :
    SqrtCondition 40 3 (5 / 2) ∧ 2 * (1 / ((7 : ℕ) + 1 : ℝ)) ≤ (3 : ℕ) - (5 / 2 : ℝ) :=
  ⟨Or.inl ⟨by norm_num, by norm_num⟩, by norm_num⟩

end Arithmetic.Roth
