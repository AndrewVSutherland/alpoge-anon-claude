module
public import P.DiophantineApplications.CrossRatioHeights.Choice
public import P.DiophantineApplications.CrossRatioHeights.EncardCondition

@[expose] public section

noncomputable section

namespace Arithmetic.PreperiodicPoints

open NumberField Height IsDedekindDomain Real Module MvPolynomial

def MvPolynomialIsHomogeneousCondition_75 : Prop :=
  ∀ (F : Type) [Field F] (n : ℕ) (D : MvPolynomial (Fin 2) F), D.IsHomogeneous n → ∀ x : Fin (n + 1) → Fin 2 → F,
    FormCondition x → (∀ k, eval (x k) D = 0) → D = 0

def IsRelPrimeFormCondition : Prop := ∀ (F : Type) [Field F] (δ : ℕ) (f : MvPolynomialIsHomogeneousAlgebraic_2 F δ), IsRelPrime (f.form 0) (f.form 1)

def MvPolynomialIsHomogeneousCondition_74 : Prop :=
  ∀ (F : Type) [Field F] (δ : ℕ) (f : MvPolynomialIsHomogeneousAlgebraic_2 F δ) (P₀ P₁ : MvPolynomial (Fin 2) F), P₀.IsHomogeneous δ →
    P₁.IsHomogeneous δ → P₀ * f.form 1 = P₁ * f.form 0 → ∃ a : F, P₀ = C a * f.form 0 ∧ P₁ = C a * f.form 1

def ArithmeticCondition_584 : Prop := IsRelPrimeFormCondition → MvPolynomialIsHomogeneousCondition_74

def SubfieldMatrixCondition_6 : Prop :=
  ∀ (F : Type) [Field F] (E : Subfield F) (m n : ℕ) (A : Matrix (Fin m) (Fin n) E) (v : Fin n → F), v ≠ 0 →
    (A.map (E.subtype : E →+* F)).mulVec v = 0 → (∀ w, (A.map (E.subtype : E →+* F)).mulVec w = 0 → ∃ a : F, w = a • v) →
      ∃ c : F, c ≠ 0 ∧ ∀ i, c * v i ∈ E

def SubfieldLiftConditionCondition : Prop :=
  ∀ (F : Type) [Field F] (E : Subfield F) (δ : ℕ) (f : MvPolynomialIsHomogeneousAlgebraic_2 F δ), (∀ t : F, f.LiftCondition_2 ![t, 1] → t ∈ E) →
    ¬ f.ProjectivizationLiftCondition (2 * δ + 2) → ∃ c : F, c ≠ 0 ∧ ∀ e m, c * (f.form e).coeff m ∈ E

def LiftConditionCondition_24 : Prop :=
  LiftCondition_113 → LiftCondition_118 → MvPolynomialIsHomogeneousCondition_75 → MvPolynomialIsHomogeneousCondition_74 → SubfieldMatrixCondition_6 → SubfieldLiftConditionCondition

end Arithmetic.PreperiodicPoints
