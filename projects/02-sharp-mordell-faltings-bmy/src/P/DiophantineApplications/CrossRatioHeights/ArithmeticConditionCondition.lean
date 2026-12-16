module
public import P.DiophantineApplications.CrossRatioHeights.Choice
public import P.DiophantineApplications.CrossRatioHeights.EncardCondition

@[expose] public section

noncomputable section

namespace Arithmetic.PreperiodicPoints

open NumberField Height IsDedekindDomain Real Module MvPolynomial

def ArithmeticCondition_318 : Prop :=
  ∀ (F : Type) [Field F] (δ : ℕ) (f g h : MvPolynomialIsHomogeneousAlgebraic_2 F δ) (M N : GL (Fin 2) F), f.ClosedConditionDimCondition_2 g M → g.ClosedConditionDimCondition_2 h N → f.ClosedConditionDimCondition_2 h (N * M)

def MatrixMulVecCondition_3 : Prop :=
  ∀ (F : Type) [Field F] (δ : ℕ) (f g : MvPolynomialIsHomogeneousAlgebraic_2 F δ) (M : GL (Fin 2) F), f.ClosedConditionDimCondition_2 g M →
    ∀ x, g.LiftCondition_2 ((M : Matrix (Fin 2) (Fin 2) F).mulVec x) ↔ f.LiftCondition_2 x

def ArithmeticCondition_136 : Prop :=
  ∀ (F : Type) [Field F] (δ : ℕ) (f g : MvPolynomialIsHomogeneousAlgebraic_2 F δ) (M : GL (Fin 2) F) (B : ℕ), f.ClosedConditionDimCondition_2 g M → (g.ProjectivizationLiftCondition B ↔ f.ProjectivizationLiftCondition B)

def ArithmeticConditionCondition_68 : Prop := MatrixMulVecCondition_3 → LiftConditionCondition → ArithmeticCondition_136

def ArithmeticCondition_242 : Prop := ∀ (F : Type) [Field F] (δ : ℕ) (f : MvPolynomialIsHomogeneousAlgebraic_2 F δ) (M : GL (Fin 2) F), ∃ g : MvPolynomialIsHomogeneousAlgebraic_2 F δ, f.ClosedConditionDimCondition_2 g M

def LiftConditionCondition_14 : Prop :=
  ∀ (F : Type) [Field F] (δ : ℕ) (f : MvPolynomialIsHomogeneousAlgebraic_2 F δ) (a b c : Fin 2 → F), f.LiftCondition_2 a → f.LiftCondition_2 b →
    f.LiftCondition_2 c → mLeLog a b ≠ 0 → mLeLog a c ≠ 0 → mLeLog b c ≠ 0 →
      ∃ (g : MvPolynomialIsHomogeneousAlgebraic_2 F δ) (M : GL (Fin 2) F), f.ClosedConditionDimCondition_2 g M ∧ g.TagMatrixIccData

def ArithmeticConditionCondition_88 : Prop := ArithmeticCondition_242 → MatrixMulVecCondition_3 → LiftConditionCondition → LiftConditionCondition_14

end Arithmetic.PreperiodicPoints
