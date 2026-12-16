module
public import P.DiophantineApplications.CrossRatioHeights.Choice
public import P.DiophantineApplications.CrossRatioHeights.EncardCondition
public import P.DiophantineApplications.CrossRatioHeights.ArithmeticConditionCondition
public import P.DiophantineApplications.CrossRatioHeights.ArithmeticCondition2

@[expose] public section

noncomputable section

namespace Arithmetic.PreperiodicPoints

open NumberField Height IsDedekindDomain Real Module MvPolynomial

def NumberFieldSizeCondition_2 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (δ : ℕ) (X : ℝ), {s : ℝ | s ≤ X ∧ ∃ g : MvPolynomialIsHomogeneousAlgebraic_2 F δ, g.size = s}.Finite

def NumberFieldSizeConditionCondition : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (δ : ℕ) (f : MvPolynomialIsHomogeneousAlgebraic_2 F δ), ¬ f.ProjectivizationLiftCondition 2 →
    ∃ (g : MvPolynomialIsHomogeneousAlgebraic_2 F δ) (M : GL (Fin 2) F), f.ClosedConditionDimCondition_2 g M ∧ SizeCondition_4 g

def ArithmeticConditionCondition_96 : Prop := NumberFieldSizeCondition_2 → LiftConditionCondition_14 → ArithmeticCondition_318 → NumberFieldSizeConditionCondition

def ArithmeticConditionCondition_94 : Prop := ArithmeticCondition_136 → NumberFieldSizeConditionCondition → NumberFieldSizeConditionCondition_3

end Arithmetic.PreperiodicPoints
