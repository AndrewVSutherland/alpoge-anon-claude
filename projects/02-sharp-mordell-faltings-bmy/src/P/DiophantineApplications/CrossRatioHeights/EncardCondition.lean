module
public import P.DiophantineApplications.CrossRatioHeights.Choice

@[expose] public section

noncomputable section

namespace Arithmetic.PreperiodicPoints

open MvPolynomial

def LiftCondition_231 : Prop :=
  ∀ (F : Type) [Field F] (δ : ℕ) (f : MvPolynomialIsHomogeneousAlgebraic_2 F δ) (a : F) (x : Fin 2 → F), f.lift (a • x) = a ^ δ • f.lift x

def LiftCondition_113 : Prop :=
  ∀ (F : Type) [Field F] (δ : ℕ) (f : MvPolynomialIsHomogeneousAlgebraic_2 F δ) (x : Fin 2 → F), x ≠ 0 → f.lift x ≠ 0

def LiftConditionCondition : Prop :=
  ∀ (F : Type) [Field F] (δ : ℕ) (f : MvPolynomialIsHomogeneousAlgebraic_2 F δ) (a : F) (x : Fin 2 → F), a ≠ 0 →
    (f.LiftCondition_2 (a • x) ↔ f.LiftCondition_2 x)

def LiftCondition_118 : Prop :=
  ∀ (F : Type) [Field F] (δ : ℕ) (f : MvPolynomialIsHomogeneousAlgebraic_2 F δ) (x : Fin 2 → F), f.LiftCondition_2 x → f.LiftCondition_2 (f.lift x)

def EncardCondition_4 : Prop :=
  ∀ (F : Type) [Field F] (δ : ℕ) (f : MvPolynomialIsHomogeneousAlgebraic_2 F δ) (S : Set F) (B : ℕ),
    {t : F | f.LiftCondition_2 ![t, 1]} ⊆ S → S.encard ≤ B → f.ProjectivizationLiftCondition (B + 1)

end Arithmetic.PreperiodicPoints
