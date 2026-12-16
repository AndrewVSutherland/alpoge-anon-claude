module
public import P.DiophantineApplications.CrossRatioHeights.Choice
public import P.DiophantineApplications.CrossRatioHeights.EncardCondition
public import P.DiophantineApplications.CrossRatioHeights.ArithmeticConditionCondition
public import P.DiophantineApplications.CrossRatioHeights.ArithmeticConditionCondition2
public import P.DiophantineApplications.CrossRatioHeights.LiftConditionCondition
public import P.DiophantineApplications.CrossRatioHeights.NumberFieldFinrankCondition2

@[expose] public section

noncomputable section

namespace Arithmetic.PreperiodicPoints

open NumberField Height IsDedekindDomain Real Module MvPolynomial

def NumberFieldIntermediateField_23 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (E : IntermediateField ℚ F) (φ : InfinitePlace E → ℝ),
    ∑ v : InfinitePlace F, (v.mult : ℝ) * φ (v.comap (algebraMap E F)) = finrank E F * ∑ w : InfinitePlace E, (w.mult : ℝ) * φ w

def NumberFieldIntermediateField_14 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (E : IntermediateField ℚ F) (ι : Type) [Finite ι] (x : ι → E), x ≠ 0 →
    ∑ᶠ v : FinitePlace F, log (⨆ i, v.val (x i : F)) = finrank E F * ∑ᶠ w : FinitePlace E, log (⨆ i, w.val (x i))

def NumberFieldIntermediateField_9 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (E : IntermediateField ℚ F) (ι : Type) [Finite ι] (x : ι → E),
    logHeight (fun i => (x i : F)) = finrank E F * logHeight x

def ArithmeticCondition_397 : Prop := NumberFieldIntermediateField_23 → NumberFieldIntermediateField_14 → NumberFieldIntermediateField_9

def CharZeroIntermediateFieldCondition_42 : Prop :=
  ∀ (F : Type) [Field F] [CharZero F] (E : IntermediateField ℚ F) (δ : ℕ) (f : MvPolynomialIsHomogeneousAlgebraic_2 F δ) (c : F), c ≠ 0 →
    (∀ e m, c * (f.form e).coeff m ∈ E) → ∃ h : MvPolynomialIsHomogeneousAlgebraic_2 E δ, ∀ e, (h.form e).map (algebraMap E F) = C c * f.form e

def CharZeroIntermediateFieldCondition_39 : Prop :=
  ∀ (F : Type) [Field F] [CharZero F] (E : IntermediateField ℚ F) (δ : ℕ) (f : MvPolynomialIsHomogeneousAlgebraic_2 F δ) (h : MvPolynomialIsHomogeneousAlgebraic_2 E δ) (c : F),
    c ≠ 0 → (∀ e, (h.form e).map (algebraMap E F) = C c * f.form e) →
      ∀ x : Fin 2 → E, h.LiftCondition_2 x ↔ f.LiftCondition_2 (fun i => (x i : F))

def CharZeroIntermediateFieldCondition_36 : Prop :=
  ∀ (F : Type) [Field F] [CharZero F] (E : IntermediateField ℚ F) (δ : ℕ) (f : MvPolynomialIsHomogeneousAlgebraic_2 F δ) (h : MvPolynomialIsHomogeneousAlgebraic_2 E δ) (c : F),
    c ≠ 0 → (∀ e, (h.form e).map (algebraMap E F) = C c * f.form e) →
      (∀ t : F, f.LiftCondition_2 ![t, 1] → t ∈ E) → ∀ B, h.ProjectivizationLiftCondition B → f.ProjectivizationLiftCondition B

def ArithmeticCondition_556 : Prop := CharZeroIntermediateFieldCondition_39 → LiftConditionCondition → CharZeroIntermediateFieldCondition_36

def NumberFieldIntermediateField_12 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (δ : ℕ) (f : MvPolynomialIsHomogeneousAlgebraic_2 F δ) (c : F)
    (h : MvPolynomialIsHomogeneousAlgebraic_2 (IntermediateField.adjoin ℚ {t : F | f.LiftCondition_2 ![t, 1]}) δ),
    SizeCondition_4 f → c ≠ 0 → (∀ e, (h.form e).map (algebraMap _ F) = C c * f.form e) → h.SubMatrixLowRelEqCases

def ArithmeticConditionCondition_71 : Prop := CharZeroIntermediateFieldCondition_39 → ArithmeticCondition_242 → NumberFieldIntermediateField_9 → NumberFieldIntermediateField_12

def DepConditionLiouvilleCondition : Prop :=
  ArithmeticCondition_136 → NumberFieldSizeConditionCondition → SubfieldLiftConditionCondition → CharZeroIntermediateFieldCondition_42 → CharZeroIntermediateFieldCondition_36 → NumberFieldIntermediateField_12 → NumberFieldFinrankCondition

end Arithmetic.PreperiodicPoints
