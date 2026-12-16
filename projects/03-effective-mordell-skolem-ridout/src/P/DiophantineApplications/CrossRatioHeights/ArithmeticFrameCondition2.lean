module
public import P.DiophantineApplications.CrossRatioHeights.ArithmeticFrameCondition

@[expose] public section

noncomputable section
namespace Arithmetic.SuperellipticCurves.Frame.HyperbolicUniformPointsCondition
open Polynomial NumberField Height Module Arithmetic.SuperellipticCurves.Frame

def EvalTaylorCondition : Prop := ∀ (K : Type) [Field K] {M : ℕ} (e : Fin M → K) (t : K), (∀ j, e j ≠ t) →
  evalTaylor_2 (∏ j, (X - C (e j))) t = ∏ j, (X - C (1 / (e j - t)))

def NumberFieldInjectiveCondition_19 : Prop := ∀ M : ℕ, 3 ≤ M → ∃ A : ℝ, ∀ (L : Type) [Field L] [NumberField L] (e : Fin M → L),
  Function.Injective e → (∀ j, e j ≠ 0) → (∀ j, e j ≠ 1) → ∀ η : ℝ,
    logHeightNatDegree (∏ j, (X - C (e j))) ≤ η → evalTaylor (∏ j, (X - C (e j))) 0 ≤ η →
      evalTaylor (∏ j, (X - C (e j))) 1 ≤ η →
        (∀ j, logHeight₁ (e j) ≤ A * (finrank ℚ L + η)) ∧
          ∀ t : L, (∀ j, e j ≠ t) → logHeight₁ t ≤ A * (finrank ℚ L + η + evalTaylor (∏ j, (X - C (e j))) t)

def ArithmeticFrameCondition_7 : Prop := NumberFieldMonicCondition_2 → EvalTaylorCondition → NumberFieldInjectiveCondition_19

def NumberFieldLogHeightCondition_6 : Prop := ∀ (L : Type) [Field L] [NumberField L] {M : ℕ} (e : Fin M → L) (i : ℕ),
  logHeight₁ ((∏ j, (X - C (e j))).coeff i) ≤ ∑ j, logHeight₁ (e j) + M * finrank ℚ L * Real.log 2

def NumberFieldMonicCondition_4 : Prop := ∀ (F : Type) [Field F] [NumberField F] (f : F[X]), f.Monic → f.Separable →
  ∃ (L : Type) (_ : Field L) (_ : NumberField L) (_ : Algebra F L) (e : Fin f.natDegree → L),
    Function.Injective e ∧ f.map (algebraMap F L) = ∏ j, (X - C (e j))

def ArithmeticFrameCondition : Prop :=
  NumberFieldInjectiveCondition_19 → NumberFieldLogHeightCondition_6 → NumberFieldHeightCondition_3 → NumberFieldAlgebraMapCondition_7 → NumberFieldMonicCondition_4 → NumberFieldMonicCondition_3

end Arithmetic.SuperellipticCurves.Frame.HyperbolicUniformPointsCondition
