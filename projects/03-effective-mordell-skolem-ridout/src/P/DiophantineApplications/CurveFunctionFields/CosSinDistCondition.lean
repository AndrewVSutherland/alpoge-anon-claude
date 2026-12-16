module
public import P.DiophantineApplications.CurveFunctionFields.Genus
public import P.EffectiveFaltingsCosets.IntegralSpecialisations.Point

@[expose] public section

noncomputable section
namespace Arithmetic.CurveFunctionFields
open NumberField Height Module

def IdealMvPolynomialCutMoveData (F K : Type) [Field F] [Field K] [Algebra F K] (n : ℕ) (t y : K) (c : Fin (n + 1) × Fin (n + 1) → F) :
    Prop :=
  Transcendental F t ∧ IntermediateField.adjoin F {t, y} = ⊤ ∧ c ≠ 0 ∧
    ∑ p, algebraMap F K (c p) * t ^ (p.1 : ℕ) * y ^ (p.2 : ℕ) = 0

def MvPolynomialAlgebraicClosure (F K : Type) [Field F] [NumberField F] [Field K] [Algebra F K] (n : ℕ) (h : ℝ) : Prop :=
  ∃ (t y : K) (c : Fin (n + 1) × Fin (n + 1) → F), IdealMvPolynomialCutMoveData F K n t y c ∧ logHeight c ≤ h

def NumberFieldWeierstrassCurveCondition_5 : Prop := ∀ g : ℕ, 2 ≤ g → ∀ (F : Type) [Field F] [NumberField F], ∃ B : ℕ,
  ∀ (K : Type) [Field K] [Algebra F K], IntermediateFieldTrdegClosedTrdeg F K → genusImpl F K = g → (valuationSubringInProof_22 F K).encard ≤ B

def NumberFieldSmoothCurveCondition_7 : Prop := ∀ g : ℕ, 2 ≤ g → ∃ N n : ℕ, ∀ d : ℕ, ∃ C : ℝ, ∀ (F : Type) [Field F] [NumberField F],
  finrank ℚ F = d → ∀ (K : Type) [Field K] [Algebra F K], IntermediateFieldTrdegClosedTrdeg F K → genusImpl F K = g →
    (N : ℕ∞) < (valuationSubringInProof_22 F K).encard → MvPolynomialAlgebraicClosure F K n (C * (1 + Real.log |(discr F : ℝ)|))

def NumberFieldFinrankCondition_3 : Prop := ∀ g : ℕ, 2 ≤ g → ∀ d : ℕ, ∃ B : ℕ, ∀ (F : Type) [Field F] [NumberField F],
  finrank ℚ F = d → ∀ (K : Type) [Field K] [Algebra F K], IntermediateFieldTrdegClosedTrdeg F K → genusImpl F K = g →
    (valuationSubringInProof_22 F K).encard ≤ B

def ArithmeticCondition_14 (𝒟 : Set ℕ) : Prop := Arithmetic.V.PairNumberFieldCondition_2 𝒟 fun C L => C * (1 + L)

def CosSinDistCondition : Prop := ∀ d : ℕ, Arithmetic.V.PairNumberFieldCondition_2 {d} fun C L => L + C

end Arithmetic.CurveFunctionFields
