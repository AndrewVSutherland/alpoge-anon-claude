module
public import P.DiophantineApplications.CurveFunctionFields.Genus

@[expose] public section

noncomputable section
namespace Arithmetic.CurveFunctionFields
open Module

def TranscendentalValuationCondition : Prop := ∀ (F K : Type) [Field F] [Field K] [Algebra F K], IntermediateFieldTrdegClosedTrdeg F K →
  ∀ t : K, Transcendental F t → ∀ a : F,
    {O ∈ valuationSubringInProof_22 F K | t ∈ O ∧ O.valuation (t - algebraMap F K a) < 1}.encard ≤
      finrank (IntermediateField.adjoin F {t}) K

def ValuationSubringValuationCondition_11 : Prop := ∀ (K : Type) [Field K] (r : ℕ) (O : Fin r → ValuationSubring K),
  (∀ i j, i ≠ j → ¬ O i ≤ O j) → ∀ i, ∃ x : K, (O i).valuation (x - 1) < 1 ∧ ∀ j, j ≠ i → (O j).valuation x < 1

def ValuationSubringCondition_17 : Prop := ∀ (F K : Type) [Field F] [Field K] [Algebra F K], IntermediateFieldTrdegClosedTrdeg F K →
  ∀ O O' : ValuationSubring K, O ∈ valuationSubringInProof_22 F K → O' ∈ valuationSubringInProof_22 F K → O ≤ O' → O = O'

def ArithmeticCondition_132 : Prop := ValuationSubringValuationCondition_11 → ValuationSubringCondition_17 → TranscendentalValuationCondition

end Arithmetic.CurveFunctionFields
