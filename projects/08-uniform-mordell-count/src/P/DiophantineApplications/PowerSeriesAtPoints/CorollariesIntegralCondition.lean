module
public import P.DiophantineApplications.CurveFunctionFields.IsModel
public import P.DiophantineApplications.AbcStatementSettings.CorollariesCondition

@[expose] public section

noncomputable section
namespace Corollaries.Curves
open NumberField Module Polynomial Arithmetic.V.EffectiveForm Corollaries.ModelValuationSubringFieldAdjoinData

def NumberFieldGenusCondition_2 (G : ℕ → ℕ) : Prop := ∀ (F : Type) [Field F] [NumberField F] (K : Type) [Field K] [Algebra F K],
  IsCurveFunctionField F K → 2 ≤ functionFieldGenus F K → (pointsImpl F K).encard ≤ G (functionFieldGenus F K + finrank ℚ F)

def NumberFieldGenusCondition_4 (G : ℕ → ℕ) : Prop := ∀ (F : Type) [Field F] [NumberField F] (K : Type) [Field K] [Algebra F K],
  IsCurveFunctionField F K → 2 ≤ functionFieldGenus F K → G (functionFieldGenus F K) < (pointsImpl F K).encard →
    ∃ (P : F[X][X]) (t y : K), IsModel P t y ∧ DegreeLe P (G (functionFieldGenus F K)) ∧
      height P ≤ G (functionFieldGenus F K + finrank ℚ F) * (1 + Real.log |(discr F : ℝ)|)

def NumberFieldGenusCondition (G : ℕ → ℕ) : Prop := ∀ (n : ℕ) (F : Type) [Field F] [NumberField F] (K : Type) [Field K]
  [Algebra F K] (P : F[X][X]) (t y : K), IsCurveFunctionField F K → 2 ≤ functionFieldGenus F K → IsModel P t y → DegreeLe P n → P.IsPrimitive →
    {p : F × F | P.evalEval p.1 p.2 = 0}.encard ≤ G (n + finrank ℚ F)

def NumberFieldIntermediateField (G : ℕ → ℕ) : Prop := ∀ (F : Type) [Field F] [NumberField F],
  (∀ (T : Set F) (H : ℝ), IntermediateField.adjoin ℚ T = ⊤ → 0 ≤ H → (∀ x ∈ T, AbcStatement.ht x ≤ H) →
    Real.log |(discr F : ℝ)| ≤ G (finrank ℚ F) * (1 + H)) ∧
  ∀ H : ℕ, {x : F | AbcStatement.ht x ≤ H}.encard ≤ G (finrank ℚ F + H)

def LiftCondition_37 : Prop := ∀ G G' : ℕ → ℕ, Lift G G' → NumberFieldIntermediateField G'

def CorollariesIntegralCondition : Prop := ∀ G G' : ℕ → ℕ, ClosedConditionDimCondition 5 G G' →
  (CorollariesCondition_4 G → NumberFieldGenusCondition_4 G') ∧ (CorollariesCondition_5 G → NumberFieldGenusCondition_2 G' ∧ NumberFieldGenusCondition G')

end Corollaries.Curves
