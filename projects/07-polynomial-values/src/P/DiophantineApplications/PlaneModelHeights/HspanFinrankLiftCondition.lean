module
public import P.DiophantineApplications.PlaneModelHeights.LiftCondition

@[expose] public section

noncomputable section
namespace Corollaries.Curves
open NumberField Module Polynomial Arithmetic.V.EffectiveForm Corollaries.ModelValuationSubringFieldAdjoinData

def NumberFieldGenusCondition_7 (G : ℕ → ℕ) : Prop := ∀ (F : Type) [Field F] [NumberField F] (K : Type) [Field K]
  [Algebra F K], IsCurveFunctionField F K → 2 ≤ functionFieldGenus F K → G (functionFieldGenus F K) < (pointsImpl F K).encard →
    ∃ (P : F[X][X]) (t y : K), IsModel P t y ∧ DegreeLe P (12 * functionFieldGenus F K ^ 3) ∧
      height P ≤ G (functionFieldGenus F K + finrank ℚ F) * (1 + Real.log |(discr F : ℝ)|)

def HspanFinrankLiftCondition : Prop := NormedAddCommGroupInnerProduct_3 hspanFinrank → ∀ G G', Lift G G' → ErrNumberFieldCondition_2 G → ErrNumberFieldCondition G →
  CorollariesCondition_4 G → NumberFieldGenusCondition_7 G'

end Corollaries.Curves
