module
public import P.DiophantineApplications.LocalHeightEstimates.LiftConditionCondition
public import P.DiophantineApplications.CurveDerivativeSizes.LiftCondition

@[expose] public section

noncomputable section
namespace Corollaries.Curves
open NumberField Module Polynomial IntermediateField Arithmetic.V Arithmetic.V.EffectiveForm AbcStatement

def NumberFieldDerivationCondition_9 (G : ℕ → ℕ) : Prop := ∀ (F K : Type) [Field F] [NumberField F] [Field K] [Algebra F K]
  (P : F[X][X]) (t y f : K) (D : Derivation F K K) (g : ℕ) (H : ℝ), IsModel P t y → D t = 1 → DegreeLe P g →
    height P ≤ H → InlCondition F t y g H f → ∀ m : ℕ,
      InlCondition F t y (G g * (m + 1)) (G g * (m + 1) * (1 + H + Real.log (m + 1))) (D^[m] f)

def CorollariesCurvesCondition_11 : Prop := NumberFieldDegreeLeCondition_2 → NumberFieldDerivationCondition_9 fun g => corollariesCurves_2^[4] (g + 1)

def CorollariesCurvesCondition_31 : Prop := CorollariesCurvesCondition_11 → LiftConditionCondition_3

def CorollariesCurvesCondition_14 : Prop := NumberFieldDegreeLeCondition_2 → CorollariesCurvesCondition_11 →
  CorollariesCurvesCondition_3 → LiftConditionCondition_3

end Corollaries.Curves
