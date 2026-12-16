import P.EffectiveLogDerivatives.IteratedJumpBounds.LangCondition
import P.EffectiveVojtaInequality.ModelProximityRelations.VojtaConst

namespace Arithmetic.Variants.LogDerivativeLemmas.HGIterateSuccApplyTheory
open Arithmetic.V.EffectiveForm

theorem arithmeticVojtaEffective : ModelConditionCondition_7 := fun G hG _ G' h => Arithmetic.VojtaEffective.liftConditionHmonoHG G G' ⟨hG, h⟩

end Arithmetic.Variants.LogDerivativeLemmas.HGIterateSuccApplyTheory
