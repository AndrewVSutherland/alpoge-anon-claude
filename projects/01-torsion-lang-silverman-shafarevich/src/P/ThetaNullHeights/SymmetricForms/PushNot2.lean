import P.ThetaNullHeights.SymmetricForms.HGGHsep
import P.ThetaNullHeights.SymmetricForms.PushNot
import P.ThetaNullHeights.SymmetricForms.AlgHomCompApply
import P.EffectiveAbelianVarieties.ThetaNullHeights.SummableMulOfSummableNormSummable

namespace Arithmetic.AbelianHeights.ThetaNullHeight

theorem pushNotInProof_9 : LiftPositivityCondition :=
  LiftPositivityCondition.hGGHsep (fun g M τ c hτ => (tsumAddSmulEqCMul g M τ c hτ).1)
    LiftPositivityCondition.pushNotInProof_29 LiftPositivityCondition.renameProdFiberwise LiftPositivityCondition.algHomCompApply


end Arithmetic.AbelianHeights.ThetaNullHeight
