import P.EffectiveVojtaInequality.SumProductEstimates.TowerGt
import P.EffectiveVojtaInequality.SumProductEstimates.CastNonnegLtOrGe
import P.EffectiveVojtaInequality.SumProductEstimates.SideSupp
import P.EffectiveVojtaInequality.SumProductEstimates.LogMax
import P.EffectiveVojtaInequality.SumProductEstimates.Matrix
import P.EffectiveVojtaInequality.SumProductEstimates.HCCastNonneg
import P.EffectiveVojtaInequality.SumProductEstimates.CardBound
import P.EffectiveVojtaInequality.SumProductEstimates.OneLePowHCdef
import P.EffectiveVojtaInequality.SumProductEstimates.ToFinsetPiFinset
import P.EffectiveVojtaInequality.SumProductEstimates.HTMulLeMulOfNonnegLeft
import P.EffectiveVojtaInequality.SumProductEstimates.ElimBoundCons
import P.EffectiveVojtaInequality.SumProductEstimates.CorollariesSumProduct
import P.EffectiveVojtaInequality.SumProductEstimates.DivLeOneCastNonneg
import P.EffectiveVojtaInequality.SumProductEstimates.MonotoneTowerTowerBound

namespace Corollaries.SumProduct.ExplicitConstantsForm

theorem sumEqSubmodule : FieldIdentitySubmatrixCondition fun g => AbcStatement.tower 5 (10 ^ 8 * (g + 1) ^ 3) := elimBoundCons hTMulLeMulOfNonnegLeft _ towerGt_3

theorem erdosSzemerediStatement : ThreeSets ∧ ManyTerms :=
  hyperbolicGtAck (cardBound_162 castNonnegLtOrGe_2 topSmoothHypersurfaces castNonnegLtOrGe matrixInProof_636 hCCastNonneg) monotoneTowerTowerBound
    divLeOneCastNonneg_4 (corollariesSumProduct oneLePowHCdef toFinsetPiFinset _ sumEqSubmodule)

theorem threeSets : ThreeSets := erdosSzemerediStatement.1

theorem manyTerms : ManyTerms := erdosSzemerediStatement.2

end Corollaries.SumProduct.ExplicitConstantsForm
