import P.ThetaIntegralModels.KrullDimension.ConeCondition
import P.EffectiveHeightBounds.WittMinpolySplitting.ConeCondition
import P.EffectiveAbelianVarieties.HermiteReduction.DiagPosIsSymmDiagonal

namespace Arithmetic.AbelianHeights

theorem coneCondition_6 (hC : Arithmetic.WittVectorMethod.Core.CardCondition_11) : MatrixSiegelCondition_4 :=
  ltOrGeIntervalCases_2 actFactorHboundUnfold aIdentity_102
    (coneCondition_13 hC coneCondition_14) diagPosIsSymmDiagonal

end Arithmetic.AbelianHeights
