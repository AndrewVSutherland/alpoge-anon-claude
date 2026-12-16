import P.FaltingsHeightBounds.GaussValuationResidues.Small
import P.FaltingsHeightBounds.SmoothModels.CubicMvPolynomial
import P.FaltingsHeightBounds.SmoothModels.MvPolynomial
import P.FaltingsHeightBounds.SmoothModels.NonemptyOfIsPushforwardIdeal
import P.FaltingsHeightBounds.SmoothModels.MvPolynomialToRingHom
import P.FaltingsHeightBounds.SmoothModels.AlgebraicNumbers
import P.FaltingsHeightBounds.SmoothModels.HlowerEqFunctionField
import P.FaltingsHeightBounds.SmoothModels.Points
import P.FaltingsHeightBounds.SmoothModels.SmoothModelBaseChange
import P.FaltingsHeightBounds.SmoothModels.WeierstrassCurveProjective
import P.FaltingsHeightBounds.SmoothModels.HcoverBiUnion

namespace Arithmetic.AckermannBounds.AckDualTheory
open Arithmetic.AbelianHeights Arithmetic.AbelianHeights.Neron Arithmetic.AbelianHeights.Dual Arithmetic.AckermannBounds.AckWithReducibleTheory_2

theorem ackGt_6 : EventuallyFunctionFieldCondition_2 fun g n d => ack 28 (g + n + d + 5) :=
  evenCondition dualInProof_22 dualInProof_8 dualInProof_15 dualInProof_11 dualInProof_16 existsFieldFunctionField dualInProof_18 dualInProof_12 dualInProof_3 small _ _ _ _ _ _
    factorialGtAck (fun g n => ⟨valuePos_15 g n, (((by decide : Even 8).mul_right _).mul_right _), dvd_mul_left _ _⟩)
    mulGt_28 ackGt_32 fun g n d => ⟨factorialLeAck g n d, le_rfl⟩

theorem hunderLHindepHspan : NumberFieldTopFormModelCondition_5 :=
  hunderL hindepHspan lKInProof unfoldTopFormModel

theorem stableNeronHeightWith_ack : StableNeronHeightWith fun g n d => ack 28 (g + n + d + 5) :=
  (ackGtHaveI_2 ackGt hunderLHindepHspan _ ackGt_6).1

theorem ackGt_15 : ERealFinrankCondition fun g n d => ack 28 (g + n + d + 5) :=
  (ackGtHaveI_2 ackGt hunderLHindepHspan _ ackGt_6).2

theorem allVarietiesOccurInFamilies : AllVarietiesOccurInFamilies := hcomapEqEqZeroOrPos dualInProof_8 dualInProof_46 dualInProof_3 small _ _ factorialGtAck

theorem dualSmall_2 : IntermediateFieldAlgebraicClosure_14 :=
  hlowerEqFunctionField dualInProof_8 dualInProof_15 dualInProof_16 dualInProof_3 small (hcoverBiUnion_2 dualInProof_6 dualInProof_13 dualInProof_8 dualInProof_11 logBound_18)
    hunderLHindepHspan _ _ _ factorialGtAck ackGt_15

theorem pointEval_2 : IntermediateFieldAlgebraicClosure_28 :=
  hIdealGrp baseChangeIsProper neronAbelianVariety pointEval primePolynomialNonsingular hidealHaveI mvPolynomialToRingHom_3 nonemptyOfIsPushforwardIdeal

end Arithmetic.AckermannBounds.AckDualTheory
