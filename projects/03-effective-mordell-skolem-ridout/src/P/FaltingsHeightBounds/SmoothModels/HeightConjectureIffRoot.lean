import P.ThetaNullHeights.SymmetricForms.Factorial
import P.FaltingsHeightBounds.NeronModels.Factorial
import P.FaltingsHeightBounds.NeronModels.ProperLocalRing
import P.FaltingsHeightBounds.ThetaAffineCharts.DimIdentity
import P.FaltingsHeightBounds.ThetaAffineCharts.HquotCIdentity
import P.FaltingsHeightBounds.SmoothModels.IntermediateFieldAlgebraicClosure2
import P.FaltingsHeightBounds.SmoothModels.SmoothModelAbelianVariety
import P.FaltingsHeightBounds.SmoothModels.BaseChange
import P.FaltingsHeightBounds.GoodReduction.HunderL2

namespace Arithmetic.AckermannBounds.AckWithReducibleTheory_2
open Arithmetic.AbelianHeights Arithmetic.AbelianHeights.Neron

theorem ackGt : IsNeronIsProperCondition := (ackGt_22 bGtDiagonal properLocalRing analyticAtInProof_7 ackBound_31).1

theorem ackGt_32 : EventuallyFunctionFieldCondition fun g n d => ack 28 (g + n + d + 5) :=
  (ackGt_22 bGtDiagonal properLocalRing analyticAtInProof_7 ackBound_31).2.1

theorem ackGt_44 : NumberFieldAbelianVarietyCondition_7 fun g n d => ack 28 (g + n + d + 5) :=
  (ackGt_22 bGtDiagonal properLocalRing analyticAtInProof_7 ackBound_31).2.2

theorem ackGt_43 : ERealFinrankCondition_2 fun g n d => ack 28 (g + n + d + 5) := fun n K _ A hA S hS m hm =>
  hunderL hindepHspan lKInProof unfoldTopFormModel _ _ _ m _
    (fun x hx => toOverSpec K A x hx.isIntegral) hm (ackGt_32 n K A hA S hS m hm)

theorem heightConjectureIffRoot_2 : IntermediateFieldAlgebraicClosure := fun g => by
  obtain ⟨K, _, A, S, hg, hA, hS⟩ := dimIdentity_19 g
  obtain ⟨m, hm, -⟩ := hquotCIdentity_2 K A hA S hS
  exact ⟨K, ‹_›, A, S, m, hg, hA, hS, hm, fun L _ _ a => letIToAlgebra_3 K L a A⟩

end Arithmetic.AckermannBounds.AckWithReducibleTheory_2
