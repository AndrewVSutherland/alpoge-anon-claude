import P.EffectiveLogDerivatives.IteratedJumpBounds.ComputableCondition
import P.EffectiveLogDerivatives.IteratedJumpBounds.ComputableFinrankBound

namespace Arithmetic.Variants.LogDerivativeLemmas.HGIterateSuccApplyTheory
open Arithmetic.E Arithmetic.V.EffectiveForm Arithmetic.V.EffectiveLogDerivatives Arithmetic.Variants.LogDerivativeLemmas.WronskianSimpleTheory

namespace AckCondition_8

theorem monotoneAck : Monotone ackInProof_4 := fun _ _ h => ack_le_ack (by omega) (by omega)

theorem ackBound_46 (b : ℕ) : ackInProof b ≤ ackInProof_4 b := ack_le_ack (by omega) le_rfl

end AckCondition_8

open AckCondition_8 in
theorem ackCondition_9 : ValuationConditionAckCondition → AckCondition_8 := by
  intro weak
  obtain ⟨h₀, hc⟩ := blockSizeAddLeAdd constantZero blockSize constantZeroInProof blockSizeInProof
  have hA := jumpLeAck_6
  generalize baseBound constantZero blockSize = G at h₀ hc hA
  have existsLift : ChainLiftValidData (jump^[4] G) SectionsConesFramesSeparatesData := fun _ h => jumpValuationCondition jumpLiftMvPolynomial _ _ ⟨h₀, h⟩ hc
  have valuationConditionIff := jumpLocal locInProof_2 monoHGHsize (h₀.valuationConditionEffectiveForm 4) (arithmeticInProof_93 existsLift)
  have h₈ := (h₀.valuationConditionEffectiveForm 4).valuationConditionEffectiveForm 4
  obtain ⟨hC, hle, -⟩ := levelAdjoin.lLeSubring monoHGHsize.mono _ h₈
  refine ⟨⟨monotoneAck, fun b => (hC.2 b).trans (hA b)⟩, fun G' h => weak.2.2 G' fun b =>
    (ackBound_46 b).trans (h b), fun G' h => valuationConditionIff G' fun b => ((hle b).trans (hA b)).trans (h b),
    fun G' h => stepValuationConditionGt locInProof_2 monoHGHsize levelAdjoin h₈ valuationConditionIff G' fun b => (hA b).trans (h b)⟩

end Arithmetic.Variants.LogDerivativeLemmas.HGIterateSuccApplyTheory
