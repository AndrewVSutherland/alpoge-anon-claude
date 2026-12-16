import P.DiophantineApplications.CurveFunctionFields.ArithmeticFinrankBound
import P.DiophantineApplications.CurveFunctionFields.JumpArithmetic
import P.EffectiveFunctionFields.IntegralPointCorollaries.ExistsComputable
import P.DiophantineApplications.CurveFunctionFields.IntegralPointsBound
import P.DiophantineApplications.CrossRatioHeights.HGFinrank
import P.DiophantineApplications.CurveFunctionFields.CorollariesCurves
import P.DiophantineApplications.CurveFunctionFields.HspanLinearMap
import P.DiophantineApplications.CurveDerivativeSizes.IsAlgebraicZeroHcomapEq
import P.DiophantineApplications.CurveFunctionFields.BasisDerivation
import P.DiophantineApplications.CurveFunctionFields.CorollariesCurves3

namespace Arithmetic.ComputableAckLeAckTheory
open Arithmetic.V.EffectiveForm Arithmetic.V.EffectiveLogDerivatives Corollaries Corollaries.Curves Corollaries.ModelValuationSubringFieldAdjoinData

def ackBound14 (g : ℕ) : ℕ := ack 14 (g + 5)

def jumpBaseBound : ℕ → ℕ := jump^[11] fun b => ack (4 * b + 21) (b + 5)

theorem computableAck : Computable ackBound14 :=
  computable₂_ack.comp (Computable.const 14) (Primrec.nat_add.comp Primrec.id (Primrec.const 5)).to_comp

theorem jumpIdentity_2 : jumpBaseBound = jump (jump finrankBound_6) := by
  have h : ∀ {α : Type} (f : α → α) x, f^[11] x = f (f (f^[9] x)) := fun _ _ => rfl
  rw [jumpBaseBound, finrankBound_6, h]

theorem computableInProof_19 : Computable jumpBaseBound := by
  rw [jumpIdentity_2]
  exact computableConst _ (computableConst _ (computableFinrankBound computableConst))

private theorem powIdentity_427 {α : Type} (f : α → α) (x : α) : f^[1] (f (f^[7] x)) = f^[9] x := by
  rw [Function.iterate_one, ← Function.iterate_succ_apply' f 7 x, ← Function.iterate_succ_apply' f 8 x]

private theorem jumpLeAck_12 (G : ℕ → ℕ) (hG : ∀ b, G b ≤ (ack 4)^[5] b) (b : ℕ) :
    jump^[1] (jump (jump^[7] G)) b ≤ (ack 13)^[5] b := by
  have h9Impl := jumpLeAck hG 9 b
  rw [show (4 + 9 : ℕ) = 13 from rfl] at h9Impl
  rw [powIdentity_427]
  exact h9Impl

private theorem jumpIdentity_5 : jumpArithmetic_2 = jump (jump^[7] (baseBound E.constantZero blockSize)) := rfl

private theorem jumpLeAck_11 (b : ℕ) : jump^[1] jumpArithmetic_2 b ≤ (ack 13)^[5] b :=
  (Eq.le (congrArg (fun F : ℕ → ℕ => jump^[1] F b) jumpIdentity_5)).trans
    (jumpLeAck_12 (baseBound E.constantZero blockSize) baseBoundLeAck b)

theorem ackInProof_6 : ClosedConditionDimCondition 1 jumpArithmetic_2 ackBound14 := by
  have hG : ValuationCondition jumpArithmetic_2 := by
    rw [jumpArithmetic_2]
    exact valuationConditionVojtaConst.jumpImpl
  refine ⟨hG, fun b => ?_⟩
  have hA := ackBound_8 13 5 b
  rw [show (13 + 1 : ℕ) = 14 from rfl, Nat.add_comm 5 b] at hA
  rw [ackBound14]
  exact (jumpLeAck_11 b).trans hA

theorem valuationConditionFinrankBound : ValuationCondition finrankBound_6 := by
  have h : ValuationCondition fun b => ack (4 * b + 21) (b + 5) := ⟨fun _ _ h => ack_le_ack (by omega) (by omega), fun b =>
    ((valuationConditionVojtaConst.2 b).trans (vojtaBoundLeAck b)).trans (ack_le_ack (by omega) le_rfl)⟩
  rw [finrankBound_6]
  exact h.valuationConditionEffectiveForm 9

theorem jumpInProof_22 {G : ℕ → ℕ} (h : ValuationCondition G) : ClosedConditionDimCondition 1 G (jump G) := ⟨h, fun _ => le_rfl⟩

theorem jumpFinrankBound : CorollariesCondition_5 (jump finrankBound_6) :=
  (aevalElimGt (jumpInProof_22 valuationConditionFinrankBound)).2 jumpInProof_45.arithmeticFinrankBound.1

theorem integralInProof_6 : Integral.CorollariesIntegralCondition :=
  Integral.factsSmooth hGFinrank (isAlgebraicZeroHcomapEq corollariesCurves hspanLinearMap) (linearMapToSpanSingleton hspanLinearMap)
    hspanLinearMap

theorem sIntegralPoints_card_le : Integral.SIntegralPointsBound (ackBound14 0) := ((integralInProof_6 _ _ ackInProof_6).1 jumpArithmetic).1

theorem integralPoints_card_le : EncardCoprimeTwoLeftTheory.IntegralPointsBound (ackBound14 0) :=
  EncardCoprimeTwoLeftTheory.leTransEncardLeEncardOfInjOn sIntegralPoints_card_le

theorem integralAck_3 : Integral.NumberFieldEncardCondition_3 ackBound14 :=
  ((integralInProof_6 _ _ ackInProof_6).1 jumpArithmetic).2.1

theorem integralInProof_7 : Integral.CastRingHomCoeffCondition ackBound14 := ((integralInProof_6 _ _ ackInProof_6).1 jumpArithmetic).2.2

theorem integralAck_2 : Integral.NumberFieldLogCondition_15 ackBound14 :=
  Integral.hGFacts hGFinrank _ _ ackInProof_6.1
    (fun b => (ackInProof_6.1.powLeJump (by norm_num) b).trans
      (by have h := ackInProof_6.2 b; rwa [Function.iterate_one] at h)) jumpArithmetic

theorem integralGtAck : Integral.NumberFieldIntegralPointsBound jumpBaseBound := by
  rw [jumpIdentity_2]
  exact (integralInProof_6 _ _ (jumpInProof_22 valuationConditionFinrankBound.jumpImpl)).2.1 jumpFinrankBound

theorem corollariesCurves_7 : CharZeroSquarefreeCondition ∧ CharZeroTranscendentalCondition_3 :=
  corollariesCurves_3 corollariesCurves hspanLinearMap (linearMapToSpanSingleton hspanLinearMap)

end Arithmetic.ComputableAckLeAckTheory
