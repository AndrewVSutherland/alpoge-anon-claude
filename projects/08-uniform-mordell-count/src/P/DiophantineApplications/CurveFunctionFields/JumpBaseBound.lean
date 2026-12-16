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

theorem computableInProof_53 {B : ℕ → ℕ} {m : ℕ} (hB : B = fun g => ack m (g + 5)) : Computable B := by
  subst hB
  exact computable₂_ack.comp (Computable.const m) (Primrec.nat_add.comp Primrec.id (Primrec.const 5)).to_comp

theorem zIdentity_73 {α : Type} (f : α → α) {x y z : α} (hz : z = f^[11] x) (hy : y = f^[9] x) : z = f (f y) := by
  subst hz hy
  rfl

theorem computableInProof_137 {G B : ℕ → ℕ} (hB : B = jump (jump G)) (h : Computable G) : Computable B := by
  subst hB
  exact computableConst _ (computableConst _ h)

theorem hVGood {G V V' F B : ℕ → ℕ} {k m : ℕ} (small : ∀ b, G b ≤ (ack 4)^[5] b) (hF : F = jump V) (hV : V = V')
    (hV' : V' = jump^[7] G) (good : ValuationCondition V) (hB : B = fun g => ack m (g + 5)) (hm : m = 4 + (k + 8) + 1) :
    ClosedConditionDimCondition k F B := by
  subst hF hV hV' hm hB
  refine ⟨good.jumpImpl, fun b => ?_⟩
  rw [← Function.iterate_succ_apply' jump 7, ← Function.iterate_add_apply]
  exact ((jumpLeAck small (k + 8) b).trans (ackBound_8 _ 5 b)).trans_eq (congrArg (ack _) (Nat.add_comm 5 b))

theorem jumpArithmeticEqJump : jumpArithmetic_2 = jump VojtaEffective.vojtaConst := Eq.refl jumpArithmetic_2

theorem vojtaEffectiveEqVojtaBound : VojtaEffective.vojtaConst = vojtaBound E.constantZero blockSize := Eq.refl VojtaEffective.vojtaConst

theorem vojtaBoundEqJump : vojtaBound = fun B s => jump^[7] (baseBound B s) := Eq.refl vojtaBound

theorem finrankBoundEqJump : finrankBound_6 = jump^[9] fun b => ack (4 * b + 21) (b + 5) := Eq.refl finrankBound_6

theorem jumpArithmetic_3 {B : ℕ → ℕ} {k m : ℕ} (hB : B = fun g => ack m (g + 5)) (hm : m = 4 + (k + 8) + 1) :
    ClosedConditionDimCondition k jumpArithmetic_2 B :=
  hVGood baseBoundLeAck jumpArithmeticEqJump vojtaEffectiveEqVojtaBound (congrFun (congrFun vojtaBoundEqJump _) _) valuationConditionVojtaConst hB hm

theorem valuationCondition_85 {V V' B : ℕ → ℕ} (hB : B = jump^[9] fun b => ack (4 * b + 21) (b + 5)) (good : ValuationCondition V)
    (hV : V = V') (le : ∀ g, V' g ≤ ack 12 (g + 5)) : ValuationCondition B := by
  subst hV
  have h : ValuationCondition fun b => ack (4 * b + 21) (b + 5) := ⟨fun _ _ h => ack_le_ack (by omega) (by omega), fun b =>
    ((good.2 b).trans (le b)).trans (ack_le_ack (by omega) le_rfl)⟩
  generalize (fun b => ack (4 * b + 21) (b + 5)) = D at hB h
  subst hB
  exact h.valuationConditionEffectiveForm 9

theorem jumpInProof_22 {G : ℕ → ℕ} (h : ValuationCondition G) : ClosedConditionDimCondition 1 G (jump G) := ⟨h, fun _ => by rw [Function.iterate_one]⟩

theorem ackIdentity_5 : ackBound14 = fun g => ack 14 (g + 5) := Eq.refl ackBound14

theorem jumpIdentity_6 : jumpBaseBound = jump^[11] fun b => ack (4 * b + 21) (b + 5) := Eq.refl jumpBaseBound

theorem computableAck : Computable ackBound14 := computableInProof_53 ackIdentity_5

theorem jumpIdentity_2 : jumpBaseBound = jump (jump finrankBound_6) := zIdentity_73 jump jumpIdentity_6 finrankBoundEqJump

theorem computableInProof_19 : Computable jumpBaseBound :=
  computableInProof_137 jumpIdentity_2 (computableFinrankBound computableConst)

theorem ackInProof_6 : ClosedConditionDimCondition 1 jumpArithmetic_2 ackBound14 := jumpArithmetic_3 ackIdentity_5 (by norm_num)

theorem valuationConditionFinrankBound : ValuationCondition finrankBound_6 :=
  valuationCondition_85 finrankBoundEqJump valuationConditionVojtaConst vojtaEffectiveEqVojtaBound vojtaBoundLeAck

theorem jumpInProof_41 {G : ℕ → ℕ} (h : ValuationCondition G) (all : ArithmeticCondition_20 G) : CorollariesCondition_5 (jump G) :=
  (aevalElimGt (jumpInProof_22 h)).2 all.1

theorem jumpFinrankBound : CorollariesCondition_5 (jump finrankBound_6) := jumpInProof_41 valuationConditionFinrankBound jumpInProof_45.arithmeticFinrankBound

theorem integralInProof_6 : Integral.CorollariesIntegralCondition :=
  Integral.factsSmooth hGFinrank (isAlgebraicZeroHcomapEq corollariesCurves hspanLinearMap) (linearMapToSpanSingleton hspanLinearMap)
    hspanLinearMap

structure IntIntegralIntegralData (B : ℕ → ℕ) : Prop where
  int : Integral.SIntegralPointsBound (B 0)
  powLeDist : Integral.NumberFieldEncardCondition_3 B
  integralInProof_7 : Integral.CastRingHomCoeffCondition B
  field : Integral.NumberFieldLogCondition_15 B

theorem integralFibre {G B : ℕ → ℕ} (h : ClosedConditionDimCondition 1 G B) (fibre : CorollariesCondition_4 G) : IntIntegralIntegralData B := by
  obtain ⟨a, b, c⟩ := (integralInProof_6 _ _ h).1 fibre
  refine ⟨a, b, c, Integral.hGFacts hGFinrank _ _ h.1 (fun n => ?_) fibre⟩
  have := h.2 n
  rw [Function.iterate_one] at this
  exact (h.1.powLeJump (by norm_num) n).trans this

theorem tendstoGtCompletion_2 : IntIntegralIntegralData ackBound14 := integralFibre ackInProof_6 jumpArithmetic

theorem sIntegralPoints_card_le : Integral.SIntegralPointsBound (ackBound14 0) := tendstoGtCompletion_2.int

theorem integralPoints_card_le : EncardCoprimeTwoLeftTheory.IntegralPointsBound (ackBound14 0) :=
  EncardCoprimeTwoLeftTheory.leTransEncardLeEncardOfInjOn sIntegralPoints_card_le

theorem integralAck_3 : Integral.NumberFieldEncardCondition_3 ackBound14 := tendstoGtCompletion_2.powLeDist

theorem integralInProof_7 : Integral.CastRingHomCoeffCondition ackBound14 := tendstoGtCompletion_2.integralInProof_7

theorem integralAck_2 : Integral.NumberFieldLogCondition_15 ackBound14 := tendstoGtCompletion_2.field

theorem integralInProof_37 {G B : ℕ → ℕ} (hB : B = jump (jump G)) (h : ValuationCondition G) (fibre : CorollariesCondition_5 (jump G)) :
    Integral.NumberFieldIntegralPointsBound B := by
  subst hB
  exact (integralInProof_6 _ _ (jumpInProof_22 h.jumpImpl)).2.1 fibre

theorem integralGtAck : Integral.NumberFieldIntegralPointsBound jumpBaseBound :=
  integralInProof_37 jumpIdentity_2 valuationConditionFinrankBound jumpFinrankBound

theorem corollariesCurves_7 : CharZeroSquarefreeCondition ∧ CharZeroTranscendentalCondition_3 :=
  corollariesCurves_3 corollariesCurves hspanLinearMap (linearMapToSpanSingleton hspanLinearMap)

end Arithmetic.ComputableAckLeAckTheory
