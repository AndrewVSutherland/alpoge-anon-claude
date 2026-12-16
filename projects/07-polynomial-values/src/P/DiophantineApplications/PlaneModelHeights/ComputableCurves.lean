module
public import P.DiophantineApplications.CurveDerivativeSizes.Integral
public import P.EffectiveFunctionFields.IntegralPointCorollaries.CorollariesGeneratorsCondition
public import P.DiophantineApplications.PlaneModelHeights.HspanFinrankLiftCondition
public import P.DiophantineApplications.PlaneModelHeights.HGGLogNonneg

@[expose] public section

namespace Corollaries.GeneratorsCondition
open Arithmetic.V.EffectiveForm Arithmetic.V.EffectiveLogDerivatives Corollaries.ModelValuationSubringFieldAdjoinData

theorem curvesInProof_2 : Curves.CorollariesIntegralCondition := Curves.integralInProof_6

theorem curvesInProof_4 : Curves.HspanFinrankLiftCondition := Curves.hGGLogNonneg

theorem computableJumpAck (c : ComputableJumpCondition) (e : ValuationConditionAckCondition) (fibre : CorollariesGeneratorsCondition) :
    Computable jumpAck_2 ∧ Curves.NumberFieldGenusCondition_4 jumpAck_2 := by
  have f : CorollariesCondition_4 (jump^[1] ackInProof) :=
    (fibre _ _ (jumpLift e.1 0 1 0)).1 (e.2.2 _ fun _ => le_rfl).all.1
  exact ⟨computableGtPow_3 c e.2.1 6, (Curves.integralInProof_6 _ _ (jumpLift e.1 1 5 0)).1 f⟩

theorem curvesJump_2 {G : ℕ → ℕ} (h : ValuationCondition G) (frames : MvPolynomialCardCondition_7 G G) (fibre : CorollariesGeneratorsCondition) :
    Curves.NumberFieldGenusCondition_2 (jump^[7] G) ∧ Curves.NumberFieldGenusCondition (jump^[7] G) := by
  have j₁ : ClosedConditionDimCondition 1 G (jump^[1] G) := jumpLift h 0 1 0
  have hJumpEqJumpLift_3 : ClosedConditionDimCondition 5 (jump^[1] G) (jump^[7] G) := jumpLift h 1 5 1
  exact (Curves.integralInProof_6 _ _ hJumpEqJumpLift_3).2 ((fibre _ _ j₁).2 frames)

theorem computableCurves_4 (c : ComputableJumpCondition) (e : ValuationConditionJumpAckCondition) (fibre : CorollariesGeneratorsCondition) :
    Computable jumpJumpAck ∧ Curves.NumberFieldGenusCondition_2 jumpJumpAck ∧ Curves.NumberFieldGenusCondition jumpJumpAck := by
  unfold jumpJumpAck
  exact ⟨computableGtPow_3 c e.2.1 7, curvesJump_2 e.1 (e.2.2 _ fun _ => le_rfl).all.1 fibre⟩

theorem computableJumpAck_2 (c : ComputableJumpCondition) (e : ValuationConditionAckCondition) (fibre : CorollariesGeneratorsCondition)
    (integral : Integral.CorollariesIntegralCondition) : Computable jumpAck_2 ∧ Curves.NumberFieldGenusCondition_4 jumpAck_2 ∧
      Integral.SIntegralPointsBound (jumpAck_2 0) ∧ Integral.NumberFieldEncardCondition_3 jumpAck_2 ∧
        Integral.CastRingHomCoeffCondition jumpAck_2 :=
  computableCurves_2 c e fibre Curves.integralInProof_6 integral

theorem computableCurves_3 (c : ComputableJumpCondition) (e : ValuationConditionJumpAckCondition) (fibre : CorollariesGeneratorsCondition)
    (integral : Integral.CorollariesIntegralCondition) (hPNeUniv : IsSquareCosphericalTheory.CorollariesIntegralCondition) : Computable jumpJumpAck ∧
      Curves.NumberFieldGenusCondition_2 jumpJumpAck ∧ Curves.NumberFieldGenusCondition jumpJumpAck ∧
      Integral.NumberFieldIntegralPointsBound jumpJumpAck ∧ Integral.NumberFieldEncardCondition_2 jumpJumpAck ∧
      IsSquareCosphericalTheory.RationalDistanceNearLineOrCircle (jumpJumpAck 0) ∧ IsSquareCosphericalTheory.RationalDistanceGeneralPosition (jumpJumpAck 0) :=
  computableCurves c e fibre Curves.integralInProof_6 integral hPNeUniv

end Corollaries.GeneratorsCondition
