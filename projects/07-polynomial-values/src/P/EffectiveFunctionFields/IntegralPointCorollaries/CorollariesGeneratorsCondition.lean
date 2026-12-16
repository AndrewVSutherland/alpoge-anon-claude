module
public import P.EffectiveFunctionFields.IntegralPointCorollaries.LiftCondition
public import P.DiophantineApplications.RationalDistanceSets.RationalDistanceNearLineOrCircle
public import P.EffectiveLogDerivatives.AckermannBounds.ValuationConditionJumpAckCondition
public import P.EffectiveFunctionFields.DivisorialForms.IterateIterateSuccApply

@[expose] public section

namespace Corollaries.GeneratorsCondition
open Arithmetic.V.EffectiveForm Arithmetic.V.EffectiveLogDerivatives Corollaries.ModelValuationSubringFieldAdjoinData

def jumpAck_2 : ℕ → ℕ := jump^[6] ackInProof

def jumpJumpAck : ℕ → ℕ := jump^[7] jumpAck

def CorollariesGeneratorsCondition : Prop := ∀ G G' : ℕ → ℕ, ClosedConditionDimCondition 1 G G' →
  ((MvPolynomialCardCondition_4 G fun g d => G (g + d)) → CorollariesCondition_4 G') ∧ (MvPolynomialCardCondition_7 G G → CorollariesCondition_5 G')

theorem valuationCondition_26 {G : ℕ → ℕ} (h : ValuationCondition G) : ∀ i, ValuationCondition (jump^[i] G)
  | 0 => h
  | i + 1 => by
    rw [Function.iterate_succ_apply']
    exact (iterateSuccPos _ (valuationCondition_26 h i)).2.2.1

theorem jumpLift {G : ℕ → ℕ} (h : ValuationCondition G) (i k j : ℕ) : ClosedConditionDimCondition k (jump^[i] G) (jump^[k + j + i] G) := by
  rw [Function.iterate_add_apply]
  exact (iterateSuccPos _ (valuationCondition_26 h i)).2.2.2.2.2.2.2.2.2.1 k j

theorem computableGtPow_3 (c : ComputableJumpCondition) {G : ℕ → ℕ} (h : Computable G) : ∀ i, Computable (jump^[i] G)
  | 0 => h
  | i + 1 => by
    rw [Function.iterate_succ_apply']
    exact c _ (computableGtPow_3 c h i)

theorem computableCurves_2 (c : ComputableJumpCondition) (e : ValuationConditionAckCondition) (fibre : CorollariesGeneratorsCondition) (fieldEqCorollaries : Curves.CorollariesIntegralCondition)
    (integral : Integral.CorollariesIntegralCondition) : Computable jumpAck_2 ∧ Curves.NumberFieldGenusCondition_4 jumpAck_2 ∧
      Integral.SIntegralPointsBound (jumpAck_2 0) ∧ Integral.NumberFieldEncardCondition_3 jumpAck_2 ∧ Integral.CastRingHomCoeffCondition jumpAck_2 := by
  have f : CorollariesCondition_4 (jump^[1] ackInProof) :=
    (fibre _ _ (jumpLift e.1 0 1 0)).1 (e.2.2 _ fun _ => le_rfl).all.1
  exact ⟨computableGtPow_3 c e.2.1 6, (fieldEqCorollaries _ _ (jumpLift e.1 1 5 0)).1 f,
    (integral _ _ (jumpLift e.1 1 1 4)).1 f⟩

theorem curvesJump {G : ℕ → ℕ} (h : ValuationCondition G) (frames : MvPolynomialCardCondition_7 G G) (fibre : CorollariesGeneratorsCondition)
    (fieldEqCorollaries : Curves.CorollariesIntegralCondition) (integral : Integral.CorollariesIntegralCondition) (hPNeUniv : IsSquareCosphericalTheory.CorollariesIntegralCondition) :
    Curves.NumberFieldGenusCondition_2 (jump^[7] G) ∧ Curves.NumberFieldGenusCondition (jump^[7] G) ∧
      Integral.NumberFieldIntegralPointsBound (jump^[7] G) ∧ Integral.NumberFieldEncardCondition_2 (jump^[7] G) ∧
      IsSquareCosphericalTheory.RationalDistanceNearLineOrCircle (jump^[7] G 0) ∧ IsSquareCosphericalTheory.RationalDistanceGeneralPosition (jump^[7] G 0) := by
  have j₁ : ClosedConditionDimCondition 1 G (jump^[1] G) := jumpLift h 0 1 0
  have hJumpEqJumpLift_2 : ClosedConditionDimCondition 1 G (jump^[6] G) := jumpLift h 0 1 5
  have hJumpEqJumpLift : ClosedConditionDimCondition 5 (jump^[1] G) (jump^[6] G) := jumpLift h 1 5 0
  have hJumpEqJumpLift_3 : ClosedConditionDimCondition 5 (jump^[1] G) (jump^[7] G) := jumpLift h 1 5 1
  have hJumpEqJumpLift_4 : ClosedConditionDimCondition 1 (jump^[6] G) (jump^[7] G) := jumpLift h 6 1 0
  have f₁ := (fibre _ _ j₁).2 frames
  have f₆ := (fibre _ _ hJumpEqJumpLift_2).2 frames
  have c₆ := (fieldEqCorollaries _ _ hJumpEqJumpLift).2 f₁
  have hComputableGt_3 := (fieldEqCorollaries _ _ hJumpEqJumpLift_3).2 f₁
  have i₇ := integral _ _ hJumpEqJumpLift_4
  exact ⟨hComputableGt_3.1, hComputableGt_3.2, i₇.2.1 f₆, i₇.2.2 c₆.2, hPNeUniv _ _ hJumpEqJumpLift_4 f₆ c₆.1 c₆.2⟩

theorem computableCurves (c : ComputableJumpCondition) (e : ValuationConditionJumpAckCondition) (fibre : CorollariesGeneratorsCondition) (fieldEqCorollaries : Curves.CorollariesIntegralCondition)
    (integral : Integral.CorollariesIntegralCondition) (hPNeUniv : IsSquareCosphericalTheory.CorollariesIntegralCondition) : Computable jumpJumpAck ∧
      Curves.NumberFieldGenusCondition_2 jumpJumpAck ∧ Curves.NumberFieldGenusCondition jumpJumpAck ∧
      Integral.NumberFieldIntegralPointsBound jumpJumpAck ∧ Integral.NumberFieldEncardCondition_2 jumpJumpAck ∧
      IsSquareCosphericalTheory.RationalDistanceNearLineOrCircle (jumpJumpAck 0) ∧ IsSquareCosphericalTheory.RationalDistanceGeneralPosition (jumpJumpAck 0) := by
  unfold jumpJumpAck
  exact ⟨computableGtPow_3 c e.2.1 7, curvesJump e.1 (e.2.2 _ fun _ => le_rfl).all.1 fibre fieldEqCorollaries integral hPNeUniv⟩

end Corollaries.GeneratorsCondition
