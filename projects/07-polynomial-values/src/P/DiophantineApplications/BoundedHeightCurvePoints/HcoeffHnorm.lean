import P.DiophantineApplications.BoundedHeightCurvePoints.SubmoduleSpan
import P.DiophantineApplications.BoundedHeightCurvePoints.ArithmeticEffectiveForm
import P.DiophantineApplications.BoundedHeightCurvePoints.AdjoinSimpleGen
import P.DiophantineApplications.BoundedHeightCurvePoints.AevalAevalRoot
import P.DiophantineApplications.BoundedHeightCurvePoints.ValuedMkQ
import P.DiophantineApplications.BoundedHeightCurvePoints.RangeMemNonunits
import P.DiophantineApplications.BoundedHeightCurvePoints.ReflectTranscendental
import P.DiophantineApplications.BoundedHeightCurvePoints.NatDegreeOneLePow
import P.DiophantineApplications.BoundedHeightCurvePoints.RangeCoeff
import P.DiophantineApplications.BoundedHeightCurvePoints.EvalEvalIsLt
import P.DiophantineApplications.BoundedHeightCurvePoints.Inverse
import P.DiophantineApplications.BoundedHeightCurvePoints.RangeNatDegree
import P.DiophantineApplications.BoundedHeightCurvePoints.Tangent
import P.DiophantineApplications.BoundedHeightCurvePoints.FramePre
import P.DiophantineApplications.BoundedHeightCurvePoints.LogBoundLeRfl
import P.DiophantineApplications.BoundedHeightCurvePoints.EvalRangeGetD
import P.DiophantineApplications.BoundedHeightCurvePoints.NatDegreeLtOfLeOfLt
import P.DiophantineApplications.BoundedHeightCurvePoints.EqEmptyOrNonemptyCardEmpty
import P.DiophantineApplications.BoundedHeightCurvePoints.ExpMembershipElim
import P.DiophantineApplications.BoundedHeightCurvePoints.OneLeRpowSubgroup
import P.DiophantineApplications.BoundedHeightCurvePoints.NcardConditionBound
import P.DiophantineApplications.BoundedHeightCurvePoints.EvalRingHomCompRingHom
import P.DiophantineApplications.BoundedHeightCurvePoints.MapSumSumMembership
import P.DiophantineApplications.BoundedHeightCurvePoints.ToAffineEquation
import P.DiophantineApplications.BoundedHeightCurvePoints.CorollariesCurves
import P.DiophantineApplications.BoundedHeightCurvePoints.PolynomialHomEval
import P.DiophantineApplications.BoundedHeightCurvePoints.MvPolynomialTotalDegreeFinsetSum
import P.DiophantineApplications.BoundedHeightCurvePoints.RingKrullDimQuotientSuccLeOfNon
import P.DiophantineApplications.BoundedHeightCurvePoints.Preimage
import P.DiophantineApplications.BoundedHeightCurvePoints.Principal
import P.DiophantineApplications.SphereLatticePoints.Arithmetic
import P.DiophantineApplications.CurveFunctionFields.JumpBaseBound
import P.DiophantineApplications.PlaneModelHeights.ComputableCurves
import P.DiophantineApplications.AbcStatementSettings.AbsoluteValuePos
import P.DiophantineApplications.AbcStatementSettings.GcdInl
import P.DiophantineApplications.BoundedHeightCurvePoints.HnormInjective
import P.DiophantineApplications.BoundedHeightCurvePoints.AevalIdentityUnivFilter
import P.DiophantineApplications.BoundedHeightCurvePoints.HPdegHdata
import P.DiophantineApplications.BoundedHeightCurvePoints.GenusCondition
import P.DiophantineApplications.BoundedHeightCurvePoints.NonemptyOfIsPushforwardIdeal
import P.DiophantineApplications.BoundedHeightCurvePoints.MvPolynomialPlaceCarrier
import P.DiophantineApplications.BoundedHeightCurvePoints.CoeffPush
import P.DiophantineApplications.BoundedHeightCurvePoints.SubalgebraMetric
import P.DiophantineApplications.BoundedHeightCurvePoints.PolynomialMonic
import P.DiophantineApplications.BoundedHeightCurvePoints.TotalDegree

namespace Arithmetic.FactsAckLeAckTheory
open Arithmetic.V.EffectiveForm Arithmetic.V.EffectiveLogDerivatives Arithmetic.SuperellipticCurves Corollaries Corollaries.Curves Corollaries.ModelValuationSubringFieldAdjoinData Corollaries.IntegralPointsOnCurves

def hcoeffHnorm : ℕ → ℕ := jump^[22] fun b => ack (4 * b + 21) (b + 5)

theorem hcoeffHnormEqJump : hcoeffHnorm = jump^[7] (jump^[6] finrankBound_6) := by
  rw [hcoeffHnorm, finrankBound_6, ← Function.iterate_add_apply, ← Function.iterate_add_apply]

theorem computableHcoeffHnorm : Computable hcoeffHnorm := by
  rw [hcoeffHnormEqJump]
  exact GeneratorsCondition.computableGtPow_3 computableConst
    (GeneratorsCondition.computableGtPow_3 computableConst (computableFinrankBound computableConst) 6) 7

theorem filterInProof_2 : BirationalData :=
  ⟨submoduleSpanInProof_28, arithmeticEffectiveForm_2, hcardCard_5, aevalAevalRoot, algebraMapTranscendental_2, orderInl, reducedTranscendental, natDegreeOneLePow,
    inrInProof_23, liftInProof_13, arithmeticEffectiveForm_11, hPdegHdata, coeffPush, hcardCard_10, framePre, logBoundLeRfl,
    hnHJ, natDegreeLtOfLeOfLt_2, eqEmptyOrNonemptyCardEmpty, expMembershipElim, oneLeRpowSubgroup⟩

theorem genusConditionCoeffPush : AlgOfSizeQuotOfSizeCondition.BirationalData :=
  ⟨AlgOfSizeQuotOfSizeCondition.genusCondition_4, AlgOfSizeQuotOfSizeCondition.nonemptyOfIsPushforwardIdeal, AlgOfSizeQuotOfSizeCondition.arithmeticEffectiveForm_3, AlgOfSizeQuotOfSizeCondition.coeffPush, AlgOfSizeQuotOfSizeCondition.natDegreeLtOfLeOfLt,
    AlgOfSizeQuotOfSizeCondition.polynomialMonic_2, AlgOfSizeQuotOfSizeCondition.hprimNatDegreePos⟩

theorem xLeEffectiveForm_5 {G : ℕ → ℕ} (h : ValuationCondition G) (i b : ℕ) : G b ≤ jump^[i] G b := by simpa using h.jumpLeRoot 0 i b

section
variable {G : ℕ → ℕ} (h : ValuationCondition G) (frames : MvPolynomialCardCondition_7 G G)
include h frames

theorem jumpInProof_36 : ChainLiftValidData (jump^[6] G) CorollariesCondition_5 := fun _ hG =>
  (aevalElimGt ⟨h, fun b => (h.jumpLeRoot 1 5 b).trans (hG b)⟩).2 frames

theorem jumpInProof_39 : ChainLiftValidData (jump^[6] G) NumberFieldGenusCondition := fun _ hG =>
  ((GeneratorsCondition.curvesInProof_2 _ _ ⟨h.valuationConditionEffectiveForm 1, fun b => by rw [← Function.iterate_add_apply]; exact hG b⟩).2
    ((aevalElimGt ⟨h, fun _ => le_rfl⟩).2 frames)).2

theorem jumpInProof_34 : ChainLiftValidData (jump^[6] (jump^[6] G)) MvPolynomialTotalDegreeCondition_16 :=
  filterInProof_2.rangeInProof_3 corollariesCurves ComputableAckLeAckTheory.corollariesCurves_7.2 absoluteValuePos
    (gcdInl hnormInjective aevalIdentityUnivFilter) hGFinrank (h.valuationConditionEffectiveForm 6) (jumpInProof_36 h frames) (jumpInProof_39 h frames)

theorem jumpInProof_42 : ChainLiftValidData (jump^[3] (jump^[2] (jump^[6] G))) AlgOfSizeQuotOfSizeCondition.CorollariesCondition_256 := by
  have g := h.valuationConditionEffectiveForm 6
  have fibre := jumpInProof_36 h frames
  have finsuppEqAdd := jumpInProof_39 h frames
  generalize jump^[6] G = H at g fibre finsuppEqAdd
  have j₀ : ClosedConditionDimCondition 1 H (jump^[1] H) := ⟨g, fun _ => le_rfl⟩
  have j₁ : ClosedConditionDimCondition 1 (jump^[1] H) (jump^[2] H) := GeneratorsCondition.jumpLift g 1 1 0
  have facts := hGFinrank _ _ j₀.lift
  exact genusConditionCoeffPush.valuationSubringInProof_22 ComputableAckLeAckTheory.corollariesCurves_7.2 aevalAevalRoot
    (algebraMapTranscendental_2 corollariesCurves ComputableAckLeAckTheory.corollariesCurves_7.2) orderInl (reducedTranscendental corollariesCurves)
    (gcdInl hnormInjective aevalIdentityUnivFilter) (g.valuationConditionEffectiveForm 2) (hcardCard_5 _ _ j₁ facts (arithmeticEffectiveForm_2 _ _ j₀.lift))
    (logBoundLeRfl framePre _ _ j₁.lift facts (hcardCard_10 absoluteValuePos _ (fibre _ (xLeEffectiveForm_5 g 1))))
    fun _ hG => finsuppEqAdd _ fun b => (xLeEffectiveForm_5 g 2 b).trans (hG b)

theorem jumpInProof_40 : MvPolynomialTotalDegreeCondition_16 (jump^[7] (jump^[6] G)) := jumpInProof_34 h frames _ ((h.valuationConditionEffectiveForm 6).jumpLeRoot 6 1)

theorem jumpInProof_32 : AlgOfSizeQuotOfSizeCondition.CorollariesCondition_256 (jump^[7] (jump^[6] G)) :=
  jumpInProof_42 h frames _ fun b => by
    rw [← Function.iterate_add_apply jump 3 2]
    exact (h.valuationConditionEffectiveForm 6).jumpLeRoot 5 2 b

theorem existsLiftJump {W : ℕ → ℕ} (fibre : CorollariesCondition_4 W) (hW : ∀ b, W b ≤ G b) :
    ∃ G', Lift G' (jump^[7] (jump^[6] G)) ∧ CorollariesCondition_4 G' ∧ MvPolynomialTotalDegreeCondition_16 G' :=
  ⟨jump^[6] (jump^[6] G), ClosedConditionDimCondition.lift (i := 0) (GeneratorsCondition.jumpLift (h.valuationConditionEffectiveForm 6) 6 1 0),
    Integral.errMulLeMulOfNonnegRight fibre fun b => (hW b).trans ((xLeEffectiveForm_5 h 6 b).trans (xLeEffectiveForm_5 (h.valuationConditionEffectiveForm 6) 6 b)),
    jumpInProof_34 h frames _ fun _ => le_rfl⟩
end

theorem finrankBoundBound_6 (b : ℕ) : jumpArithmetic_2 b ≤ finrankBound_6 b := by
  have w := ComputableAckLeAckTheory.ackInProof_6
  have v : ∀ b, VojtaEffective.vojtaConst b ≤ ack 12 (b + 5) := fun b => by rw [VojtaEffective.vojtaConst]; exact vojtaBoundLeAck b
  have d : ValuationCondition fun b => ack (4 * b + 21) (b + 5) := ⟨fun _ _ h => ack_le_ack (by omega) (by omega), fun b =>
    ((valuationConditionVojtaConst.2 b).trans (v b)).trans (ack_le_ack (by omega) le_rfl)⟩
  refine ((xLeEffectiveForm_5 w.1 1 b).trans (w.2 b)).trans ?_
  rw [ComputableAckLeAckTheory.ackBound14, finrankBound_6]
  exact le_trans (ack_le_ack (by omega) le_rfl) (xLeEffectiveForm_5 d 9 b)

theorem rangeInProof_3 : MvPolynomialTotalDegreeCondition_16 hcoeffHnorm := by
  rw [hcoeffHnormEqJump]
  exact jumpInProof_40 ComputableAckLeAckTheory.valuationConditionFinrankBound jumpInProof_45.arithmeticFinrankBound.1

theorem valuationSubringInProof_22 : AlgOfSizeQuotOfSizeCondition.CorollariesCondition_256 hcoeffHnorm := by
  rw [hcoeffHnormEqJump]
  exact jumpInProof_32 ComputableAckLeAckTheory.valuationConditionFinrankBound jumpInProof_45.arithmeticFinrankBound.1

open IntegerPointCounting.MvPolynomialPolynomialConstBallData in
theorem ackCondition_2 : NcardCondition_4 hcoeffHnorm :=
  ncardCondition_3 _ rangeInProof_3 evalRingHomCompRingHom mapSumSumMembership unfoldMulEquiv corollariesCurves_6 polynomialHomEval
    mvPolynomialTotalDegreeFinsetSum ringKrullDimQuotientSuccLeOfNon natDegreePosOfNeZero boundMulNonneg

theorem existsLift : ∃ G, Lift G hcoeffHnorm ∧ CorollariesCondition_4 G ∧ MvPolynomialTotalDegreeCondition_16 G := by
  rw [hcoeffHnormEqJump]
  exact existsLiftJump ComputableAckLeAckTheory.valuationConditionFinrankBound jumpInProof_45.arithmeticFinrankBound.1 jumpArithmetic finrankBoundBound_6

theorem cardConditionHcoeffHnorm : IntegerPointCounting.OrderLinearOrderCondition.CardCondition_40 hcoeffHnorm :=
  have ⟨G, lift, fibre, aevalEqAlgebraMap⟩ := existsLift
  IntegerPointCounting.ExtensionPropertyBaerTheory.arithmeticCardCondition G _ lift fibre aevalEqAlgebraMap

end Arithmetic.FactsAckLeAckTheory
