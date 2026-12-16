import P.EffectiveLogDerivatives.AckermannBounds.AckBound
import P.EffectiveAbelianVarieties.HermiteReduction.DiagPosIsSymmDiagonal
import P.ThetaNullHeights.SymmetricForms.HstepHgood
import P.EffectiveAbelianVarieties.ThetaNullHeights.HadmissibleHdropHyp
import P.ThetaNullHeights.PDerivationLifts.LocJacobian
import P.ThetaNullHeights.SymmetricForms.CharPGen
import P.ThetaNullHeights.SymmetricForms.NontrivialMvPolynomial
import P.ThetaNullHeights.SymmetricForms.HunitMapZero
import P.ThetaNullHeights.SymmetricForms.ToFunMapAdd
import P.ThetaNullHeights.SymmetricForms.RedIdentityUniv
import P.ThetaNullHeights.SymmetricForms.HrootsRoot
import P.ThetaNullHeights.SiegelMatrices.SubalgebraOpensDualNumber
import P.ThetaNullHeights.SymmetricForms.LiftCondition3
import P.ThetaNullHeights.SymmetricForms.ColHcard
import P.ThetaIntegralModels.JacobianMinorPatches.FieldDerivHgoodHs
import P.ThetaNullHeights.SizedThetaPresentations.HGGValuationCondition
import P.EffectiveAbelianVarieties.ThetaNullHeights.PhasePerm
import P.EffectiveAbelianVarieties.ThetaNullHeights.HsizeDecay
import P.EffectiveAbelianVarieties.ThetaNullHeights.SizedDecay
import P.ThetaNullHeights.PDerivationLifts.Neron
import P.ThetaNullHeights.SymmetricForms.FactsHprodMvPolynomial
import P.EffectiveVojtaInequality.SizedFunctionFields.HGGHcard2
import P.ThetaNullHeights.SiegelMatrices.UnfoldHgood
import P.EffectiveAbelianVarieties.ThetaNullHeights.AdjoinIdentity
import P.ThetaNullHeights.SymmetricForms.HevenNe
import P.EffectiveAbelianVarieties.ThetaNullHeights.SummableMulOfSummableNormSummable
import P.EffectiveAbelianVarieties.ThetaNullHeights.MvPolynomial
import P.ThetaNullHeights.SymmetricForms.FieldDerivation
import P.ThetaNullHeights.GradedReductionModels.HgoodHrank
import P.ThetaNullHeights.SymmetricForms.Neron3
import P.EffectiveFunctionFields.DivisorialForms.SizedCard
import P.ThetaNullHeights.SymmetricForms.HchainRel
import P.ThetaNullHeights.SymmetricForms.HaveIOfFinite
import P.ThetaNullHeights.SymmetricForms.MvPolynomialInductionOn
import P.ThetaNullHeights.SpecialisedColumns.PolynomialMvPolynomial
import P.ThetaNullHeights.SpecialisedColumns.ConeCharZeroConditionRow
import P.ThetaNullHeights.SymmetricForms.Neron
import P.ThetaNullHeights.SpecialisedColumns.SubmoduleSpan2
import P.ThetaNullHeights.SymmetricForms.TraceAlgebraMap
import P.ThetaNullHeights.SymmetricForms.ValuationCondition
import P.ThetaNullHeights.SymmetricForms.PushNot2
import P.EffectiveFunctionFields.PrimitiveElementModels.LiftCondition
import P.ThetaNullHeights.SizedThetaPresentations.EvenCarrierEvenCondition
import P.ThetaNullHeights.SymmetricForms.HeightsLemmas
import P.ThetaNullHeights.SiegelMatrices.HdiagHGG
import P.EffectiveAbelianVarieties.ThetaNullHeights.PhaseUnivErase
import P.ThetaNullHeights.SymmetricForms.LiftLiftConditionCondition5AddLe
import P.ThetaNullHeights.SymmetricForms.PiOptionEquivProdLogHeight

namespace Arithmetic.AckermannBounds.AckWithReducibleTheory_2
open Arithmetic.AbelianHeights Arithmetic.AbelianHeights.ThetaNullHeight Arithmetic.V.EffectiveForm Arithmetic.AckermannBounds.PairFilterLogUpdateCommData Arithmetic.AckermannBounds.ComputableConstTheory ExplicitAbelianVarieties
open scoped Nat

theorem bGtDiagonal : ThetaNullHeight.BirationalData where
  bGt := iterateSuccPos
  diagonal := diagPosIsSymmDiagonal
  invertible := haveIOfFinite_3
  volume := cardInProof_75
  form := liftCondition_118
  liftCondition_183 := colHcard
  point := traceAlgebraMap
  chain := mvPolynomialInductionOn_10
  minor := submoduleSpanInProof_20
  supportMemIdeal := hchainRel
  natDegreeNatDegreePos := fractionRingAlgebraicClosure_2
  formsImpl := neron_4
  projection := liftCondition_164
  levelZero := neron_5
  sections := neronKeyElim
  kernel := boxBlock
  algebraicIndependentIdentity := factsHprodMvPolynomial
  specIdentity := hGGHcard_5
  step := subInProof_40
  all := hstepHgood
  evaluation := nontrivialMvPolynomial
  fieldDerivation := fieldDerivation
  algebraicIndependentGtIdeal := charPGen
  shape := redIdentityUniv
  change := locInProof_41
  flat := hunitMapZero
  rank := nontrivialLoc_2
  separatesInProof := fieldDerivHgoodHs
  roots := hrootsRoot
  positivity := pushNotInProof_9
  degreeLeGenus := evenCarrierEvenCondition
  sized := sizedCard_2
  neron_3 := neron_3
  matrixDim_3 := hGGValuationCondition_4
  matrixInProof_75 := hgoodHrank_2
  complex := arithmeticSubmoduleMatrix_10
  points := unfoldHgood_2
  top := hdiagHGG

def factorialInProof_156 : ℕ → ℕ → ℕ := factorialInProof_114 phaseInProof_9 factorialInProof_145

theorem analyticAtInProof_7 : LiftPositivityCondition_3 factorialInProof_156 :=
  hadmissibleHdropHyp liftCondition_153 sizedDecay hsizeDecay (equivArrowCongr_2 hevenNe tsumAddSmulEqCMul)
    (arithmeticAbelianHeights_187 tsumAddSmulEqCMul) _ _ (phaseInProof_8 hevenNe) factorialInProof_136

theorem ackBound_31 (g n : ℕ) : factorialInProof_156 g n ≤ ack 6 (g + n + 5) := by
  have h := valuationConditionAck (le_refl 4)
  rw [Nat.add_comm _ 5]
  refine (xLeAck (c := 100) le_rfl ?_ (by omega)).trans (ackBound_8 5 5 _)
  generalize (ack 4)^[5] = H at h
  have h₁ := powBoundInProof_882 h g n
  have h₂ := (factorialLePow_8 h g).trans (h.powLeSize le_rfl (Nat.le_add_right g n))
  have hg : g ≤ H^[0] (g + n) := Nat.le_add_right g n
  have hn : n ≤ H^[0] (g + n) := Nat.le_add_left n g
  unfold factorialInProof_156 factorialInProof_114
  repeat' with_reducible first
    | exact h.up ‹_› (by omega) | exact xLePow_5 h (by decide) (by omega) | apply factorialLePow_10 h | apply h.add_memInProof
    | apply h.mulLeMax | apply h.derivIdealSheafIterate_pow_le | apply h.factorialLeExp

theorem ackGt_13 : MatrixSiegelCondition_20 (arithmeticDual_2 factorialInProof_156) fun g n M d => ack 23 (g + n + M + d + 5) :=
  ackGt_9 bGtDiagonal analyticAtInProof_7

theorem ackGt_21 : MatrixSiegelCondition_20 (fun g n => (ack 9 (g + n + 5))!) fun g n M d => ack 23 (g + n + M + d + 5) :=
  fun g n => ⟨Nat.factorial_pos _, fun M hM hd => (ackGt_13 g n).2 M hM
    ((Nat.dvd_factorial (ackGt_13 g n).1 (ackBound_22 ackBound_31 g n)).trans hd)⟩

end Arithmetic.AckermannBounds.AckWithReducibleTheory_2
