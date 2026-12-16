module
public import P.GaloisReductionEstimates.RationalPointHeights.ModelCondition
import P.GaloisGeometryBaseChange.MatrixMoveHeightBounds.LogCardLeAdd
import P.Framework.BinaryFormFiltrations.SaturatedFamilies.IoiDegBound
import P.Framework.BinaryFormFiltrations.SaturatedFamilies.IoiLeENNReal
import P.Framework.SubmoduleSystems.FiniteMassSystems.LowStepFtopData
import P.Framework.SubmoduleSystems.LatticeSystemsAndDegrees.SubmoduleSystemSInf
import P.RationalPointApproximation.PlaceApproximation.IsRatExt
import P.GaloisGeometryBaseChange.ResidueStepBounds.ResIdentity
import P.GaloisGeometryBaseChange.ResidueStepBounds.StepCondition
import P.GaloisGeometryBaseChange.ResidueStepBounds.ToExt

namespace ArithmeticProofFramework.ZerosVariant
end ArithmeticProofFramework.ZerosVariant
open ArithmeticProofFramework.ZerosVariant

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ZeroFreeHalfPlane.Field
open ArithmeticProofFramework RadialMetricAction IsCompleteCAT0 ResidueGeometry

namespace Ext
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (h : Ext L) {y z : h.W.M.F}

theorem integrableGtStep_7 (hy : h.RangeStepCondition y) : Integrable fun a => h.onePoint (y.step a) := IntegralNonposBasicTheory.integrableGtStep_7 h hy

theorem heightNonneg (hy : h.RangeStepCondition y) : 0 ≤ h.heightImpl y := IntegralNonposBasicTheory.heightNonneg h hy

theorem valueEqZero_65 : h.heightImpl 0 = 0 := IntegralNonposBasicTheory.valueEqZero_65 h

theorem heightIdentity_2 (g : renamingGroup MixedAlphabetIndex) (hy : h.RangeStepCondition y) : h.heightImpl (h.W.actFiltration g y) = h.heightImpl y := IntegralNonposBasicTheory.heightIdentity_2 h g hy

theorem heightIdentity_4 (ξ : ℝ≥0) (c : ℝ) (y : h.W.M.F) : h.heightImpl ((ξ • y).shift c) = ξ * h.heightImpl y :=
  IntegralNonposBasicTheory.heightIdentity_4 h ξ c y

theorem mulIdentity_24 (hy : h.RangeStepCondition y) {δ : ℝ} (hδ : 0 < δ) :
    ∃ θ ∈ Set.Ico 0 δ, h.heightImpl (y.discretize δ θ hδ) ≤ h.heightImpl y := IntegralNonposBasicTheory.mulIdentity_24 h hy hδ

theorem heightBound_5 (hy : h.RangeStepCondition y) (a : ℝ≥0) : h.heightImpl (y.truncate a) ≤ h.heightImpl y := IntegralNonposBasicTheory.heightBound_5 h hy a

theorem isRatInProof_3 (g : renamingGroup MixedAlphabetIndex) (hy : h.RangeStepCondition y) : h.RangeStepCondition (h.W.actFiltration g y) := IntegralNonposBasicTheory.isRatInProof_3 h g hy

theorem natAbsInProof_4 (ξ : ℝ≥0) (c : ℝ) (hy : h.RangeStepCondition y) : h.RangeStepCondition ((ξ • y).shift c) := IntegralNonposBasicTheory.natAbsInProof_4 h ξ c hy

theorem inlBound_3 {δ θ : ℝ} (hδ : 0 < δ) (hy : h.RangeStepCondition y) : h.RangeStepCondition (y.discretize δ θ hδ) := IntegralNonposBasicTheory.inlBound_3 h hδ hy

theorem isRatInProof_7 (a : ℝ≥0) (hy : h.RangeStepCondition y) : h.RangeStepCondition (y.truncate a) := IntegralNonposBasicTheory.isRatInProof_7 h a hy

theorem piFiniteIccLe (hy : h.RangeStepCondition y) (hz : h.RangeStepCondition z) : h.RangeStepCondition (y ⊞₂ z) := IntegralNonposBasicTheory.piFiniteIccLe h hy hz

namespace IsRat
variable {h} {R B : ℝ}

theorem mono (hr : h.IsRat y R B) {R' B' : ℝ} (hR : R ≤ R') (hB : B ≤ B') : h.IsRat y R' B' :=
  IntegralNonposBasicTheory.mono hr hR hB

theorem aevalIff : h.IsRat 0 0 0 := IntegralNonposBasicTheory.aevalIff

theorem valuationStrictBound (hr : h.IsRat y R B) (g : renamingGroup MixedAlphabetIndex) : h.IsRat (h.W.actFiltration g y) R B := IntegralNonposBasicTheory.valuationStrictBound hr g

theorem smul (hr : h.IsRat y R B) (c : ℝ≥0) : h.IsRat (c • y) (c * R) (c * B) := IntegralNonposBasicTheory.smul hr c

theorem isMaximalIffAlgebraMap (hy : h.RangeStepCondition y) (hR : StepCondition y R) : h.IsRat y.shiftByNegFirstMoment (R + |y.firstMoment|) (h.heightImpl y) := IntegralNonposBasicTheory.isMaximalIffAlgebraMap hy hR

theorem inlConditionLeDist (hr : h.IsRat y R B) (a : ℝ≥0) : h.IsRat (y.truncate a).shiftByNegFirstMoment (a + |(y.truncate a).firstMoment|) B := IntegralNonposBasicTheory.inlConditionLeDist hr a

theorem inlBound (hr : h.IsRat y R B) {δ R' : ℝ} (hδ : 0 < δ) (hR : R + 2 * δ ≤ R') :
    ∃ w, h.RangeStepCondition w ∧ StepStepConditionCondition w δ R' ∧ h.heightImpl w ≤ B ∧ dist w y ≤ 2 * δ ∧ |w.firstMoment| ≤ 2 * δ :=
  IntegralNonposBasicTheory.inlBound hr hδ hR

end IsRat

end Ext

namespace SubmoduleMaskElimMaskData
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (h : SubmoduleMaskElimMaskData L) (p : valuationSubringInProof L) {y z : h.W.M.F}

theorem resIdentity_5 (g : renamingGroup MixedAlphabetIndex) (y : h.W.M.F) : h.resInProof p (h.W.actFiltration g y) = (h.A.res p.1.P).actFiltration g (h.resInProof p y) :=
  DistLeMulRedTheory.resIdentity_5 h p g y

theorem resIdentity_2 (y : h.W.M.F) : (h.resInProof p y).firstMoment = y.firstMoment ∧ radius (h.resInProof p y) = radius y :=
  DistLeMulRedTheory.resIdentity_2 h p y

theorem distBound_3 (y z : h.W.M.F) : dist (h.resInProof p y) (h.resInProof p z) ≤ dist y z :=
  DistLeMulRedTheory.distBound_3 h p y z

theorem stepConditionRes {δ R : ℝ} :
    (StepCondition y R → StepCondition (h.resInProof p y) R) ∧ (StepStepConditionCondition y δ R → StepStepConditionCondition (h.resInProof p y) δ R) :=
  DistLeMulRedTheory.stepConditionRes h p

theorem resIdentity_8 (x : PartitionPath MixedAlphabetIndex) (hx : x.IsFinitelySupportedFiltration) : h.resInProof p (h.W.F x) = (h.A.res p.1.P).F x :=
  DistLeMulRedTheory.resIdentity_8 h p x hx

theorem artinLSeriesEq (g : renamingGroup MixedAlphabetIndex) (y : h.W.M.F) :
    (h.surjectiveIffValuation p).isUnitIffEval (h.W.actFiltration g y) = (h.aevalEqValuationSubring p).shiftBoundSubtype g ((h.surjectiveIffValuation p).isUnitIffEval y) :=
  TendstoOrderLeOfForallPosLeAddTheory.artinLSeriesEq h p g y

theorem sumCongrEq (g : renamingGroup MixedAlphabetIndex) (z : h.W.M.F) (n : (h.surjectiveIffValuation p).T.toLatticeSystem.X) :
    (h.surjectiveIffValuation p).b (h.W.actFiltration g z) ((h.aevalEqValuationSubring p).shiftBoundSubtype g n) = (h.surjectiveIffValuation p).b z n :=
  TendstoOrderLeOfForallPosLeAddTheory.sumCongrEq h p g z n

theorem distIdentity_22 {x x' : PartitionPath MixedAlphabetIndex} (hx : x.IsFinitelySupportedFiltration) (hx' : x'.IsFinitelySupportedFiltration) :
    dist ((h.surjectiveIffValuation p).isUnitIffEval (h.W.F x)) ((h.surjectiveIffValuation p).isUnitIffEval (h.W.F x')) = dist (h.W.F x).shiftByNegFirstMoment (h.W.F x').shiftByNegFirstMoment :=
  TendstoOrderLeOfForallPosLeAddTheory.distIdentity_22 h p hx hx'

theorem matrixBound_25 (y z : h.W.M.F) : conePairing y.shiftByNegFirstMoment z.shiftByNegFirstMoment ≤ (h.surjectiveIffValuation p).b y ((h.surjectiveIffValuation p).isUnitIffEval z) :=
  TendstoOrderLeOfForallPosLeAddTheory.matrixBound_25 h p y z

theorem matrixBound_14 (y z : h.W.M.F) : conePairing y.shiftByNegFirstMoment z.shiftByNegFirstMoment ≤ conePairing (h.resInProof p y).shiftByNegFirstMoment (h.resInProof p z).shiftByNegFirstMoment :=
  TendstoOrderLeOfForallPosLeAddTheory.matrixBound_14 h p y z

theorem distEqMul_3 (hy : h.RangeStepCondition y) (hz : h.RangeStepCondition z) {R : ℝ} (hR : 0 < R) :
    dist (h.resInProof p (y ⊞₂ z)) (h.resInProof p y ⊞₂ h.resInProof p z) ^ 2 +
        2 * (conePairing (h.resInProof p y).shiftByNegFirstMoment (h.resInProof p z).shiftByNegFirstMoment - conePairing y.shiftByNegFirstMoment z.shiftByNegFirstMoment) = 8 * R * h.resMatrix p y z R :=
  IntegralNonposMulNonnegIffOfPosTheory.distEqMul_3 h p hy hz hR

theorem distBound_31 {algebraMapInProof : ℝ} (hB : h.LogPrimesLogCondition algebraMapInProof) {R R' B B' δ S : ℝ} (hy : h.IsRat y R B)
    (hz : h.IsRat z R' B') (hδ : 0 < δ) (hR : R + 2 * δ ≤ S) (hR' : R' + 2 * δ ≤ S) :
    ∃ (y' z' : h.W.M.F) (f : valuationSubringInProof L → ℝ),
      dist y' y ≤ 2 * δ ∧ dist z' z ≤ 2 * δ ∧ h.RangeStepCondition (y' ⊞₂ z') ∧ StepCondition (y' ⊞₂ z') (R + R' + 4 * δ) ∧
      h.heightImpl (y' ⊞₂ z') ≤ B + B' + algebraMapInProof * S * Real.log (2 * S / δ) ∧ (∀ q, 0 ≤ f q) ∧
      (∀ T : Finset (valuationSubringInProof L), ∑ q ∈ T, f q * h.logCard q ≤ B + B' + algebraMapInProof * S * Real.log (2 * S / δ)) ∧
      ∀ q, dist (h.resInProof q (y' ⊞₂ z')) (h.resInProof q y' ⊞₂ h.resInProof q z') ^ 2 ≤ 8 * S * f q ∧
        dist y' z' ^ 2 ≤ dist (h.resInProof q y') (h.resInProof q z') ^ 2 + 8 * S * f q :=
  IntegralNonposMulNonnegIffOfPosTheory.distBound_31 h hB hy hz hδ hR hR'

end SubmoduleMaskElimMaskData

end ZeroFreeHalfPlane.Field
