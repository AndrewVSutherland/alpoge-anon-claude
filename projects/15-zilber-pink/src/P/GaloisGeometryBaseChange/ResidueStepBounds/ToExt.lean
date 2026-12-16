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
import P.Framework.SubmoduleSystems.CAT0Geometry.BoxMatrixIdentityEq
import P.Framework.ArakelovDegreeBounds.BoundedStepFiltrations.MidLeDist
import P.Framework.PointHyperplaneModels.ModelAxioms.DistLeMeasure
import P.Framework.ArakelovDegreeBounds.BoundedStepFiltrations.ExactModel

namespace ArithmeticProofFramework.ZerosVariant
end ArithmeticProofFramework.ZerosVariant
open ArithmeticProofFramework.ZerosVariant

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ZeroFreeHalfPlane.Field.IntegralNonposMulNonnegIffOfPosTheory
open ArithmeticProofFramework RadialMetricAction IsCompleteCAT0 ResidueGeometry

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (h : SubmoduleMaskElimMaskData L) (p : valuationSubringInProof L) {y z : h.W.M.F}

theorem subEqOne_2 : ArithmeticProofFramework.totalRank (h.W.M.Sub Unit) = 1 := FiniteMassSubmoduleSystem.matrixEqRange.trans h.W.mass

theorem resEqOne (q : valuationSubringInProof L) : ArithmeticProofFramework.totalRank ((h.A.res q.1.P).M.Sub Unit) = 1 :=
  FiniteMassSubmoduleSystem.matrixEqRange.trans (h.A.res q.1.P).mass

theorem integrableOnEqIoi {X : Type*} [MetricSpace X] [RadialMetricAction X] (a b : X) :
    dist a b ^ 2 = radius a ^ 2 + radius b ^ 2 - 2 * conePairing a b := by
  unfold conePairing; ring

theorem distEqRes (q : valuationSubringInProof L) (y z : h.W.M.F) :
    dist (h.resInProof q (y ⊞₂ z)) (h.resInProof q y ⊞₂ h.resInProof q z) ^ 2 +
        2 * (conePairing (h.resInProof q y).shiftByNegFirstMoment (h.resInProof q z).shiftByNegFirstMoment - conePairing y.shiftByNegFirstMoment z.shiftByNegFirstMoment) =
      2 * (radius (h.resInProof q y ⊞₂ h.resInProof q z).shiftByNegFirstMoment ^ 2 -
        conePairing (h.resInProof q (y ⊞₂ z)).shiftByNegFirstMoment (h.resInProof q y ⊞₂ h.resInProof q z).shiftByNegFirstMoment) := by
  have hW := subEqOne_2 h
  have hR := resEqOne h q
  obtain ⟨m1, n1⟩ := DistLeMulRedTheory.resIdentity_2 h q y
  obtain ⟨prodEqMul, n2Impl⟩ := DistLeMulRedTheory.resIdentity_2 h q z
  obtain ⟨maxLeMaxRightMap, toNNRealSubmodule⟩ := DistLeMulRedTheory.resIdentity_2 h q (y ⊞₂ z)
  have mv : (h.resInProof q y ⊞₂ h.resInProof q z).firstMoment = y.firstMoment + z.firstMoment := by rw [L2Filtration.addIdentity, m1, prodEqMul]
  have toSubmoduleInProof_3 : (h.resInProof q (y ⊞₂ z)).firstMoment = y.firstMoment + z.firstMoment := by rw [maxLeMaxRightMap, L2Filtration.addIdentity]
  have b1Impl := ZeroSmulMetricSpaceTheory.powEqMatrix y z
  have b2Impl := ZeroSmulMetricSpaceTheory.powEqMatrix (h.resInProof q y) (h.resInProof q z)
  rw [n1, n2Impl] at b2Impl
  simp only [L2Filtration.matrixIdentity_23 hR, L2Filtration.matrixIdentity_23 hW, L2Filtration.powIdentity_3 hR, mv, toSubmoduleInProof_3, m1, prodEqMul]
  rw [integrableOnEqIoi, toNNRealSubmodule, b1Impl]
  linear_combination -b2Impl

theorem distEqMul_3 (hy : h.RangeStepCondition y) (hz : h.RangeStepCondition z) {R : ℝ} (hR : 0 < R) :
    dist (h.resInProof p (y ⊞₂ z)) (h.resInProof p y ⊞₂ h.resInProof p z) ^ 2 +
        2 * (conePairing (h.resInProof p y).shiftByNegFirstMoment (h.resInProof p z).shiftByNegFirstMoment - conePairing y.shiftByNegFirstMoment z.shiftByNegFirstMoment) = 8 * R * h.resMatrix p y z R := by
  rw [distEqRes, SubmoduleMaskElimMaskData.resMatrix]
  field_simp
  ring

theorem distIdentity_31 (q : valuationSubringInProof L) (y z : h.W.M.F) :
    dist y z ^ 2 = dist (h.resInProof q y) (h.resInProof q z) ^ 2 +
      2 * (conePairing (h.resInProof q y).shiftByNegFirstMoment (h.resInProof q z).shiftByNegFirstMoment - conePairing y.shiftByNegFirstMoment z.shiftByNegFirstMoment) := by
  obtain ⟨m1, n1⟩ := DistLeMulRedTheory.resIdentity_2 h q y
  obtain ⟨prodEqMul, n2Impl⟩ := DistLeMulRedTheory.resIdentity_2 h q z
  rw [L2Filtration.matrixIdentity_23 (resEqOne h q), L2Filtration.matrixIdentity_23 (subEqOne_2 h), m1, prodEqMul]
  unfold conePairing
  rw [n1, n2Impl]
  ring

theorem distNonneg_2 (hy : h.RangeStepCondition y) (hz : h.RangeStepCondition z) {R : ℝ} (hR : 0 < R) :
    0 ≤ h.resMatrix p y z R ∧
      dist (h.resInProof p (y ⊞₂ z)) (h.resInProof p y ⊞₂ h.resInProof p z) ^ 2 ≤ 8 * R * h.resMatrix p y z R ∧
        dist y z ^ 2 ≤ dist (h.resInProof p y) (h.resInProof p z) ^ 2 + 8 * R * h.resMatrix p y z R := by
  have e := distEqMul_3 h p hy hz hR
  have i := TendstoOrderLeOfForallPosLeAddTheory.matrixBound_14 h p y z
  have d := distIdentity_31 h p y z
  have s := sq_nonneg (dist (h.resInProof p (y ⊞₂ z)) (h.resInProof p y ⊞₂ h.resInProof p z))
  have h8Impl : 0 ≤ 8 * R * h.resMatrix p y z R := by linarith
  exact ⟨(mul_nonneg_iff_of_pos_left (by positivity)).1 h8Impl, by linarith, by linarith⟩

theorem heightNonneg_4 (hy : h.RangeStepCondition y) : 0 ≤ h.heightImpl y := by
  unfold Ext.heightImpl
  rw [neg_nonneg]
  exact integral_nonpos fun a => h.valueNonpos_2 _ (hy.2 a)

theorem rangeStepStepMembership (hy : h.RangeStepCondition y) (hz : h.RangeStepCondition z) : h.RangeStepCondition (y ⊞₂ z) :=
  ⟨L2Filtration.rangeStep_4 hy.1 hz.1, L2Filtration.stepMembership (𝒟 := {U | h.W.IsStepGenerated U})
    (fun s hs hsub => FiniteMassSubmoduleSystem.submoduleSystemSSup hs hsub) (fun s hs hsub => FiniteMassSubmoduleSystem.submoduleSystemSInf hs hsub) hy.1 hz.1 hy.2 hz.2⟩

theorem antiTopUnique {x : h.W.M.F} {δ r S : ℝ} (hx : StepStepConditionCondition x δ r) (hr : r ≤ S) : StepLogCondition x δ S := by
  refine ⟨hx.1, ?_, fun a ha => hx.2.2 a (by linarith)⟩
  have e := x.anti (show -S ≤ -r by linarith)
  rw [hx.2.1] at e
  exact top_unique e

def toExtInProof_7 : h.CharZeroInjectiveCondition := ⟨∅, fun _ => L2Point.o, fun q => (h.surjectiveIffValuation q).integralIdentityEqZero⟩

theorem suppLogEqHeight_2 (x : h.W.M.F) : h.suppLog (toExtInProof_7 h) x = h.heightImpl x := by
  simp [SubmoduleMaskElimMaskData.suppLog, toExtInProof_7]

theorem distBound_31 {algebraMapInProof : ℝ} (hB : h.LogPrimesLogCondition algebraMapInProof) {R R' B B' δ S : ℝ} (hy : h.IsRat y R B)
    (hz : h.IsRat z R' B') (hδ : 0 < δ) (hR : R + 2 * δ ≤ S) (hR' : R' + 2 * δ ≤ S) :
    ∃ (y' z' : h.W.M.F) (f : valuationSubringInProof L → ℝ),
      dist y' y ≤ 2 * δ ∧ dist z' z ≤ 2 * δ ∧ h.RangeStepCondition (y' ⊞₂ z') ∧ StepCondition (y' ⊞₂ z') (R + R' + 4 * δ) ∧
      h.heightImpl (y' ⊞₂ z') ≤ B + B' + algebraMapInProof * S * Real.log (2 * S / δ) ∧ (∀ q, 0 ≤ f q) ∧
      (∀ T : Finset (valuationSubringInProof L), ∑ q ∈ T, f q * h.logCard q ≤ B + B' + algebraMapInProof * S * Real.log (2 * S / δ)) ∧
      ∀ q, dist (h.resInProof q (y' ⊞₂ z')) (h.resInProof q y' ⊞₂ h.resInProof q z') ^ 2 ≤ 8 * S * f q ∧
        dist y' z' ^ 2 ≤ dist (h.resInProof q y') (h.resInProof q z') ^ 2 + 8 * S * f q := by
  have hW := subEqOne_2 h
  have hR0Impl : 0 ≤ R := hy.range.sizeLePow hW
  have hS : 0 < S := by linarith
  obtain ⟨y', xEqZero, my, intermediateFieldAdjoin_54, valueEqZero_14, -⟩ := IntegralNonposBasicTheory.inlBound hy hδ (le_refl (R + 2 * δ))
  obtain ⟨z', subringInProof_8, idealMvPolynomial, htzImpl, totalDegreeEqElim, -⟩ := IntegralNonposBasicTheory.inlBound hz hδ (le_refl (R' + 2 * δ))
  have fb := rangeStepStepMembership h xEqZero subringInProof_8
  have key : ∀ s : Finset (valuationSubringInProof L), h.heightImpl (y' ⊞₂ z') + ∑ q ∈ s, h.logCard q * h.resMatrix q y' z' S ≤
      h.heightImpl y' + h.heightImpl z' + algebraMapInProof * S * Real.log (2 * S / δ) := by
    intro s
    have k := hB y' z' δ S hδ (by linarith) xEqZero subringInProof_8 (antiTopUnique h my hR) (antiTopUnique h idealMvPolynomial hR')
      (toExtInProof_7 h) s (by intro _ _ _ hq; simp [toExtInProof_7] at hq)
    simpa only [suppLogEqHeight_2] using k
  refine ⟨y', z', fun q => h.resMatrix q y' z' S, valueEqZero_14, totalDegreeEqElim, fb, ?_, ?_, fun q => (distNonneg_2 h q xEqZero subringInProof_8 hS).1,
    ?_, fun q => (distNonneg_2 h q xEqZero subringInProof_8 hS).2⟩
  · have e : R + R' + 4 * δ = R + 2 * δ + (R' + 2 * δ) := by ring
    rw [e]
    exact my.2.box idealMvPolynomial.2
  · have k := key ∅
    rw [Finset.sum_empty, add_zero] at k
    linarith
  · intro T
    have k := key T
    have hn := heightNonneg_4 h fb
    have e : ∑ q ∈ T, h.resMatrix q y' z' S * h.logCard q = ∑ q ∈ T, h.logCard q * h.resMatrix q y' z' S :=
      Finset.sum_congr rfl fun _ _ => mul_comm _ _
    rw [e]
    linarith

end ZeroFreeHalfPlane.Field.IntegralNonposMulNonnegIffOfPosTheory
