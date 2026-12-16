module

public import P.RationalPointApproximation.PlaceApproximation.ArithmeticAction
import P.GaloisGeometryBaseChange.FixedSubsystems.PolynomialIffLeHeight
import P.RationalPointApproximation.RationalPointSteps.ToExt
import P.Framework.ArakelovDegreeBounds.BoundedStepFiltrations.ExactModel
import P.Framework.SubmoduleSystems.L2Filtrations.TendstoGeAtTop
import P.Framework.ArakelovDegreeBounds.BoundedStepFiltrations.MidLeDist

@[expose] public section

noncomputable section

namespace ArtinLSeries.PlaceApproximation.BallMemNhdsAbsNegTheory

open ArithmeticProofFramework ArithmeticProofFramework.RadialMetricAction ArithmeticProofFramework.ResidueGeometry ZeroFreeHalfPlane.Field ArtinLSeries.PlaceApproximation.ClosedImpl
open scoped NNReal NumberField

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem distBound_29 (h : Ext L) {z : h.W.M.F} (hz : z.firstMoment = 0) {J : Finset MixedAlphabetIndex} (hJImpl : RenamingDisjointCondition J z)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ z' : h.W.M.F, CardFilterCondition z' ∧ StepConditionCondition z' ∧ RenamingDisjointCondition J z' ∧ dist z z' ≤ ε := by
  have hm : ArithmeticProofFramework.totalRank (h.W.M.Sub Unit) = 1 := by rw [FiniteMassSubmoduleSystem.matrixEqRange]; exact h.W.mass
  obtain ⟨A, hA⟩ : ∃ A : ℝ≥0, dist z (z.truncate A) < ε := by
    obtain ⟨A, hA⟩ :=
      ((ArithmeticProofFramework.L2Filtration.IntegralMapAemeasurableTheory.tendstoGeAtTop z).eventually (Metric.ball_mem_nhds z hε)).exists
    exact ⟨A, by rw [dist_comm]; exact hA⟩
  refine ⟨(z.truncate A).shiftByNegFirstMoment, L2Filtration.valueEqZero_13 hm _, ⟨A + |(z.truncate A).firstMoment|, ?_⟩, ?_, ?_⟩
  · have hr := (ArithmeticProofFramework.ResidueGeometry.stepCondition_2 A z).natAbsInProof (-(z.truncate A).firstMoment)
    rw [abs_neg] at hr
    exact hr
  · exact ZeroFreeHalfPlane.Field.ClearValueHdistTheory.toExtInProof_10 (ZeroFreeHalfPlane.Field.DisjointUnionRightRenamingTheory.MulLeMulIffOfPosLeftCeilNegTheory.disjointUnionRight hJImpl A)
  · have h1 := L2Filtration.distIdentity_12 hm z (z.truncate A).shiftByNegFirstMoment
    have h2 := L2Filtration.distIdentity_12 hm z (z.truncate A)
    rw [L2Filtration.midEq hm, L2Filtration.valueEqZero_13 hm, hz, sub_zero] at h1
    rw [hz] at h2
    have hle : dist z (z.truncate A).shiftByNegFirstMoment ^ 2 ≤ dist z (z.truncate A) ^ 2 := by
      rw [h1, h2]; nlinarith [sq_nonneg ((0:ℝ) - (z.truncate A).firstMoment)]
    nlinarith [dist_nonneg (x := z) (y := (z.truncate A).shiftByNegFirstMoment), dist_nonneg (x := z) (y := z.truncate A)]

end ArtinLSeries.PlaceApproximation.BallMemNhdsAbsNegTheory
