module
public import P.FrobeniusLocalAnalysis.LowDigitEstimates.ToExtNeZero
public import P.FrobeniusLocalAnalysis.WeightedFiltrationPairings.MatrixLePow
public import P.FrobeniusLocalAnalysis.LowDigitEstimates.TopBound

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ArtinLSeries.LocalResolutionData.NeZeroMeasureTheoryTheory.PowLePowIffLeftInvNonnegTheory
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction IsCompleteCAT0 ZeroFreeHalfPlane ZeroFreeHalfPlane.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem powBoundInProof_168 : ∃ c : ℕ, ∀ E : LocalResolutionData L, E.SubringLamCondition c →
    ∀ (m q : ℕ) [NeZero q] (a : MeasurableBddAboveCarrier L) (X : MixedSampleSpace → expIdentity E.w.D q), E.MatrixPosCardBitsData m a q → IsUniformLocal X →
      radius (E.ℛ.fractionRingAlgebraMap a q X) ≤ E.Z ^ 2 := by
  obtain ⟨cG, hG⟩ := powBoundInProof_192 (L := L)
  refine ⟨cG + 2, ?_⟩
  intro E hE m q _ a X hF hX
  have hc2Impl : 2 ≤ E.matrixInProof_11 := le_trans (by omega) hE.1
  have addBoundCls : lamInProof E.w E.sc E.matrixInProof_11 E.B m a := ⟨hF.1, hF.2.1, E.g, E.logBound, E.hMulLeB, hF.2.2.2.1⟩
  have h1 := ArtinLSeries.QuantitativeNeZeroSubmoduleDepthData.matrixLePow E.ℛ (by omega) hc2Impl addBoundCls addBoundCls hF.2.2.2.2 hX
  rw [RadialMetricAction.matrixEqPow] at h1
  have h1Impl := (abs_le.mp h1).2
  have coefficientNormInProof : (1 : ℝ) ≤ E.sc.T := le_trans (by norm_num) E.sc.tEqLeSelfPowLe
  have hEBound : E.sc.e * E.sc.T ^ 2 ≤ 1 := by
    have he : E.sc.e ≤ (E.sc.T ^ E.matrixInProof_11)⁻¹ := E.logBound.1.1.1
    have hp : E.sc.T ^ 2 ≤ E.sc.T ^ E.matrixInProof_11 := pow_le_pow_right₀ coefficientNormInProof hc2Impl
    have hpos : 0 < E.sc.T ^ E.matrixInProof_11 := by positivity
    calc E.sc.e * E.sc.T ^ 2 ≤ (E.sc.T ^ E.matrixInProof_11)⁻¹ * E.sc.T ^ E.matrixInProof_11 :=
          mul_le_mul he hp (by positivity) (inv_nonneg.mpr hpos.le)
      _ = 1 := inv_mul_cancel₀ hpos.ne'
  have hg := hG E (LocalResolutionData.SubringLamCondition.mono (by omega) hE) m a hF.2.2.2.1 hF.2.2.1
  have hZImpl : (100 : ℝ) ≤ E.Z := E.hZBound
  have hPowEqLeTrans_7 : (1 : ℝ) ≤ E.Z ^ 3 := one_le_pow₀ (by linarith)
  have hPowEqLeSelfPow : E.Z ^ 3 * 100 ≤ E.Z ^ 3 * E.Z :=
    mul_le_mul_of_nonneg_left hZImpl (pow_nonneg (by linarith) 3)
  have hsq : radius (E.ℛ.fractionRingAlgebraMap a q X) ^ 2 ≤ (E.Z ^ 2) ^ 2 := by
    have h4 : (E.Z ^ 2) ^ 2 = E.Z ^ 3 * E.Z := by ring
    rw [h4]
    nlinarith
  exact (pow_le_pow_iff_left₀ (RadialMetricAction.valueNonneg _) (by positivity) two_ne_zero).1 hsq

end ArtinLSeries.LocalResolutionData.NeZeroMeasureTheoryTheory.PowLePowIffLeftInvNonnegTheory

end
