module

public import P.FrobeniusLocalAnalysis.FrameWeightProfiles.LocalResolutionDataIndex
import P.FrobeniusLocalAnalysis.LowDigitEstimates.ToExtNeZero
import P.FrobeniusLocalAnalysis.FrameWeightProfiles.LogToNNReal
import P.FrobeniusLocalAnalysis.WeightedFiltrationPairings.MatrixLePow
import P.FrobeniusLocalAnalysis.PrimeSupportAssembly.LocalResolutionData

@[expose] public section

noncomputable section

open MeasureTheory
open scoped NNReal BigOperators NumberField

namespace ArtinLSeries.IsGaloisSqrtTheory.IntegralZeroIoiTheory

open ZeroFreeHalfPlane ZeroFreeHalfPlane.Field ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

namespace ClsPrimesCondition

open Classical

theorem idealInclusionLocalResolutionData (E : LocalResolutionData L) (τ : L ≃ₐ[ℚ] L) (j f : ℕ) (τ' : L ≃ₐ[ℚ] L) (d : ℕ) (μ : ℝ) :
    (E.idealInclusion (LocalResolutionData.artinLSeriesLocalResolutionData τ j f) τ' d μ : ℝ) =
      if τ' = τ ∧ d < f ∧ j < E.intermediateFieldAlgebraicClosure then (E.framePre_2 j).indicator (1 : ℝ → ℝ) μ else 0 := by
  have h : ∀ j' : ℕ, (if d < LocalResolutionData.artinLSeriesLocalResolutionData τ j f τ' j' then (E.framePre_2 j').indicator (1 : ℝ → ℝ≥0) μ
      else 0) = if j' = j then (if τ' = τ ∧ d < f then (E.framePre_2 j).indicator (1 : ℝ → ℝ≥0) μ else 0)
      else 0 := by
    intro j'
    by_cases hj : j' = j
    · subst hj
      by_cases hτ : τ' = τ <;> simp [LocalResolutionData.artinLSeriesLocalResolutionData, hτ]
    · simp [LocalResolutionData.artinLSeriesLocalResolutionData, hj]
  simp only [LocalResolutionData.idealInclusion]
  rw [Finset.sum_congr rfl fun j' _ => h j']
  simp only [Finset.sum_ite_eq', Finset.mem_range]
  by_cases hμ : μ ∈ E.framePre_2 j <;> by_cases hτ : τ' = τ <;> by_cases hd : d < f <;>
    by_cases hj : j < E.intermediateFieldAlgebraicClosure <;> simp [hμ, hτ, hd, hj]

theorem valueNonneg_449 (E : LocalResolutionData L) : 0 ≤ E.localResolutionData_2 := by
  have h2 : (2 : ℝ) ≤ E.N₁ := by exact_mod_cast E.hLe_11
  show 0 ≤ ((E.N₁ : ℝ) - 1) * E.g.η
  exact mul_nonneg (by linarith) E.g.hValuePos_2.le

theorem ioiIdentity_26 (E : LocalResolutionData L) (τ : L ≃ₐ[ℚ] L) (j f : ℕ) (τ' : L ≃ₐ[ℚ] L) (d : ℕ) :
    ∫ μ in Set.Ioi (0 : ℝ), (E.idealInclusion (LocalResolutionData.artinLSeriesLocalResolutionData τ j f) τ' d μ : ℝ) *
        E.idealInclusion (LocalResolutionData.artinLSeriesLocalResolutionData τ j f) τ' d μ / μ =
      if τ' = τ ∧ d < f ∧ j < E.intermediateFieldAlgebraicClosure then E.localResolutionData_2 else 0 := by
  simp_rw [idealInclusionLocalResolutionData]
  by_cases h : τ' = τ ∧ d < f ∧ j < E.intermediateFieldAlgebraicClosure
  · simp only [if_pos h]
    have hlo : 0 < E.expInProof_12 j := mul_pos E.g.hValuePos (Real.exp_pos _)
    have e : (fun μ : ℝ => (E.framePre_2 j).indicator (1 : ℝ → ℝ) μ * (E.framePre_2 j).indicator 1 μ / μ) =
        fun μ => (Set.Ioc (E.expInProof_12 j) (E.expInProof_12 j * Real.exp E.localResolutionData_2)).indicator (1 : ℝ → ℝ) μ * 1 / μ := by
      funext μ
      rw [IoiMeasurableSetIoiTheory.iocIdentity_4 E j]
      by_cases hμ : μ ∈ Set.Ioc (E.expInProof_12 j) (E.expInProof_12 j * Real.exp E.localResolutionData_2) <;> simp [hμ]
    rw [e, IoiMeasurableSetIoiTheory.mulEqLog_2 hlo
      (le_mul_of_one_le_right hlo.le (Real.one_le_exp (valueNonneg_449 E))),
      mul_div_cancel_left₀ _ hlo.ne', Real.log_exp]
  · simp only [if_neg h, mul_zero, zero_div, integral_zero]

theorem idealInclusionLeMul (E : LocalResolutionData L) (τ : L ≃ₐ[ℚ] L) (j f m : ℕ) :
    rangeIoi_5 m (E.idealInclusion (LocalResolutionData.artinLSeriesLocalResolutionData τ j f)) (E.idealInclusion (LocalResolutionData.artinLSeriesLocalResolutionData τ j f)) ≤
      f * ((E.N₁ : ℝ) * E.g.η) := by
  have hlen := valueNonneg_449 E
  unfold rangeIoi_5 rangeIoi
  simp_rw [ioiIdentity_26]
  have htermImpl : ∀ (τ' : L ≃ₐ[ℚ] L) (d : ℕ), (if τ' = τ ∧ d < f ∧ j < E.intermediateFieldAlgebraicClosure then E.localResolutionData_2 else 0) ≤
      if τ' = τ then E.localResolutionData_2 * (if (d : ℝ) < f then 1 else 0) else 0 := by
    intro τ' d
    by_cases hτ : τ' = τ <;> by_cases hd : d < f <;> by_cases hj : j < E.intermediateFieldAlgebraicClosure <;> simp [hτ, hd, hj, hlen]
  have hJImpl : E.localResolutionData_2 ≤ E.N₁ * E.g.η := by
    show ((E.N₁ : ℝ) - 1) * E.g.η ≤ E.N₁ * E.g.η
    exact mul_le_mul_of_nonneg_right (by linarith) E.g.hValuePos_2.le
  calc ∑ τ', ∑ d ∈ Finset.range m, (if τ' = τ ∧ d < f ∧ j < E.intermediateFieldAlgebraicClosure then E.localResolutionData_2 else 0)
      ≤ ∑ τ', ∑ d ∈ Finset.range m, (if τ' = τ then E.localResolutionData_2 * (if (d : ℝ) < f then 1 else 0) else 0) :=
        Finset.sum_le_sum fun τ' _ => Finset.sum_le_sum fun d _ => htermImpl τ' d
    _ = E.localResolutionData_2 * ∑ d ∈ Finset.range m, (if (d : ℝ) < f then (1 : ℝ) else 0) := by
        rw [Finset.sum_eq_single τ (fun b _ hb => by simp [hb]) (fun h => absurd (Finset.mem_univ τ) h)]
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun d _ => if_pos rfl
    _ ≤ E.localResolutionData_2 * f := mul_le_mul_of_nonneg_left (IoiMeasurableSetIoiTheory.rangeLeM m f) hlen
    _ ≤ f * ((E.N₁ : ℝ) * E.g.η) := by
        rw [mul_comm]
        exact mul_le_mul_of_nonneg_left hJImpl (Nat.cast_nonneg _)

end ClsPrimesCondition

theorem idealInclusionLePow : ∃ c : ℕ, ∀ E : LocalResolutionData L, E.SubringLamCondition c →
    ∀ (m q : ℕ) [NeZero q] (τ : L ≃ₐ[ℚ] L) (j f : ℕ) (X : MixedSampleSpace → expIdentity E.w.D q),
      E.MatrixPosCardBitsData m (E.idealInclusion (LocalResolutionData.artinLSeriesLocalResolutionData τ j f)) q → IsUniformLocal X →
      radius (E.ℛ.fractionRingAlgebraMap (E.idealInclusion (LocalResolutionData.artinLSeriesLocalResolutionData τ j f)) q X) ^ 2 ≤
        f * ((E.N₁ : ℝ) * E.g.η) + (E.sc.T ^ 2)⁻¹ := by
  refine ⟨4, ?_⟩
  intro E hE m q _ τ j f X hF hX
  have hc4Impl : 4 ≤ E.matrixInProof_11 := hE.1
  have hc2Impl : 2 ≤ E.matrixInProof_11 := by omega
  have addBoundCls : lamInProof E.w E.sc E.matrixInProof_11 E.B m (E.idealInclusion (LocalResolutionData.artinLSeriesLocalResolutionData τ j f)) :=
    ⟨hF.1, hF.2.1, E.g, E.logBound, E.hMulLeB, hF.2.2.2.1⟩
  have h1 := ArtinLSeries.QuantitativeNeZeroSubmoduleDepthData.matrixLePow E.ℛ (by omega) hc2Impl addBoundCls addBoundCls hF.2.2.2.2 hX
  rw [RadialMetricAction.matrixEqPow] at h1
  have h1Impl := (abs_le.mp h1).2
  have coefficientNormInProof : (1 : ℝ) ≤ E.sc.T := le_trans (by norm_num) E.sc.tEqLeSelfPowLe
  have hT2Impl : 0 < E.sc.T ^ 2 := pow_pos (by linarith) 2
  have hEBound : E.sc.e * E.sc.T ^ 2 ≤ (E.sc.T ^ 2)⁻¹ := by
    have he : E.sc.e ≤ (E.sc.T ^ E.matrixInProof_11)⁻¹ := E.logBound.1.1.1
    have hp : E.sc.T ^ 4 ≤ E.sc.T ^ E.matrixInProof_11 := pow_le_pow_right₀ coefficientNormInProof hc4Impl
    have h4 : E.sc.e ≤ (E.sc.T ^ 4)⁻¹ := he.trans (inv_anti₀ (pow_pos (by linarith) 4) hp)
    calc E.sc.e * E.sc.T ^ 2 ≤ (E.sc.T ^ 4)⁻¹ * E.sc.T ^ 2 := mul_le_mul_of_nonneg_right h4 hT2Impl.le
      _ = (E.sc.T ^ 2)⁻¹ := by
          rw [show E.sc.T ^ 4 = E.sc.T ^ 2 * E.sc.T ^ 2 by ring, mul_inv, mul_assoc, inv_mul_cancel₀ hT2Impl.ne',
            mul_one]
  have hg := ClsPrimesCondition.idealInclusionLeMul E τ j f m
  linarith

end ArtinLSeries.IsGaloisSqrtTheory.IntegralZeroIoiTheory

end
