module

public import P.FrobeniusLocalAnalysis.FrameWeightProfiles.ArtinLSeriesLocalResolutionData
public import P.GaloisPrimeEstimates.ResidueMeasureConditions.AlgebraMapLogCondition
public import P.FrobeniusLocalAnalysis.FrameWeightProfiles.NLeMToNNRealLeToNNReal
public import P.FrobeniusLocalAnalysis.FrameWeightProfiles.MatrixLePow
public import P.FrobeniusLocalAnalysis.IntegralBasisDigits.PowBound
public import P.FrobeniusLocalAnalysis.WeightedFiltrationPairings.MatrixLePow
public import P.FrobeniusLocalAnalysis.MixedRadixResidues.PowEqLog

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ArtinLSeries.LocalResolutionData.NLeMDepthLeTheory
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction IsCompleteCAT0 ZeroFreeHalfPlane ZeroFreeHalfPlane.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem idealInclusionBound_6 (hH : QuantitativeImpl.NeZeroMeasurableConditionCondition L) : ∀ k : ℕ, ∃ c : ℕ, ∀ E : LocalResolutionData L, E.SubringLamCondition c →
    ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (f : ι → MvPolynomialSubringCondition L) (n m F : ℕ) (Λ : ℝ) (q : ℕ) [NeZero q]
      (X : MixedSampleSpace → expIdentity E.w.D q) (a : ι) (τ : L ≃ₐ[ℚ] L) (i : ℕ), E.NLeMDepthLeDisjointNLeMData f n m F Λ → f a τ i ≠ 0 →
      IntegralIdentityLogCondition E.w E.sc m q → E.TopCondition m (2 * F) q → (q : ℝ) * E.Υ ≤ Real.exp (E.Z ^ 2) → IsUniformLocal X →
      E.S.b (E.ℛ.fractionRingAlgebraMap (E.idealInclusion (artinLSeriesLocalResolutionData τ i (f a τ i))) q X)
          (E.S.isUnitIffEval (E.A • E.ℛ.fractionRingAlgebraMap (E.coneAckMembershipNe (E.toNNRealInProof_13 (E.localStarCondition (artinLSeriesLocalResolutionData_3 f) (E.logInProof_8 (τ, i))) F
            (E.logInProof_8 (τ, i)))) q X)) ≤
        E.S.b (E.ℛ.fractionRingAlgebraMap (E.idealInclusion (artinLSeriesLocalResolutionData τ i (f a τ i))) q X)
          (E.S.isUnitIffEval (E.A • E.ℛ.fractionRingAlgebraMap (E.coneAckMembershipNe (E.logToNNReal (E.localStarCondition (artinLSeriesLocalResolutionData_3 f)) F)) q X)) +
          E.g.β * (E.Z ^ k)⁻¹ := by
  classical
  intro k
  obtain ⟨c₁, h₁⟩ := NLeMHantiTheory.matrixLePow_25 hH (2 * k + 6)
  obtain ⟨c₂, h₂⟩ := ArtinLSeries.LocalResolutionData.powBoundInProof_44 (L := L)
  refine ⟨max (max c₁ c₂) (2 * k + 9), fun E hE ι _ _ f n m F Λ q _ X a τ i hI hfaImpl hAdm hPosIdentity hTopIdentity_3 hX => ?_⟩
  have hCoeffMemExpBound : E.SubringLamCondition c₁ := hE.mono (le_trans (le_max_left _ _) (le_max_left _ _))
  have monicInProof_35 : E.SubringLamCondition c₂ := hE.mono (le_trans (le_max_right _ _) (le_max_left _ _))
  have hMonoIdentity : E.SubringLamCondition (2 * k + 9) := hE.mono (le_max_right _ _)
  obtain ⟨hsplit, hFV, hSubMemIdeal, analyticAtInProof_74, hContinuousIdentity, -⟩ := NLeMHantiTheory.logIdentity_65 E hI hfaImpl hAdm
  have initInProof_2 : ∀ {b : MeasurableBddAboveCarrier L}, E.MatrixPosCardBitsData m b q → lamInProof E.w E.sc E.matrixInProof_11 E.B m b :=
    fun h => ⟨h.1, h.2.1, E.g, E.logBound, E.hMulLeB, h.2.2.2.1⟩
  have hcR : 2 * k + 9 ≤ E.matrixInProof_11 := hMonoIdentity.1
  have hMatrixEqLeTrans : 1 ≤ E.matrixInProof_11 := by omega
  have hZImpl : (100 : ℝ) ≤ E.Z := E.hZBound
  have hZ0 : 0 < E.Z := by linarith
  have hZ1 : (1 : ℝ) ≤ E.Z := by linarith
  have hZT : E.Z ≤ E.sc.T := (le_self_pow₀ hZ1 (by omega : 2 * k + 9 ≠ 0)).trans hMonoIdentity.2.1
  have coefficientNormInProof : (1 : ℝ) ≤ E.sc.T := hZ1.trans hZT
  have hT0Impl : 0 < E.sc.T := by linarith
  have hPowEqMono_9 : E.sc.e * E.sc.T ^ 2 ≤ (E.Z ^ (2 * k + 6))⁻¹ := by
    have he : E.sc.e ≤ (E.sc.T ^ E.matrixInProof_11)⁻¹ := E.logBound.1.1.1
    have h1 : (E.sc.T ^ E.matrixInProof_11)⁻¹ ≤ (E.sc.T ^ (2 * k + 8))⁻¹ :=
      inv_anti₀ (by positivity) (pow_le_pow_right₀ coefficientNormInProof (by omega))
    have h2 : (E.sc.T ^ (2 * k + 8))⁻¹ * E.sc.T ^ 2 = (E.sc.T ^ (2 * k + 6))⁻¹ := by
      rw [show 2 * k + 8 = (2 * k + 6) + 2 by ring, pow_add]
      field_simp
    have h3 : (E.sc.T ^ (2 * k + 6))⁻¹ ≤ (E.Z ^ (2 * k + 6))⁻¹ :=
      inv_anti₀ (by positivity) (pow_le_pow_left₀ hZ0.le hZT _)
    calc E.sc.e * E.sc.T ^ 2 ≤ (E.sc.T ^ (2 * k + 8))⁻¹ * E.sc.T ^ 2 :=
          mul_le_mul_of_nonneg_right (he.trans h1) (by positivity)
      _ = (E.sc.T ^ (2 * k + 6))⁻¹ := h2
      _ ≤ (E.Z ^ (2 * k + 6))⁻¹ := h3
  have hβ : E.Z ^ (2 * k + 6) ≤ E.g.β := by
    have hPowBound_72 : E.sc.T ^ E.matrixInProof_11 ≤ E.g.β := E.logBound.1.2.2.2.1
    calc E.Z ^ (2 * k + 6) ≤ E.sc.T ^ (2 * k + 6) := pow_le_pow_left₀ hZ0.le hZT _
      _ ≤ E.sc.T ^ E.matrixInProof_11 := pow_le_pow_right₀ coefficientNormInProof (by omega)
      _ ≤ E.g.β := hPowBound_72
  have hw := (E.ℛ.topInProof_2 X (initInProof_2 hContinuousIdentity) hAdm hX).eNNRealLeBall
  have hu := (E.ℛ.topInProof_2 X (initInProof_2 hFV) hAdm hX).eNNRealLeBall
  have hvImpl := (E.ℛ.topInProof_2 X (initInProof_2 hSubMemIdeal) hAdm hX).eNNRealLeBall
  have hu' := (E.ℛ.topInProof_2 X (initInProof_2 analyticAtInProof_74) hAdm hX).eNNRealLeBall
  have sqrtLog_7 : ∀ {b : MeasurableBddAboveCarrier L}, E.MatrixPosCardBitsData m b q → radius (E.ℛ.fractionRingAlgebraMap b q X) ≤ E.Z := by
    intro b hb
    have h := h₂ E monicInProof_35 m q b X hb hX
    have h0 := RadialMetricAction.valueNonneg (E.ℛ.fractionRingAlgebraMap b q X)
    nlinarith
  have hred := h₁ E hCoeffMemExpBound f n m F Λ q X a τ i hI hfaImpl hAdm hPosIdentity hX
  have huv := ArtinLSeries.QuantitativeNeZeroSubmoduleDepthData.powLeMatrix_5 E.ℛ hMatrixEqLeTrans (initInProof_2 hFV) (initInProof_2 hSubMemIdeal) hAdm hAdm hX hX
  have hwv := ArtinLSeries.QuantitativeNeZeroSubmoduleDepthData.powLeMatrix_5 E.ℛ hMatrixEqLeTrans (initInProof_2 hContinuousIdentity) (initInProof_2 hSubMemIdeal) hAdm hAdm hX hX
  have hdist : dist (E.ℛ.fractionRingAlgebraMap (E.coneAckMembershipNe (E.toNNRealInProof_13 (E.localStarCondition (artinLSeriesLocalResolutionData_3 f) (E.logInProof_8 (τ, i))) F
      (E.logInProof_8 (τ, i)))) q X ⊞₂ E.ℛ.fractionRingAlgebraMap (E.coneAckMembershipNe (NLeMHantiTheory.artinLSeriesLocalResolutionData_11 E (E.localStarCondition (artinLSeriesLocalResolutionData_3 f)) F
        (E.logInProof_8 (τ, i)))) q X) (E.ℛ.fractionRingAlgebraMap (E.coneAckMembershipNe (E.logToNNReal (E.localStarCondition (artinLSeriesLocalResolutionData_3 f)) F)) q X) ≤
        E.sc.e * E.sc.T ^ 2 := by
    have hA' := initInProof_2 analyticAtInProof_74
    rw [hsplit] at hA' ⊢
    rw [dist_comm]
    exact ArtinLSeries.QuantitativeNeZeroSubmoduleDepthData.distLePow_4 E.ℛ hMatrixEqLeTrans (initInProof_2 hFV) (initInProof_2 hSubMemIdeal) hA' hAdm hX
  exact NLeMHantiTheory.powBoundInProof_650 E k hw hu hvImpl hu' (sqrtLog_7 hContinuousIdentity) (sqrtLog_7 hSubMemIdeal) hred huv hwv hdist hPowEqMono_9 hβ

end ArtinLSeries.LocalResolutionData.NLeMDepthLeTheory

end
