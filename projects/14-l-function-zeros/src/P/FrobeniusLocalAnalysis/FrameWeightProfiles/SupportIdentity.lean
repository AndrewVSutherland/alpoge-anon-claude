module

public import P.FrobeniusLocalAnalysis.FrameWeightProfiles.CardInfinitePlaceCondition
public import P.GaloisPrimeEstimates.ResidueMeasureConditions.AlgebraMapLogCondition
public import P.FrobeniusLocalAnalysis.FrameWeightProfiles.MatrixBound
public import P.FrobeniusLocalAnalysis.FrameWeightProfiles.InfinitePlaceLocalResolutionData3

@[expose] public section

noncomputable section

open scoped NNReal BigOperators NumberField

namespace ArtinLSeries.IsGaloisProdCongrTheory.ToNNRealCoeToNNRealTheory

open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction ZeroFreeHalfPlane ZeroFreeHalfPlane.Field ArtinLSeries.LocalResolutionData

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem supportIdentity (hH : QuantitativeImpl.NeZeroMeasurableConditionCondition L) : ∀ infinitePlaceInProof k : ℕ, ∃ k' c : ℕ, ∀ E : LocalResolutionData L, E.SubringLamCondition c →
    ∀ {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] (detEqFromCols : κ → ι) (m q q' : ℕ)
      [NeZero q] [NeZero q'] (X : κ → MixedSampleSpace → expIdentity E.w.D q) (Xb : ι → MixedSampleSpace → expIdentity E.w.D q'),
      E.CardInfinitePlaceCondition infinitePlaceInProof detEqFromCols m q q' X Xb →
    ∀ (r : ℕ) (Θ : ι → MeasurableBddAboveCarrier L) (s : ℝ), (∀ b, MeasurableBddAboveCarrier.subringInProof_3 E.g m (Θ b)) → (∀ b, E.NeZeroSubmoduleCondition m r (E.Z ^ k')⁻¹ (Θ b)) →
      E.NumberFieldCloseLogHeightSetupData m r q → E.NumberFieldCloseLogHeightSetupData m r q' → (r : ℝ) ≤ E.Z ^ 3 → s ≤ E.A → E.g.β ≤ s →
    ∀ (a : MeasurableBddAboveCarrier L) (k₁ : κ), E.MatrixPosCardBitsData m a q →
      conePairing (E.S.polynomialIdentity (E.ℛ.fractionRingAlgebraMap (Θ (detEqFromCols k₁)) q (X k₁))) (E.S.polynomialIdentity (boxSum (Finset.univ.filter fun b => b ≠ detEqFromCols k₁) (fun b => E.ℛ.fractionRingAlgebraMap (Θ b) q' (Xb b)) ⊞₂
               (s / E.A).toNNReal • E.artinLSeriesLocalResolutionData_2 detEqFromCols X Xb)) -
               conePairing (E.ℛ.fractionRingAlgebraMap (Θ (detEqFromCols k₁)) q (X k₁)) (boxSum (Finset.univ.filter fun b => b ≠ detEqFromCols k₁) (fun b => E.ℛ.fractionRingAlgebraMap (Θ b) q' (Xb b)) ⊞₂
               (s / E.A).toNNReal • E.artinLSeriesLocalResolutionData_2 detEqFromCols X Xb) ≤ (E.Z ^ k)⁻¹ ∧
      -(E.Z ^ k)⁻¹ ≤ conePairing (E.ℛ.fractionRingAlgebraMap a q (X k₁)) (boxSum (Finset.univ.filter fun b => b ≠ detEqFromCols k₁) (fun b => E.ℛ.fractionRingAlgebraMap (Θ b) q' (Xb b)) ⊞₂
          (s / E.A).toNNReal • E.artinLSeriesLocalResolutionData_2 detEqFromCols X Xb) := by
  intro infinitePlaceInProof k
  obtain ⟨k', cr, hr⟩ := IsGaloisREqTheory.infinitePlaceLocalResolutionData_2 (L := L) infinitePlaceInProof (k + 1)
  obtain ⟨cl, hl⟩ := IsGaloisREqTheory.matrixBound_101 (L := L) infinitePlaceInProof
  refine ⟨k', max cr cl + k + 10, ?_⟩
  intro E hE ι κ _ _ _ _ detEqFromCols m q q' _ _ X Xb hF r Θ s hdiscInProof_2 hInsertNotMem hSqImpl hcardHf hr3Impl hsA hSStrictBound a k₁ elimSym_2
  have hcrImpl : cr ≤ max cr cl + k + 10 := by omega
  have hclImpl : cl ≤ max cr cl + k + 10 := by omega
  have hToNNReal : E.MatrixPosCardBitsData m (Θ (detEqFromCols k₁)) q := ⟨elimSym_2.1, elimSym_2.2.1, elimSym_2.2.2.1, hdiscInProof_2 _, elimSym_2.2.2.2.2⟩
  have h1 := hr E (hE.mono hcrImpl) detEqFromCols m q q' X Xb hF r Θ s hdiscInProof_2 hInsertNotMem hSqImpl hcardHf hr3Impl hsA hSStrictBound k₁
  have h2 := hl E (hE.mono hclImpl) detEqFromCols m q q' X Xb hF Θ s hdiscInProof_2 hsA hSStrictBound (Θ (detEqFromCols k₁)) k₁ hToNNReal
  have h3 := hl E (hE.mono hclImpl) detEqFromCols m q q' X Xb hF Θ s hdiscInProof_2 hsA hSStrictBound a k₁ elimSym_2
  have hZ1 : (1 : ℝ) ≤ E.Z := le_trans (by norm_num) E.hZBound
  have hZ0 : (0 : ℝ) < E.Z := lt_of_lt_of_le one_pos hZ1
  have coefficientNormInProof : (1 : ℝ) ≤ E.sc.T := le_trans (by norm_num) E.sc.tEqLeSelfPowLe
  have hT0Impl : (0 : ℝ) < E.sc.T := lt_of_lt_of_le one_pos coefficientNormInProof
  have coefficientNormMvPolynomial : (E.sc.T ^ E.matrixInProof_11)⁻¹ ≤ (E.sc.T ^ 3)⁻¹ :=
    inv_anti₀ (pow_pos hT0Impl _) (pow_le_pow_right₀ coefficientNormInProof (by have := hE.1; omega))
  have he : E.sc.e * E.sc.T ^ 2 ≤ E.sc.T⁻¹ := by
    calc E.sc.e * E.sc.T ^ 2 ≤ (E.sc.T ^ 3)⁻¹ * E.sc.T ^ 2 :=
          mul_le_mul_of_nonneg_right (E.logBound.1.1.1.trans coefficientNormMvPolynomial) (sq_nonneg _)
      _ = E.sc.T⁻¹ := by
          rw [show E.sc.T ^ 3 = E.sc.T ^ 2 * E.sc.T by ring, mul_inv, mul_comm, ← mul_assoc,
            mul_inv_cancel₀ (pow_ne_zero _ hT0Impl.ne'), one_mul]
  have updateInProof_20 : E.sc.T⁻¹ ≤ (E.Z ^ (k + 1))⁻¹ :=
    inv_anti₀ (pow_pos hZ0 _) ((pow_le_pow_right₀ hZ1 (by omega : k + 1 ≤ max cr cl + k + 10)).trans hE.2.1)
  have hzkImpl : 0 ≤ (E.Z ^ k)⁻¹ := inv_nonneg.2 (pow_nonneg hZ0.le _)
  have hPowEqInvNonneg_2 : 0 ≤ (E.Z ^ (k + 1))⁻¹ := inv_nonneg.2 (pow_nonneg hZ0.le _)
  have hsum : (E.Z ^ (k + 1))⁻¹ + (E.Z ^ (k + 1))⁻¹ ≤ (E.Z ^ k)⁻¹ := by
    have hAlgebraicIndependentGt : E.Z⁻¹ ≤ (2 : ℝ)⁻¹ := inv_anti₀ (by norm_num) (le_trans (by norm_num) E.hZBound)
    have h := mul_le_mul_of_nonneg_left hAlgebraicIndependentGt hzkImpl
    rw [pow_succ, mul_inv]
    linarith
  constructor
  · linarith
  · linarith

end ArtinLSeries.IsGaloisProdCongrTheory.ToNNRealCoeToNNRealTheory

end
