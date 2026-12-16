module

public import P.FrobeniusLocalAnalysis.FrameWeightProfiles.CardInfinitePlaceCondition
public import P.GaloisPrimeEstimates.ResidueMeasureConditions.AlgebraMapLogCondition
public import P.FrobeniusLocalAnalysis.FrameWeightProfiles.PowLeSqrt
public import P.FrobeniusLocalAnalysis.FrameWeightProfiles.ToExtToNNReal
public import P.FrobeniusLocalAnalysis.FrameWeightProfiles.CNePolynomial
public import P.FrobeniusLocalAnalysis.FrameWeightProfiles.SupportIdentity
public import P.RationalPointApproximation.StepIntegrals.IntegralIdentityEqBoundedDegree

@[expose] public section

noncomputable section

open scoped NNReal BigOperators NumberField

namespace ArtinLSeries.LocalResolutionData

open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction ZeroFreeHalfPlane ZeroFreeHalfPlane.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem infinitePlaceLocalResolutionData (hH : QuantitativeImpl.NeZeroMeasurableConditionCondition L) : ∀ infinitePlaceInProof k : ℕ, ∃ k' c : ℕ, ∀ E : LocalResolutionData L, E.SubringLamCondition c →
    ∀ {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] (detEqFromCols : κ → ι) (m q q' : ℕ)
      [NeZero q] [NeZero q'] (X : κ → MixedSampleSpace → expIdentity E.w.D q) (Xb : ι → MixedSampleSpace → expIdentity E.w.D q'),
      E.CardInfinitePlaceCondition infinitePlaceInProof detEqFromCols m q q' X Xb →
    ∀ (r : ℕ) (Θ : ι → MeasurableBddAboveCarrier L) (s : ℝ), (∀ b, MeasurableBddAboveCarrier.subringInProof_3 E.g m (Θ b)) → (∀ b, E.NeZeroSubmoduleCondition m r (E.Z ^ k')⁻¹ (Θ b)) →
      E.NumberFieldCloseLogHeightSetupData m r q → E.NumberFieldCloseLogHeightSetupData m r q' → (r : ℝ) ≤ E.Z ^ 3 → (∀ b τ j μ, (E.A : ℝ) * (Θ b τ j μ : ℝ) ≤ s) →
      s ≤ E.A → E.g.β ≤ s →
    ∀ (a : MeasurableBddAboveCarrier L) (k₁ : κ), E.MatrixPosCardBitsData m a q →
      E.S.b (E.ℛ.fractionRingAlgebraMap a q (X k₁)) (E.S.isUnitIffEval (E.A • E.ℛ.fractionRingAlgebraMap (Θ (detEqFromCols k₁)) q (X k₁))) - E.g.β * (E.Z ^ k)⁻¹ ≤
        E.S.b (E.ℛ.fractionRingAlgebraMap a q (X k₁)) (E.S.isUnitIffEval (E.spanUniv_23 detEqFromCols Θ s X Xb)) := by
  intro infinitePlaceInProof k
  obtain ⟨kroneckerMapEqTrace, cr, hr⟩ := matrixBound_51 (L := L) (infinitePlaceInProof + 2) (k + 1)
  obtain ⟨valueEqZero_48, co, ho⟩ := ArtinLSeries.IsGaloisProdCongrTheory.ToNNRealCoeToNNRealTheory.supportIdentity hH infinitePlaceInProof (kroneckerMapEqTrace + k + 3)
  obtain ⟨cs, hs⟩ := ArtinLSeries.IsGaloisProdCongrTheory.ToNNRealCoeToNNRealTheory.cNePolynomial (L := L) infinitePlaceInProof
  obtain ⟨cm, hm⟩ := ArtinLSeries.IsGaloisProdCongrTheory.move (L := L) infinitePlaceInProof
  refine ⟨valueEqZero_48, max (max cr co) (max cs cm) + infinitePlaceInProof + k + 10, ?_⟩
  intro E hE ι κ _ _ _ _ detEqFromCols m q q' _ _ X Xb hF r Θ s hdiscInProof_2 hInsertNotMem hSqImpl hcardHf hr3Impl hbEq hsA hSStrictBound a k₁ elimSym_2
  have hM1 : cr ≤ max (max cr co) (max cs cm) := le_trans (le_max_left _ _) (le_max_left _ _)
  have hM2 : co ≤ max (max cr co) (max cs cm) := le_trans (le_max_right _ _) (le_max_left _ _)
  have hM3 : cs ≤ max (max cr co) (max cs cm) := le_trans (le_max_left _ _) (le_max_right _ _)
  have varsX_2 : cm ≤ max (max cr co) (max cs cm) := le_trans (le_max_right _ _) (le_max_right _ _)
  obtain ⟨hy0, hynImpl, hu0, hunImpl, hw0, hwn⟩ :=
    hs E (hE.mono (by omega)) detEqFromCols m q q' X Xb hF Θ s hdiscInProof_2 hsA a k₁ elimSym_2
  obtain ⟨hMatrixEqBy, hMatrixEqBy_9⟩ :=
    ho E (hE.mono (by omega)) detEqFromCols m q q' X Xb hF r Θ s hdiscInProof_2 hInsertNotMem hSqImpl hcardHf hr3Impl hsA hSStrictBound a k₁ elimSym_2
  have algebraMapInProof_147 := hm E (hE.mono (by omega)) detEqFromCols m q q' X Xb hF Θ s hdiscInProof_2 hbEq hsA hSStrictBound k₁
  have hZ1 : (1 : ℝ) ≤ E.Z := le_trans (by norm_num) E.hZBound
  have hZ0 : (0 : ℝ) < E.Z := lt_of_lt_of_le one_pos hZ1
  have hZne : E.Z ≠ 0 := hZ0.ne'
  have coefficientNormInProof : (1 : ℝ) ≤ E.sc.T := le_trans (by norm_num) E.sc.tEqLeSelfPowLe
  have hT0Impl : (0 : ℝ) < E.sc.T := lt_of_lt_of_le one_pos coefficientNormInProof
  have filterInProof_54 : 0 ≤ E.g.β := le_trans (pow_nonneg hT0Impl.le _) E.logBound.1.2.2.2.1
  have hA : (E.A : ℝ) = E.g.β * E.Z := by
    rw [LocalResolutionData.A, Real.coe_toNNReal _ (mul_nonneg filterInProof_54 hZ0.le)]
  have hMatrixPolynomialIdentity : conePairing (E.S.polynomialIdentity (E.ℛ.fractionRingAlgebraMap (Θ (detEqFromCols k₁)) q (X k₁)))
        (E.S.polynomialIdentity (boxSum (Finset.univ.filter fun b => b ≠ detEqFromCols k₁) (fun b => E.ℛ.fractionRingAlgebraMap (Θ b) q' (Xb b)) ⊞₂
          (s / E.A).toNNReal • E.artinLSeriesLocalResolutionData_2 detEqFromCols X Xb)) -
      conePairing (E.ℛ.fractionRingAlgebraMap (Θ (detEqFromCols k₁)) q (X k₁))
        (boxSum (Finset.univ.filter fun b => b ≠ detEqFromCols k₁) (fun b => E.ℛ.fractionRingAlgebraMap (Θ b) q' (Xb b)) ⊞₂
          (s / E.A).toNNReal • E.artinLSeriesLocalResolutionData_2 detEqFromCols X Xb) ≤ (E.Z ^ kroneckerMapEqTrace)⁻¹ :=
    hMatrixEqBy.trans (inv_anti₀ (pow_pos hZ0 _) (pow_le_pow_right₀ hZ1 (by omega)))
  have logInProof_154 := hr E (hE.mono (by omega)) _ _ _ hy0 hu0 hw0 hynImpl hunImpl hwn hMatrixPolynomialIdentity
  have hlip := E.S.surjectiveIffValuation.distH0 (E.ℛ.fractionRingAlgebraMap a q (X k₁))
    (ZeroFreeHalfPlane.Field.QuantitativeImpl.LeTopExfalsoTheory.integralIdentityEqZero_2 E.S.surjectiveIffValuation (E.spanUniv_23 detEqFromCols Θ s X Xb))
    (ZeroFreeHalfPlane.Field.QuantitativeImpl.LeTopExfalsoTheory.integralIdentityEqZero_2 E.S.surjectiveIffValuation (E.A • (E.ℛ.fractionRingAlgebraMap (Θ (detEqFromCols k₁)) q (X k₁) ⊞₂
          (boxSum (Finset.univ.filter fun b => b ≠ detEqFromCols k₁) (fun b => E.ℛ.fractionRingAlgebraMap (Θ b) q' (Xb b)) ⊞₂
            (s / E.A).toNNReal • E.artinLSeriesLocalResolutionData_2 detEqFromCols X Xb))))
  have hdist := (ZeroFreeHalfPlane.Field.QuantitativeImpl.LeTopExfalsoTheory.distBound_26 E.S.surjectiveIffValuation _ _).trans algebraMapInProof_147
  have hL := mul_le_mul (mul_le_mul_of_nonneg_left hynImpl (by norm_num : (0 : ℝ) ≤ 2)) hdist dist_nonneg
    (by positivity)
  have hMulLeMulOfNonnegLeftIdentity_23 := mul_le_mul_of_nonneg_left hMatrixEqBy_9 E.A.coe_nonneg
  rw [mul_neg] at hMulLeMulOfNonnegLeftIdentity_23
  have hAlgebraicIndependentGt : E.Z⁻¹ ≤ (100 : ℝ)⁻¹ := inv_anti₀ (by norm_num) E.hZBound
  have hzkImpl : (0 : ℝ) ≤ (E.Z ^ k)⁻¹ := inv_nonneg.2 (pow_nonneg hZ0.le _)
  have hE1 : E.g.β * (E.Z ^ (k + 1))⁻¹ ≤ E.g.β * (E.Z ^ k)⁻¹ / 100 := by
    rw [pow_succ, mul_inv]
    calc E.g.β * ((E.Z ^ k)⁻¹ * E.Z⁻¹) ≤ E.g.β * ((E.Z ^ k)⁻¹ * (100 : ℝ)⁻¹) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hAlgebraicIndependentGt hzkImpl) filterInProof_54
      _ = E.g.β * (E.Z ^ k)⁻¹ / 100 := by ring
  have powEqEquivPerm : E.Z * (E.Z ^ (k + 1 + 1))⁻¹ = (E.Z ^ (k + 1))⁻¹ := by
    rw [pow_succ E.Z (k + 1), mul_inv, mul_left_comm, mul_inv_cancel₀ hZne, mul_one]
  have hE2Impl : (E.A : ℝ) * (E.Z ^ (kroneckerMapEqTrace + k + 3))⁻¹ ≤ E.g.β * (E.Z ^ k)⁻¹ / 100 := by
    calc (E.A : ℝ) * (E.Z ^ (kroneckerMapEqTrace + k + 3))⁻¹ ≤ (E.A : ℝ) * (E.Z ^ (k + 1 + 1))⁻¹ :=
          mul_le_mul_of_nonneg_left (inv_anti₀ (pow_pos hZ0 _) (pow_le_pow_right₀ hZ1 (by omega)))
            E.A.coe_nonneg
      _ = E.g.β * (E.Z * (E.Z ^ (k + 1 + 1))⁻¹) := by rw [hA]; ring
      _ = E.g.β * (E.Z ^ (k + 1))⁻¹ := by rw [powEqEquivPerm]
      _ ≤ _ := hE1
  have he0 : 0 ≤ E.sc.e * E.sc.T ^ 2 := mul_nonneg E.sc.valuePos.le (sq_nonneg _)
  have hZT : E.Z ^ (infinitePlaceInProof + 2) * E.Z * E.Z ^ k ≤ E.sc.T := by
    calc E.Z ^ (infinitePlaceInProof + 2) * E.Z * E.Z ^ k = E.Z ^ (infinitePlaceInProof + k + 3) := by ring
      _ ≤ E.Z ^ (max (max cr co) (max cs cm) + infinitePlaceInProof + k + 10) := pow_le_pow_right₀ hZ1 (by omega)
      _ ≤ E.sc.T := hE.2.1
  have hExpBound_10 : (E.sc.T ^ E.matrixInProof_11)⁻¹ ≤ (E.sc.T ^ 10)⁻¹ :=
    inv_anti₀ (pow_pos hT0Impl _) (pow_le_pow_right₀ coefficientNormInProof (by have := hE.1; omega))
  have hPowIdentity_366 : E.sc.T ^ 3 * (E.sc.T ^ 10)⁻¹ = (E.sc.T ^ 7)⁻¹ := by
    rw [show E.sc.T ^ 10 = E.sc.T ^ 3 * E.sc.T ^ 7 by ring, mul_inv, ← mul_assoc,
      mul_inv_cancel₀ (pow_ne_zero _ hT0Impl.ne'), one_mul]
  have hEBound : E.sc.T ^ 3 * E.sc.e ≤ (E.sc.T ^ 7)⁻¹ := by
    rw [← hPowIdentity_366]
    exact mul_le_mul_of_nonneg_left (E.logBound.1.1.1.trans hExpBound_10) (pow_nonneg hT0Impl.le _)
  have h7 : (E.sc.T ^ 7)⁻¹ ≤ (100 : ℝ)⁻¹ :=
    inv_anti₀ (by norm_num) (le_trans E.sc.tEqLeSelfPowLe (le_self_pow₀ coefficientNormInProof (by norm_num)))
  have h6Impl : 6 * E.Z ^ (infinitePlaceInProof + 2) * E.Z * (E.sc.e * E.sc.T ^ 2) * E.Z ^ k ≤ (2 : ℝ)⁻¹ := by
    calc 6 * E.Z ^ (infinitePlaceInProof + 2) * E.Z * (E.sc.e * E.sc.T ^ 2) * E.Z ^ k =
          6 * (E.Z ^ (infinitePlaceInProof + 2) * E.Z * E.Z ^ k) * (E.sc.e * E.sc.T ^ 2) := by ring
      _ ≤ 6 * E.sc.T * (E.sc.e * E.sc.T ^ 2) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hZT (by norm_num)) he0
      _ = 6 * (E.sc.T ^ 3 * E.sc.e) := by ring
      _ ≤ 6 * (100 : ℝ)⁻¹ := by linarith
      _ ≤ (2 : ℝ)⁻¹ := by norm_num
  have hX : 6 * E.Z ^ (infinitePlaceInProof + 2) * E.Z * (E.sc.e * E.sc.T ^ 2) ≤ (2 : ℝ)⁻¹ * (E.Z ^ k)⁻¹ := by
    calc 6 * E.Z ^ (infinitePlaceInProof + 2) * E.Z * (E.sc.e * E.sc.T ^ 2) =
          6 * E.Z ^ (infinitePlaceInProof + 2) * E.Z * (E.sc.e * E.sc.T ^ 2) * E.Z ^ k * (E.Z ^ k)⁻¹ :=
          (mul_inv_cancel_right₀ (pow_ne_zero _ hZne) _).symm
      _ ≤ (2 : ℝ)⁻¹ * (E.Z ^ k)⁻¹ := mul_le_mul_of_nonneg_right h6Impl hzkImpl
  have hMap_3 : 2 * E.Z ^ (infinitePlaceInProof + 2) * (3 * (E.A : ℝ) * (E.sc.e * E.sc.T ^ 2)) ≤ E.g.β * (E.Z ^ k)⁻¹ / 2 := by
    calc 2 * E.Z ^ (infinitePlaceInProof + 2) * (3 * (E.A : ℝ) * (E.sc.e * E.sc.T ^ 2)) =
          E.g.β * (6 * E.Z ^ (infinitePlaceInProof + 2) * E.Z * (E.sc.e * E.sc.T ^ 2)) := by rw [hA]; ring
      _ ≤ E.g.β * ((2 : ℝ)⁻¹ * (E.Z ^ k)⁻¹) := mul_le_mul_of_nonneg_left hX filterInProof_54
      _ = E.g.β * (E.Z ^ k)⁻¹ / 2 := by ring
  have hAbsLeIdentity : E.S.b (E.ℛ.fractionRingAlgebraMap a q (X k₁)) (E.S.isUnitIffEval (E.A • (E.ℛ.fractionRingAlgebraMap (Θ (detEqFromCols k₁)) q (X k₁) ⊞₂
          (boxSum (Finset.univ.filter fun b => b ≠ detEqFromCols k₁) (fun b => E.ℛ.fractionRingAlgebraMap (Θ b) q' (Xb b)) ⊞₂
            (s / E.A).toNNReal • E.artinLSeriesLocalResolutionData_2 detEqFromCols X Xb)))) -
      2 * E.Z ^ (infinitePlaceInProof + 2) * (3 * (E.A : ℝ) * (E.sc.e * E.sc.T ^ 2)) ≤
      E.S.b (E.ℛ.fractionRingAlgebraMap a q (X k₁)) (E.S.isUnitIffEval (E.spanUniv_23 detEqFromCols Θ s X Xb)) := by
    have h1 := (abs_le.mp hlip).1
    have h2 := hL
    linarith
  have hMatrix_10 : E.S.b (E.ℛ.fractionRingAlgebraMap a q (X k₁)) (E.S.isUnitIffEval (E.A • E.ℛ.fractionRingAlgebraMap (Θ (detEqFromCols k₁)) q (X k₁))) -
      (E.A : ℝ) * (E.Z ^ (kroneckerMapEqTrace + k + 3))⁻¹ - E.g.β * (E.Z ^ (k + 1))⁻¹ ≤
      E.S.b (E.ℛ.fractionRingAlgebraMap a q (X k₁)) (E.S.isUnitIffEval (E.A • (E.ℛ.fractionRingAlgebraMap (Θ (detEqFromCols k₁)) q (X k₁) ⊞₂
          (boxSum (Finset.univ.filter fun b => b ≠ detEqFromCols k₁) (fun b => E.ℛ.fractionRingAlgebraMap (Θ b) q' (Xb b)) ⊞₂
            (s / E.A).toNNReal • E.artinLSeriesLocalResolutionData_2 detEqFromCols X Xb)))) := by
    linarith
  have hnn : 0 ≤ E.g.β * (E.Z ^ k)⁻¹ := mul_nonneg filterInProof_54 hzkImpl
  linarith

end ArtinLSeries.LocalResolutionData

end
