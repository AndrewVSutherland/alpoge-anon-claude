module
public import P.FrobeniusLocalAnalysis.FrameWeightProfiles.CardInfinitePlaceCondition
public import P.GaloisPrimeEstimates.ResidueMeasureConditions.AlgebraMapLogCondition
public import P.FrobeniusLocalAnalysis.FrameWeightProfiles.IdealAbsNorm
public import P.FrobeniusLocalAnalysis.FrameWeightProfiles.PiSplitAtProdProdProdComm
public import P.FrobeniusLocalAnalysis.FrameWeightProfiles.PowLeSqrt
public import P.GaloisReductionEstimates.UniformModularVariables.LocalResolutionDataNeZero
public import P.FrobeniusLocalAnalysis.FrameWeightProfiles.CardBound
public import P.FrobeniusLocalAnalysis.FrameWeightProfiles.CNePolynomial2
public import P.RationalPointApproximation.StepIntegrals.IntegralIdentityEqBoundedDegree

@[expose] public section

noncomputable section

open scoped NNReal BigOperators NumberField

namespace ArtinLSeries.HUTCardFunTheory

open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction ZeroFreeHalfPlane ZeroFreeHalfPlane.Field ArtinLSeries.LocalResolutionData

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem localResolutionDataLeM {ι κ : Type} [Fintype κ] [DecidableEq ι] (detEqFromCols : κ → ι) (f : κ → MvPolynomialSubringCondition L) (m : ℕ)
    (hf : ∀ k τ j, f k τ j ≤ m)
    (hd : ∀ k k', k ≠ k' → detEqFromCols k = detEqFromCols k' → ∀ τ j, f k τ j ≠ 0 → f k' τ j = 0) (b : ι) (τ) (j) :
    LocalResolutionData.univFilter_19 detEqFromCols f b τ j ≤ m := by
  unfold LocalResolutionData.univFilter_19
  by_cases h : ∃ k₀ ∈ Finset.univ.filter (fun k => detEqFromCols k = b), f k₀ τ j ≠ 0
  · obtain ⟨k₀, hk₀, hNeInProof⟩ := h
    rw [Finset.sum_eq_single_of_mem k₀ hk₀ (fun k hk hkkImpl => by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk hk₀
      exact hd k₀ k (Ne.symm hkkImpl) (hk₀.trans hk.symm) τ j hNeInProof)]
    exact hf k₀ τ j
  · push_neg at h
    rw [Finset.sum_eq_zero h]
    exact Nat.zero_le _

theorem logHeightLeFinrank_3 (hH : QuantitativeImpl.NeZeroMeasurableConditionCondition L) : ∀ infinitePlaceInProof k : ℕ, ∃ k' c : ℕ, ∀ E : LocalResolutionData L, E.SubringLamCondition c →
    ∀ {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] (detEqFromCols : κ → ι) (m q q' : ℕ)
      [NeZero q] [NeZero q'] (X : κ → MixedSampleSpace → expIdentity E.w.D q) (Xb : ι → MixedSampleSpace → expIdentity E.w.D q'),
      E.CardInfinitePlaceCondition infinitePlaceInProof detEqFromCols m q q' X Xb →
    ∀ (r : ℕ) (Θ : ι → MeasurableBddAboveCarrier L) (s : ℝ), (∀ b, MeasurableBddAboveCarrier.subringInProof_3 E.g m (Θ b)) → (∀ b, E.NeZeroSubmoduleCondition m r (E.Z ^ k')⁻¹ (Θ b)) →
      E.NumberFieldCloseLogHeightSetupData m r q → E.NumberFieldCloseLogHeightSetupData m r q' → (r : ℝ) ≤ E.Z ^ 3 → (∀ b τ j μ, (E.A : ℝ) * (Θ b τ j μ : ℝ) ≤ s) →
      s ≤ E.A → E.g.β ≤ s →
    ∀ f : κ → MvPolynomialSubringCondition L, (∀ k τ j, f k τ j ≤ m) →
      (∀ k k', k ≠ k' → detEqFromCols k = detEqFromCols k' → ∀ τ j, f k τ j ≠ 0 → f k' τ j = 0) →
      E.S.b (boxSum Finset.univ (fun k₁ => E.ℛ.fractionRingAlgebraMap (E.idealInclusion (f k₁)) q (X k₁)) ⊞₂ E.artinLSeriesLocalResolutionData_2 detEqFromCols X Xb)
            (E.S.isUnitIffEval (E.spanUniv_23 detEqFromCols Θ s X Xb)) ≤
          ∑ b, (E.A : ℝ) * rangeIoi_6 m (Θ b) + s * E.cardLog κ q + E.g.β * (E.Z ^ k)⁻¹ := by
  intro infinitePlaceInProof k
  obtain ⟨c₁, h₁⟩ := ArtinLSeries.ToExtPushNegTheory.toRingHomEqFinrank hH infinitePlaceInProof (k + infinitePlaceInProof + 5)
  obtain ⟨isUnitComap, hu⟩ := matrixBound_114 (L := L) (infinitePlaceInProof + 2) (k + 2)
  obtain ⟨km, cm, hm⟩ := localResolutionDataNeZero_14 (L := L) infinitePlaceInProof (k + 3)
  obtain ⟨cs, hsh⟩ := ArtinLSeries.HUTCardFunTheory.HUTToExtTheory.cNePolynomial (L := L) infinitePlaceInProof
  refine ⟨km, max (max c₁ isUnitComap) (max cm cs), ?_⟩
  intro E hE ι κ _ _ _ _ detEqFromCols m q q' _ _ X Xb hF r Θ s hdiscInProof_2 hInsertNotMem hS hS' hr hΘ hsA hβ f hf hd
  have hCoeffMemExpBound := hE.mono (le_trans (le_max_left c₁ isUnitComap) (le_max_left _ _))
  have squarefreeInProof_10 := hE.mono (le_trans (le_max_right c₁ isUnitComap) (le_max_left _ _))
  have rEPred_3 := hE.mono (le_trans (le_max_left cm cs) (le_max_right _ _))
  have submoduleSpanInProof_53 := hE.mono (le_trans (le_max_right cm cs) (le_max_right _ _))
  have hArtinLSeriesIdentity_24 := (ArtinLSeries.IsGaloisProdCongrTheory.liftInProof_4 E detEqFromCols m q q' X Xb infinitePlaceInProof hF).1
  obtain ⟨hm1, realInProof_34, -, hAddBound_27, -, hPowerSeries_11, -, -, hHnormal, -, -, hTopEqLeTrans_2⟩ := id hF
  have hZ1 : (1 : ℝ) ≤ E.Z := le_trans (by norm_num) E.hZBound
  have hZ0 : (0 : ℝ) < E.Z := lt_of_lt_of_le one_pos hZ1
  have filterInProof_54 : 0 < E.g.β := E.g.hValuePos
  have hA : (E.A : ℝ) = E.g.β * E.Z := by
    rw [LocalResolutionData.A, Real.coe_toNNReal _ (mul_nonneg filterInProof_54.le hZ0.le)]
  have hA0Impl : (0 : ℝ) < E.A := by rw [hA]; positivity
  have hs0 : 0 ≤ s := filterInProof_54.le.trans hβ
  set s' : ℝ≥0 := (s / E.A).toNNReal with hsInProof_2
  have hgInProof_2 : s' ≤ 1 := by
    rw [hsInProof_2, Real.toNNReal_le_one]
    exact (div_le_one hA0Impl).2 hsA
  have hValueNonneg_136 : (E.A : ℝ) * (s' : ℝ) = s := by
    rw [hsInProof_2, Real.coe_toNNReal _ (div_nonneg hs0 hA0Impl.le)]
    field_simp
  have hmn : m ≤ E.sc.n := by exact_mod_cast realInProof_34.trans E.hZLeSc
  have hAddBound_18 := localResolutionDataLeM detEqFromCols f m hf hd
  obtain ⟨hY0Impl, hSqrtBound_2, hu0, hunImpl⟩ := hsh E submoduleSpanInProof_53 detEqFromCols m q q' X Xb hF Θ s' hdiscInProof_2 hgInProof_2 f hAddBound_18
  have hU : E.spanUniv_23 detEqFromCols Θ s X Xb = E.A • (E.spanUniv Θ (fun _ => q') Xb ⊞₂ s' • E.artinLSeriesLocalResolutionData_2 detEqFromCols X Xb) := by
    have hc : E.A * s' = s.toNNReal := by
      apply NNReal.coe_injective
      rw [NNReal.coe_mul, hValueNonneg_136, Real.coe_toNNReal _ hs0]
    rw [LocalResolutionData.spanUniv_23, LocalResolutionData.spanUniv, RadialMetricAction.boxIdentity, ZeroFreeHalfPlane.spanIdentity_3, smul_smul, hc]
  rw [hU]
  set Y := boxSum Finset.univ (fun k₁ => E.ℛ.fractionRingAlgebraMap (E.idealInclusion (f k₁)) q (X k₁)) ⊞₂ E.artinLSeriesLocalResolutionData_2 detEqFromCols X Xb with hAlgebraMapEqAeval
  set Y' := E.spanUniv_21 detEqFromCols f q' Xb ⊞₂ E.artinLSeriesLocalResolutionData_2 detEqFromCols X Xb with updateLimUnder
  set u' := E.spanUniv Θ (fun _ => q') Xb ⊞₂ s' • E.artinLSeriesLocalResolutionData_2 detEqFromCols X Xb with maxInProof_126
  have hM : dist Y Y' ≤ (E.Z ^ (k + infinitePlaceInProof + 5))⁻¹ := h₁ E hCoeffMemExpBound detEqFromCols m q q' X Xb hF f hf hd
  have hlip := E.S.surjectiveIffValuation.distSubSelf Y Y' (ZeroFreeHalfPlane.Field.QuantitativeImpl.LeTopExfalsoTheory.integralIdentityEqZero_2 E.S.surjectiveIffValuation (E.A • u'))
  have hAbsLeIdentity : E.S.b Y (E.S.isUnitIffEval (E.A • u')) - E.S.b Y' (E.S.isUnitIffEval (E.A • u')) ≤
      2 * dist Y Y' * dist (E.S.isUnitIffEval (E.A • u')) L2Point.o := (abs_le.mp hlip).2
  have spanUniv_33 : (E.A • u').firstMoment = 0 := by
    rw [L2Filtration.mulIdentity_2, hu0, mul_zero]
  have hno : dist (E.S.isUnitIffEval (E.A • u')) L2Point.o = E.A * radius u' := by
    have h := E.S.surjectiveIffValuation.distIdentity_5 (E.A • u')
    rw [xIdentity_3 spanUniv_33, RadialMetricAction.valuationIdentity_3] at h
    exact h
  have hupImpl : E.S.b Y' (E.S.isUnitIffEval (E.A • u')) ≤ E.A * conePairing (E.S.polynomialIdentity Y') (E.S.polynomialIdentity u') + E.g.β * (E.Z ^ (k + 2))⁻¹ :=
    hu E squarefreeInProof_10 Y' u' hY0Impl hu0 hSqrtBound_2
  have hΓ : Real.log (Fintype.card (κ → expIdentity E.w.D q)) = E.cardLog κ q := by
    rw [LocalResolutionData.cardLog, Fintype.card_fun, Fintype.card_fun, ZMod.card]
    push_cast
    rw [Real.log_pow, Real.log_pow]
    ring
  have hIdealInclusionIdentity_5 : ∀ b, E.MatrixPosCardBitsData m (E.idealInclusion (LocalResolutionData.univFilter_19 detEqFromCols f b)) q' := fun b =>
    idealInclusion_3 (E := E) (LocalResolutionData.univFilter_19 detEqFromCols f b) (hAddBound_18 b) hm1 hmn realInProof_34 hHnormal
  have hLeTransIdentity_88 : ∀ b, E.MatrixPosCardBitsData m (Θ b) q' := fun b => ⟨hm1, hmn, realInProof_34, hdiscInProof_2 b, hHnormal⟩
  have hExpIdentityIdentity_5 : Real.log (Fintype.card (κ → expIdentity E.w.D q)) ≤ E.Z ^ infinitePlaceInProof := by rw [hΓ]; exact hPowerSeries_11
  have hmono : conePairing (E.S.polynomialIdentity Y') (E.S.polynomialIdentity u') ≤
      ∑ b, rangeIoi_6 m (Θ b) + (s' : ℝ) * E.cardLog κ q + (E.Z ^ (k + 3))⁻¹ := by
    rw [← hΓ]
    exact hm E rEPred_3 m r (fun b => E.idealInclusion (LocalResolutionData.univFilter_19 detEqFromCols f b)) Θ (fun _ => q') Xb
      (fun o k => E.submoduleExpIdentity_10 detEqFromCols X Xb k o) s' hAddBound_27 hr hExpIdentityIdentity_5 hgInProof_2 hIdealInclusionIdentity_5 hLeTransIdentity_88 hInsertNotMem (fun _ => hS')
      (fun _ => hTopEqLeTrans_2) hArtinLSeriesIdentity_24
  have hzkImpl : (0 : ℝ) ≤ (E.Z ^ k)⁻¹ := inv_nonneg.2 (pow_nonneg hZ0.le _)
  have hZne : E.Z ≠ 0 := hZ0.ne'
  have e1 : E.Z ^ (infinitePlaceInProof + 2) * E.Z * (E.Z ^ (k + infinitePlaceInProof + 5))⁻¹ = (E.Z ^ (k + 2))⁻¹ := by
    rw [show k + infinitePlaceInProof + 5 = (k + 2) + (infinitePlaceInProof + 2) + 1 by ring, pow_add, pow_add, pow_one]
    field_simp <;> ring
  have e2 : E.Z * (E.Z ^ (k + 3))⁻¹ = (E.Z ^ (k + 2))⁻¹ := by
    rw [show k + 3 = (k + 2) + 1 by ring, pow_succ]
    field_simp <;> ring
  have e3Impl : 4 * (E.Z ^ (k + 2))⁻¹ ≤ (E.Z ^ k)⁻¹ := by
    have hZ2 : (4 : ℝ) ≤ E.Z ^ 2 := by nlinarith [E.hZBound]
    rw [pow_add, mul_inv]
    calc 4 * ((E.Z ^ k)⁻¹ * (E.Z ^ 2)⁻¹) = (E.Z ^ k)⁻¹ * (4 * (E.Z ^ 2)⁻¹) := by ring
      _ ≤ (E.Z ^ k)⁻¹ * 1 := by
        apply mul_le_mul_of_nonneg_left _ hzkImpl
        rw [← div_eq_mul_inv, div_le_one (by positivity)]
        exact hZ2
      _ = (E.Z ^ k)⁻¹ := mul_one _
  have hnuImpl : dist (E.S.isUnitIffEval (E.A • u')) L2Point.o ≤ E.A * E.Z ^ (infinitePlaceInProof + 2) := by
    rw [hno]
    exact mul_le_mul_of_nonneg_left hunImpl hA0Impl.le
  have hprodImpl : 2 * dist Y Y' * dist (E.S.isUnitIffEval (E.A • u')) L2Point.o ≤ 2 * (E.g.β * (E.Z ^ (k + 2))⁻¹) := by
    have h := mul_le_mul hM hnuImpl dist_nonneg (inv_nonneg.2 (pow_nonneg hZ0.le _))
    have h' : (E.Z ^ (k + infinitePlaceInProof + 5))⁻¹ * (E.A * E.Z ^ (infinitePlaceInProof + 2)) = E.g.β * (E.Z ^ (k + 2))⁻¹ := by
      rw [hA, ← e1]
      ring
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (h.trans h'.le) (by norm_num)
  have hMatrixBound_24 : (E.A : ℝ) * conePairing (E.S.polynomialIdentity Y') (E.S.polynomialIdentity u') ≤
      ∑ b, (E.A : ℝ) * rangeIoi_6 m (Θ b) + s * E.cardLog κ q + E.g.β * (E.Z ^ (k + 2))⁻¹ := by
    calc (E.A : ℝ) * conePairing (E.S.polynomialIdentity Y') (E.S.polynomialIdentity u') ≤
          (E.A : ℝ) * (∑ b, rangeIoi_6 m (Θ b) + (s' : ℝ) * E.cardLog κ q + (E.Z ^ (k + 3))⁻¹) :=
          mul_le_mul_of_nonneg_left hmono hA0Impl.le
      _ = ∑ b, (E.A : ℝ) * rangeIoi_6 m (Θ b) + ((E.A : ℝ) * (s' : ℝ)) * E.cardLog κ q +
          E.g.β * (E.Z * (E.Z ^ (k + 3))⁻¹) := by
          rw [mul_add, mul_add, Finset.mul_sum, hA]
          ring
      _ = _ := by rw [hValueNonneg_136, e2]
  have h4 : 4 * (E.g.β * (E.Z ^ (k + 2))⁻¹) ≤ E.g.β * (E.Z ^ k)⁻¹ := by
    calc 4 * (E.g.β * (E.Z ^ (k + 2))⁻¹) = E.g.β * (4 * (E.Z ^ (k + 2))⁻¹) := by ring
      _ ≤ E.g.β * (E.Z ^ k)⁻¹ := mul_le_mul_of_nonneg_left e3Impl filterInProof_54.le
  linarith [hAbsLeIdentity, hprodImpl, hupImpl, hMatrixBound_24, h4]

end ArtinLSeries.HUTCardFunTheory

end
