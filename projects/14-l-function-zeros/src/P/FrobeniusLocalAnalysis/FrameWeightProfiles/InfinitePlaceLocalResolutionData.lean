module

public import P.FrobeniusLocalAnalysis.FrameWeightProfiles.CardInfinitePlaceCondition
public import P.GaloisPrimeEstimates.ResidueMeasureConditions.AlgebraMapLogCondition
public import P.FrobeniusLocalAnalysis.LowDigitEstimates.ToExtNeZero
public import P.FrobeniusLocalAnalysis.FrameWeightProfiles.LogHeightLeFinrank
public import P.FrobeniusLocalAnalysis.FrameWeightProfiles.FinitePlaceLeInfinitePlace

@[expose] public section

noncomputable section

open scoped NNReal BigOperators NumberField

namespace ArtinLSeries.LocalResolutionData

open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction ZeroFreeHalfPlane ZeroFreeHalfPlane.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem infinitePlaceLocalResolutionData_3 (hH : QuantitativeImpl.NeZeroMeasurableConditionCondition L) : ∀ infinitePlaceInProof k : ℕ, ∃ k' c : ℕ, ∀ E : LocalResolutionData L, E.SubringLamCondition c →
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
          ∑ b, (E.A : ℝ) * rangeIoi_6 m (Θ b) + s * E.cardLog κ q + E.g.β * (E.Z ^ k)⁻¹ ∧
        s * E.cardLog κ q - E.g.β * (E.Z ^ k)⁻¹ ≤ E.S.b (E.artinLSeriesLocalResolutionData_2 detEqFromCols X Xb) (E.S.isUnitIffEval (E.spanUniv_23 detEqFromCols Θ s X Xb)) := by
  intro infinitePlaceInProof k
  obtain ⟨k₁, c₁, h₁⟩ := ArtinLSeries.HUTCardFunTheory.logHeightLeFinrank_3 hH infinitePlaceInProof k
  obtain ⟨k₂, c₂, h₂⟩ := ArtinLSeries.HUTCardFunTheory.finitePlaceLeInfinitePlace hH infinitePlaceInProof k
  refine ⟨max k₁ k₂, max c₁ c₂, ?_⟩
  intro E hE ι κ _ _ _ _ detEqFromCols m q q' _ _ X Xb hF r Θ s hdiscInProof_2 hInsertNotMem hS hS' hr hΘ hsA hβ f hf hd
  have hz : (1 : ℝ) ≤ E.Z := le_trans (by norm_num) E.hZBound
  have hPowIdentity_132 : ∀ i, i ≤ max k₁ k₂ → ∀ b, E.NeZeroSubmoduleCondition m r (E.Z ^ i)⁻¹ (Θ b) := fun i hi b =>
    LocalResolutionData.NeZeroSubmoduleCondition.mono le_rfl le_rfl
      (inv_anti₀ (pow_pos (lt_of_lt_of_le one_pos hz) _) (pow_le_pow_right₀ hz hi)) (hInsertNotMem b)
  exact ⟨h₁ E (hE.mono (le_max_left _ _)) detEqFromCols m q q' X Xb hF r Θ s hdiscInProof_2 (hPowIdentity_132 k₁ (le_max_left _ _)) hS hS' hr hΘ
      hsA hβ f hf hd,
    h₂ E (hE.mono (le_max_right _ _)) detEqFromCols m q q' X Xb hF r Θ s hdiscInProof_2 (hPowIdentity_132 k₂ (le_max_right _ _)) hS hS' hr hΘ
      hsA hβ f hf hd⟩

end ArtinLSeries.LocalResolutionData

end
