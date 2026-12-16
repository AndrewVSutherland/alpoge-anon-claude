module

public import P.FrobeniusLocalAnalysis.FrameWeightProfiles.LogToNNReal
public import P.GaloisPrimeEstimates.ResidueMeasureConditions.AlgebraMapLogCondition
public import P.FrobeniusLocalAnalysis.IntegralBasisDigits.FinrankBound

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ArtinLSeries.LocalResolutionData.CoeToNNRealPowLeTheory
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction IsCompleteCAT0 ZeroFreeHalfPlane ZeroFreeHalfPlane.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

open Classical in
theorem idealInclusionEqIndicator (E : LocalResolutionData L) (τ : L ≃ₐ[ℚ] L) (i F : ℕ) (τ' : L ≃ₐ[ℚ] L) (k : ℕ) (μ : ℝ) :
    E.idealInclusion (artinLSeriesLocalResolutionData τ i F) τ' k μ =
      if τ' = τ ∧ i < E.intermediateFieldAlgebraicClosure ∧ k < F then (E.framePre_2 i).indicator 1 μ else 0 := by
  unfold LocalResolutionData.idealInclusion artinLSeriesLocalResolutionData
  by_cases hτ : τ' = τ
  · by_cases hi : i < E.intermediateFieldAlgebraicClosure
    · rw [Finset.sum_eq_single i]
      · by_cases hk : k < F <;> simp [hτ, hi, hk]
      · intro j _ hj
        simp [hj]
      · intro h
        exact absurd (Finset.mem_range.2 hi) h
    · rw [Finset.sum_eq_zero]
      · simp [hi]
      · intro j hj
        have hji : j ≠ i := fun h => hi (by rw [← h]; exact Finset.mem_range.1 hj)
        simp [hji]
  · rw [Finset.sum_eq_zero]
    · simp [hτ]
    · intro j _
      simp [hτ]

theorem idealInclusionBound_9 (E : LocalResolutionData L) (f : MvPolynomialSubringCondition L) (τ : L ≃ₐ[ℚ] L) (i : ℕ) (τ' : L ≃ₐ[ℚ] L) (k : ℕ)
    (μ : ℝ) : E.idealInclusion (artinLSeriesLocalResolutionData τ i (f τ i)) τ' k μ ≤ E.idealInclusion f τ' k μ := by
  rw [idealInclusionEqIndicator]
  by_cases hc : τ' = τ ∧ i < E.intermediateFieldAlgebraicClosure ∧ k < f τ i
  · rw [if_pos hc, hc.1]
    unfold LocalResolutionData.idealInclusion
    calc (E.framePre_2 i).indicator 1 μ
        = (fun j => if k < f τ j then (E.framePre_2 j).indicator (1 : ℝ → ℝ≥0) μ else 0) i := by
          simp [hc.2.2]
      _ ≤ _ := Finset.single_le_sum
          (f := fun j => if k < f τ j then (E.framePre_2 j).indicator (1 : ℝ → ℝ≥0) μ else 0)
          (fun _ _ => zero_le) (Finset.mem_range.2 hc.2.1)
  · rw [if_neg hc]
    exact zero_le

theorem subringIdealInclusion_3 (E : LocalResolutionData L) {m : ℕ} {f : MvPolynomialSubringCondition L} (h : MeasurableBddAboveCarrier.subringInProof_3 E.g m (E.idealInclusion f))
    (τ : L ≃ₐ[ℚ] L) (i : ℕ) : MeasurableBddAboveCarrier.subringInProof_3 E.g m (E.idealInclusion (artinLSeriesLocalResolutionData τ i (f τ i))) := by
  intro τ'
  obtain ⟨⟨-, -, -, hz⟩, -, h1⟩ := h τ'
  have hle := idealInclusionBound_9 E f τ i τ'
  refine ⟨⟨?_, ⟨1, fun k μ => (hle k μ).trans (h1 k μ)⟩, ?_, ?_⟩, ⟨?_, ?_⟩,
    fun k μ => (hle k μ).trans (h1 k μ)⟩
  · intro k
    by_cases hc : τ' = τ ∧ i < E.intermediateFieldAlgebraicClosure ∧ k < f τ i
    · have hf : E.idealInclusion (artinLSeriesLocalResolutionData τ i (f τ i)) τ' k = (E.framePre_2 i).indicator 1 :=
        funext fun μ => by rw [idealInclusionEqIndicator, if_pos hc]
      rw [hf]
      exact measurable_const.indicator (MeasurableSetBiUnionOneAddMulLePowTheory.measurableSetInProof_15 E i)
    · have hf : E.idealInclusion (artinLSeriesLocalResolutionData τ i (f τ i)) τ' k = 0 :=
        funext fun μ => by rw [idealInclusionEqIndicator, if_neg hc]; rfl
      rw [hf]
      exact measurable_const
  · intro k μ
    rw [idealInclusionEqIndicator, idealInclusionEqIndicator]
    by_cases h2 : τ' = τ ∧ i < E.intermediateFieldAlgebraicClosure ∧ k + 1 < f τ i
    · rw [if_pos h2, if_pos ⟨h2.1, h2.2.1, (Nat.lt_succ_self k).trans h2.2.2⟩]
    · rw [if_neg h2]
      exact zero_le
  · intro k hk
    funext μ
    exact le_antisymm ((hle k μ).trans (congrFun (hz k hk) μ).le) (zero_le)
  · intro k t _ μ hμ μ' hμ'
    rw [idealInclusionEqIndicator, idealInclusionEqIndicator]
    by_cases hc : τ' = τ ∧ i < E.intermediateFieldAlgebraicClosure ∧ k < f τ i
    · rw [if_pos hc, if_pos hc]
      by_cases hti : t ∈ E.framePre i
      · simp [Set.indicator_of_mem ((MeasurableSetBiUnionOneAddMulLePowTheory.framePreIff_2 E hμ).2 hti),
          Set.indicator_of_mem ((MeasurableSetBiUnionOneAddMulLePowTheory.framePreIff_2 E hμ').2 hti)]
      · simp [Set.indicator_of_notMem (fun h => hti ((MeasurableSetBiUnionOneAddMulLePowTheory.framePreIff_2 E hμ).1 h)),
          Set.indicator_of_notMem (fun h => hti ((MeasurableSetBiUnionOneAddMulLePowTheory.framePreIff_2 E hμ').1 h))]
    · rw [if_neg hc, if_neg hc]
  · intro k μ hμ
    rw [idealInclusionEqIndicator]
    by_cases hc : τ' = τ ∧ i < E.intermediateFieldAlgebraicClosure ∧ k < f τ i
    · rw [if_pos hc]
      refine Set.indicator_of_notMem (fun hp => ?_) _
      simp only [LocalResolutionData.framePre_2, Set.mem_iUnion, exists_prop] at hp
      obtain ⟨t, ht, hμt⟩ := hp
      exact hμ t (MeasurableSetBiUnionOneAddMulLePowTheory.tStrictBound_2 E ht hc.2.1) hμt
    · rw [if_neg hc]

end ArtinLSeries.LocalResolutionData.CoeToNNRealPowLeTheory

end
