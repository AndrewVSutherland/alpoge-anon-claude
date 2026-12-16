module

public import P.FrobeniusLocalAnalysis.FrameWeightProfiles.CardInfinitePlaceCondition
public import P.FrobeniusLocalAnalysis.FrameWeightProfiles.IdealAbsNorm
public import P.FrobeniusLocalAnalysis.FrameWeightProfiles.Split
public import P.FrobeniusLocalAnalysis.FrameWeightProfiles.SubmoduleLeInfinitePlace
public import P.GaloisPrimeEstimates.ResidueMeasureConditions.AlgebraMapLogCondition

@[expose] public section

noncomputable section

open scoped NNReal BigOperators NumberField

namespace ArtinLSeries.LocalResolutionData

open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction ZeroFreeHalfPlane ZeroFreeHalfPlane.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem univRangeIdentity (hH : QuantitativeImpl.NeZeroMeasurableConditionCondition L) : ∀ infinitePlaceInProof k : ℕ, ∃ c : ℕ, ∀ E : LocalResolutionData L, E.SubringLamCondition c →
    ∀ {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] (detEqFromCols : κ → ι) (m q q' : ℕ)
      [NeZero q] [NeZero q'] (X : κ → MixedSampleSpace → expIdentity E.w.D q) (Xb : ι → MixedSampleSpace → expIdentity E.w.D q'),
      E.CardInfinitePlaceCondition infinitePlaceInProof detEqFromCols m q q' X Xb →
    ∀ f : κ → MvPolynomialSubringCondition L, (∀ k τ j, f k τ j ≤ m) →
      (∀ k k', k ≠ k' → detEqFromCols k = detEqFromCols k' → ∀ τ j, f k τ j ≠ 0 → f k' τ j = 0) →
    ∀ (r N : ℕ), (∀ b V, E.univRange (fun τ j => ∑ k₁ ∈ Finset.univ.filter (fun k₁ => detEqFromCols k₁ = b), f k₁ τ j) V ≤ r) →
      (r : ℝ) ≤ E.Z ^ 3 → E.NumberFieldCloseLogHeightSetupData m r q' → q' = N * E.P ^ r → N.Coprime E.P →
      conePairing (boxSum Finset.univ (fun k₁ => E.ℛ.fractionRingAlgebraMap (E.idealInclusion (f k₁)) q (X k₁)) ⊞₂ E.artinLSeriesLocalResolutionData_2 detEqFromCols X Xb) (E.submoduleInProof_159 detEqFromCols N X Xb) ≤
        E.cardLog κ q + (E.Z ^ k)⁻¹ := by
  intro infinitePlaceInProof k
  obtain ⟨c₁, h₁⟩ := ArtinLSeries.ToExtPushNegTheory.toRingHomEqFinrank hH infinitePlaceInProof (k + infinitePlaceInProof + 1)
  obtain ⟨c₂, h₂⟩ := ArtinLSeries.ToExtPushNegTheory.split hH infinitePlaceInProof (k + 1)
  refine ⟨max c₁ c₂, ?_⟩
  intro E hE ι κ _ _ _ _ detEqFromCols m q q' _ _ X Xb hF f hf hd r N ht hr hS hq hN
  have hM := h₁ E (hE.mono (le_max_left _ _)) detEqFromCols m q q' X Xb hF f hf hd
  have hSp := h₂ E (hE.mono (le_max_right _ _)) detEqFromCols m q q' X Xb hF f hf hd r N ht hr hS hq hN
  have hn := ArtinLSeries.ToExtPushNegTheory.submoduleLeInfinitePlace E detEqFromCols m q q' X Xb infinitePlaceInProof hF r N hq
  have hz : (0 : ℝ) < E.Z := by linarith [E.hZBound]
  have hz3 : (3 : ℝ) ≤ E.Z := by linarith [E.hZBound]
  have hlip := matrixLeDist_2 (E.submoduleInProof_159 detEqFromCols N X Xb)
    (boxSum Finset.univ (fun k₁ => E.ℛ.fractionRingAlgebraMap (E.idealInclusion (f k₁)) q (X k₁)) ⊞₂ E.artinLSeriesLocalResolutionData_2 detEqFromCols X Xb)
    (E.spanUniv_21 detEqFromCols f q' Xb ⊞₂ E.artinLSeriesLocalResolutionData_2 detEqFromCols X Xb)
  rw [matrixIdentity (E.submoduleInProof_159 detEqFromCols N X Xb), matrixIdentity (E.submoduleInProof_159 detEqFromCols N X Xb)] at hlip
  have hpk : (0 : ℝ) < E.Z ^ infinitePlaceInProof := pow_pos hz _
  have e1 : E.Z ^ infinitePlaceInProof * (E.Z ^ (k + infinitePlaceInProof + 1))⁻¹ = (E.Z ^ (k + 1))⁻¹ := by
    rw [show k + infinitePlaceInProof + 1 = (k + 1) + infinitePlaceInProof by ring, pow_add]
    field_simp
  have e2 : 3 * (E.Z ^ (k + 1))⁻¹ ≤ (E.Z ^ k)⁻¹ := by
    have h3 : 3 * E.Z⁻¹ ≤ 1 := by
      rw [← div_eq_mul_inv, div_le_one hz]; exact hz3
    rw [pow_succ, mul_inv]
    have hk : (0 : ℝ) ≤ (E.Z ^ k)⁻¹ := inv_nonneg.2 (pow_nonneg hz.le _)
    nlinarith
  have hprodImpl : radius (E.submoduleInProof_159 detEqFromCols N X Xb) *
      dist (boxSum Finset.univ (fun k₁ => E.ℛ.fractionRingAlgebraMap (E.idealInclusion (f k₁)) q (X k₁)) ⊞₂ E.artinLSeriesLocalResolutionData_2 detEqFromCols X Xb)
        (E.spanUniv_21 detEqFromCols f q' Xb ⊞₂ E.artinLSeriesLocalResolutionData_2 detEqFromCols X Xb) ≤ 2 * (E.Z ^ (k + 1))⁻¹ := by
    calc _ ≤ (2 * E.Z ^ infinitePlaceInProof) * (E.Z ^ (k + infinitePlaceInProof + 1))⁻¹ :=
          mul_le_mul hn hM dist_nonneg (by positivity)
      _ = 2 * (E.Z ^ (k + 1))⁻¹ := by rw [mul_assoc, e1]
  have := (abs_le.1 hlip).2
  linarith

end ArtinLSeries.LocalResolutionData

end
