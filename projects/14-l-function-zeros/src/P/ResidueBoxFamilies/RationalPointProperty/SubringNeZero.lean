module
public import P.ResidueBoxFamilies.RationalPointProperty.Matrix2
public import P.ResidueBoxFamilies.RationalPointProperty.Split
public import P.ResidueBoxFamilies.RampProfiles.ArtinLSeriesCondition2
public import P.GaloisPrimeEstimates.ScaleParameters.LamCondition
public import P.ResidueBoxFamilies.RationalPointProperty.Mono
public import P.ResidueBoxFamilies.RationalPointProperty.SqrtLePow

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace ArtinLSeries.Base.BaseRpowNonnegTheory

open ArtinLSeries.Base ZeroFreeHalfPlane ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction ArtinLSeries.FamilyOperations ArtinLSeries.RampProfiles

open Classical

theorem subringNeZero_2 : ∀ C₀ C addSubgroupLam : ℝ, 0 < C₀ → 0 < C → ∃ C' : ℝ, 0 < C' ∧ ∀ ϑ A : ℝ, 0 < ϑ → ∀ K : ℕ,
    ∃ c₀ : ℕ, ∀ (ce : ℕ) (B : ℝ), ∃ x₁ : ℝ,
    ∀ (x : ℝ) (w : ZeroFreeHalfPlane.PairMemDomUpperData) (sc : UltrafilterTendstoAtTopRepData) (h η ε Θ U β : ℝ) (n κ subringInProof_13 N q q₁ : ℕ) [NeZero q] [NeZero q₁],
      x₁ ≤ x → RpowLeRpowOfExponentLeRpowOneTheory.AddBoundThinThinData ce c₀ B x sc h → ε = (n : ℝ) ^ (-(2 * C₀ + 8)) → κ = ⌈ε⁻¹ ^ 2⌉₊ →
      x ^ ϑ ≤ n → (n : ℝ) ≤ x ^ (0.95 : ℝ) → n ≤ sc.n → sc.n ≤ 2000 * n →
      x ≤ Θ → Θ ^ c₀ ≤ sc.T → Real.log subringInProof_13 ≤ addSubgroupLam * n * Real.log n →
      sc.T ^ (1 / 1000 : ℝ) / 4 ≤ U → U ≤ 2 / 5 * sc.T ^ (1 / 1000 : ℝ) →
      1 ≤ N → Θ ^ (2 * K) ≤ N → (N : ℝ) ≤ Θ ^ (2 * K + 1) →
      NeZeroMatrixToNNRealData w sc h η β n (Fin κ) q q₁ (fun α => matrixInProof_128 η n α.2) ⌊Real.log ε / η⌋
        (C * h * Fintype.card (Fin κ × Fin (n + 1)) * n * (Real.log subringInProof_13 + n + Real.log (κ * n)))
        (Θ ^ K) (C * sc.T ^ (-(49 / 50 : ℝ)))
        (Real.sqrt (Fintype.card (Fin κ × Fin (n + 1)) * n * (Real.log ε⁻¹ + 2)) + (C * n ^ 3 * Real.sqrt (ε * κ) + C * ResidueFamilyEstimates.oneInProof sc 9))
        (3 * sc.n * Real.log sc.Y) U (Θ ^ (-(max A 0)))
        ((C * n ^ 3 * Real.sqrt (ε * κ) + C * ResidueFamilyEstimates.oneInProof sc 9) / Real.sqrt (Fintype.card (Fin κ × Fin (n + 1))))
        (sc.T ^ (1 / 1000 : ℝ)) 2 0 →
    Nonempty (NeZeroMatrixToNNRealData w sc h η β n (Fin κ × Fin N) q q₁
        (matrixInProof_355 η n) ⌊Real.log ε / η⌋
        (C' * h * Fintype.card (ArtinLSeriesBaseCarrier κ N n) * n ^ 2 * Real.log n)
        ((n : ℝ) ^ 2 * Real.sqrt (Fintype.card (ArtinLSeriesBaseCarrier κ N n)))
        (sc.T ^ (-(4 / 5 : ℝ)))
        (Real.sqrt (C' * Fintype.card (ArtinLSeriesBaseCarrier κ N n) * n * Real.log n))
        (3 * sc.n * Real.log sc.Y) U (x ^ (-A)) ((n : ℝ) ^ (-C₀))
        (sc.T ^ (1 / 1000 : ℝ)) (sc.T ^ (1 / 100 : ℝ)) (sc.T ^ (-(1 / 2 : ℝ)))) := by
  intro C₀ C addSubgroupLam hC₀ hC
  refine ⟨ArtinLSeries.Base.BaseRpowLeRpowTheory.sqrtInProof_13 C₀ C addSubgroupLam, ArtinLSeries.Base.BaseRpowLeRpowTheory.sqrtPos hC₀ hC, ?_⟩
  intro ϑ A hValuePos_4 K
  refine ⟨ArtinLSeries.Base.BaseRpowLeRpowTheory.rpowLeOneOfOneLeOfNonpos_2 C₀ K, ?_⟩
  intro ce B
  refine ⟨ArtinLSeries.Base.BaseRpowLeRpowTheory.maxMaxSqrt_4 C₀ C addSubgroupLam ϑ B, ?_⟩
  intro x w sc h η ε Θ U β n κ subringInProof_13 N q q₁ _ _ hx hS hε hκ hxn hnx _ _ hXBound hPowBound_3 hLogBound _ _ hN1 hN2 hPowBound_4 I
  have H : ArtinLSeries.Base.BaseRpowLeRpowTheory.LamLowDepData C₀ C addSubgroupLam ϑ B K ce x sc h ε Θ n κ subringInProof_13 N :=
    ArtinLSeries.Base.BaseRpowLeRpowTheory.existsValuePos hC₀ hC hValuePos_4 hx hS hε hκ hxn hnx hXBound hPowBound_3 hLogBound hN1 hN2 hPowBound_4
  have hOneBound_23 : ((Fintype.card (Fin κ × Fin (n + 1)) : ℕ) : ℝ) = (κ : ℝ) * (n + 1) := by
    simp [Fintype.card_prod, Fintype.card_fin]
  have hM : ((Fintype.card (ArtinLSeriesBaseCarrier κ N n) : ℕ) : ℝ) = (κ : ℝ) * N * (n + 1) := by
    simp [ArtinLSeriesBaseCarrier, Fintype.card_prod, Fintype.card_fin]
  rw [hOneBound_23] at I
  rw [hM]
  have hδ : 0 ≤ Θ ^ (-(max A 0)) := Real.rpow_nonneg (by linarith [H.oneBound_114]) _
  have hδ₁ : 0 ≤ (C * n ^ 3 * Real.sqrt (ε * κ) + C * ResidueFamilyEstimates.oneInProof sc 9) / Real.sqrt ((κ : ℝ) * (n + 1)) :=
    div_nonneg (add_nonneg (mul_nonneg (mul_nonneg hC.le (by positivity)) (Real.sqrt_nonneg _))
      (mul_nonneg hC.le H.valueNonneg_13)) (Real.sqrt_nonneg _)
  have hR2Impl : (Θ ^ K) ^ 2 ≤ (N : ℝ) := by rw [← pow_mul, mul_comm]; exact hN2
  obtain ⟨I₁, -⟩ := ArtinLSeries.RampProfiles.NeZeroMatrixToNNRealData.existsMatrixDiagonal H.subgroupPowLePowRight N hN1 H.iffKeySubringMembership H.powBoundLe_3 H.logLePow_29 hR2Impl H.oneLeSqrt_4 hδ hδ₁ I
  obtain ⟨I₂, -⟩ := ArtinLSeries.Base.NeZeroMatrixToNNRealData.mono I₁ H.exceptionalLeLogHeight H.sqrtBound_4 H.logLeMax H.filterLeDist_2 le_rfl le_rfl
    (H.maxLePow_13 A) H.sqrtLePow_6 H.mulLePow_46 H.mulLePow_76
  exact ⟨I₂⟩

end ArtinLSeries.Base.BaseRpowNonnegTheory
