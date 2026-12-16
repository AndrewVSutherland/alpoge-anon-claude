module
public import P.ResidueBoxFamilies.RationalPointProperty.Matrix2
public import P.ResidueBoxFamilies.RationalPointProperty.Mono
public import P.ResidueBoxFamilies.RationalPointProperty.PowLeSubring
public import P.ResidueBoxFamilies.RationalPointProperty.SubringNeZero
public import P.ResidueBoxFamilies.RationalPointProperty.Split
public import P.ResidueBoxFamilies.RampProfiles.ArtinLSeriesCondition2
public import P.GaloisPrimeEstimates.ScaleParameters.LamCondition

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace ArtinLSeries.Base

open ZeroFreeHalfPlane ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction ArtinLSeries.FamilyOperations ArtinLSeries.RampProfiles

open Classical

theorem leAddRightGood (hH : ZeroFreeHalfPlane.NeZeroMeasurableConditionCondition) (hT : CoefficientNets.ArtinLSeriesCondition) : ∃ naturalInProof_34 : ℕ, ∀ ce : ℕ, naturalInProof_34 ≤ ce →
    ∀ C₀ β : ℝ, 0 < C₀ → 0 < β → β ≤ 1 / 20 → ∃ realInProof_101 : ℝ, 0 < realInProof_101 ∧ ∀ addSubgroupLam : ℝ,
    ∃ C' : ℝ, 0 < C' ∧ ∀ ϑ A : ℝ, 0 < ϑ → ∃ h₀ : ℝ, 0 < h₀ ∧ ∃ C₁ K c : ℕ, ∀ B : ℝ, ∃ x₁ : ℝ,
    ∀ (x : ℝ) (w : ZeroFreeHalfPlane.PairMemDomUpperData) (sc : UltrafilterTendstoAtTopRepData) (h η ε Θ U : ℝ) (n κ kl hMap subringInProof_13 R W N q q₁ : ℕ) [NeZero q] [NeZero q₁],
      x₁ ≤ x → InjectiveMulVecCondition ce C₁ c B x sc h η ε Θ n κ kl hMap subringInProof_13 R → ε = (n : ℝ) ^ (-realInProof_101) →
      x ^ ϑ ≤ n → (n : ℝ) ≤ x ^ (0.95 : ℝ) → n ≤ sc.n → sc.n ≤ 2000 * n → η ≤ x ^ (-h₀) → x ≤ Θ →
      (R : ℝ) ≤ toNNRealInProof_12 h * Θ ^ (C₁ + 1) → Real.log subringInProof_13 ≤ addSubgroupLam * n * Real.log n →
      ((C₁ : ℝ) / ε) ^ n * sc.T ^ c ≤ q₁ → (q₁ : ℝ) * sc.T ^ 10 ≤ q → (q : ℝ) * sc.T ^ 10 ≤ W →
      (W : ℝ) * (C₁ : ℝ) ^ n * ((κ : ℝ) * n) ^ C₁ * sc.T ^ c ≤ subringInProof_13 →
      (subringInProof_13 : ℝ) * (C₁ : ℝ) ^ n * ((κ : ℝ) * n) ^ C₁ * (h * sc.T) ^ c ≤ Real.exp (3 * sc.n * Real.log sc.Y) →
      sc.T ^ (1 / 1000 : ℝ) / 4 ≤ U → U ≤ 2 / 5 * sc.T ^ (1 / 1000 : ℝ) →
      1 ≤ N → Θ ^ (2 * K) ≤ N → (N : ℝ) ≤ Θ ^ (2 * K + 1) →
    Nonempty (NeZeroMatrixToNNRealData w sc h η β n (Fin κ × Fin N) q q₁
        (matrixInProof_355 η n) ⌊Real.log ε / η⌋
        (C' * h * Fintype.card (ArtinLSeriesBaseCarrier κ N n) * n ^ 2 * Real.log n)
        ((n : ℝ) ^ 2 * Real.sqrt (Fintype.card (ArtinLSeriesBaseCarrier κ N n)))
        (sc.T ^ (-(4 / 5 : ℝ)))
        (Real.sqrt (C' * Fintype.card (ArtinLSeriesBaseCarrier κ N n) * n * Real.log n))
        (3 * sc.n * Real.log sc.Y) U (x ^ (-A)) ((n : ℝ) ^ (-C₀))
        (sc.T ^ (1 / 1000 : ℝ)) (sc.T ^ (1 / 100 : ℝ)) (sc.T ^ (-(1 / 2 : ℝ)))) := by
  obtain ⟨naturalInProof_34, hO⟩ := BaseRpowNonnegTheory.powLeSubring_2 hH hT
  refine ⟨naturalInProof_34, fun ce hce C₀ β hC₀ hβ hβ' => ?_⟩
  obtain ⟨C, hC, hO⟩ := hO ce hce
  refine ⟨2 * C₀ + 8, by positivity, fun addSubgroupLam => ?_⟩
  obtain ⟨C', hC', hM⟩ := BaseRpowNonnegTheory.subringNeZero_2 C₀ C addSubgroupLam hC₀ hC
  refine ⟨C', hC', fun ϑ A hValuePos_4 => ?_⟩
  obtain ⟨C₁, K, c₁, hO⟩ := hO (max A 0)
  obtain ⟨c₀, hM⟩ := hM ϑ A hValuePos_4 K
  refine ⟨1, one_pos, C₁, K, max c₁ c₀, fun B => ?_⟩
  obtain ⟨x₁, hM⟩ := hM ce B
  refine ⟨max x₁ 10000, fun x w sc h η ε Θ U n κ kl hMap subringInProof_13 R W N q q₁ _ _ hx hS hε hn₁ hn₂ hn₃ hn₄ hη hXBound hR
    hLogBound hq₁ hq hPolynomialMonicIntegral hWDvdN hY hU₁ hU₂ hN₁ hK₁ hK₂ => ?_⟩
  have hx₁ : x₁ ≤ x := le_trans (le_max_left _ _) hx
  have hPowLeX_3 : (10000 : ℝ) ≤ x := le_trans (le_max_right _ _) hx
  have hx0 : 0 ≤ x := by linarith
  have coefficientNormInProof : (1 : ℝ) ≤ sc.T := by linarith [sc.tEqLeSelfPowLe]
  have hε0 : 0 < ε := hS.ε_pos
  have hh1Impl : (1 : ℝ) ≤ h := le_trans (one_le_pow₀ coefficientNormInProof) hS.isDedekindDomainNeIsIntegral.hPowLeH
  have hMulEqOneLeMulOfOneLeOfOneLe : (1 : ℝ) ≤ h * sc.T := one_le_mul_of_one_le_of_one_le hh1Impl coefficientNormInProof
  have hS₁ : InjectiveMulVecCondition ce C₁ c₁ B x sc h η ε Θ n κ kl hMap subringInProof_13 R := hS.mono hx0 le_rfl (le_max_left _ _)
  have hCardIdentity_4 : InjectiveMulVecCondition ce C₁ c₀ B x sc h η ε Θ n κ kl hMap subringInProof_13 R := hS.mono hx0 le_rfl (le_max_right _ _)
  have existsCongr : η ≤ 1 / 10000 := by
    rw [Real.rpow_neg_one] at hη
    calc η ≤ x⁻¹ := hη
      _ ≤ 1 / 10000 := by rw [one_div]; exact inv_anti₀ (by norm_num) hPowLeX_3
  have realInProof_85 : ((C₁ : ℝ) / ε) ^ n * sc.T ^ c₁ ≤ q₁ :=
    le_trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ coefficientNormInProof (le_max_left _ _)) (by positivity)) hq₁
  have hLeTransIdentity_40 : (W : ℝ) * (C₁ : ℝ) ^ n * ((κ : ℝ) * n) ^ C₁ * sc.T ^ c₁ ≤ subringInProof_13 :=
    le_trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ coefficientNormInProof (le_max_left _ _)) (by positivity)) hWDvdN
  have hY' : (subringInProof_13 : ℝ) * (C₁ : ℝ) ^ n * ((κ : ℝ) * n) ^ C₁ * (h * sc.T) ^ c₁ ≤
      Real.exp (3 * sc.n * Real.log sc.Y) :=
    le_trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hMulEqOneLeMulOfOneLeOfOneLe (le_max_left _ _)) (by positivity)) hY
  obtain ⟨I⟩ := hO B x w sc h η ε Θ U β n κ kl hMap subringInProof_13 R W q q₁ hS₁ hx0 hβ hβ' existsCongr hR realInProof_85 hq hPolynomialMonicIntegral hLeTransIdentity_40 hY' hU₁ hU₂
  exact hM x w sc h η ε Θ U β n κ subringInProof_13 N q q₁ hx₁ hCardIdentity_4.isDedekindDomainNeIsIntegral hε hS.hPowIdentity hn₁ hn₂ hn₃ hn₄ hXBound hCardIdentity_4.hPowBound_11 hLogBound hU₁ hU₂
    hN₁ hK₁ hK₂ I

end ArtinLSeries.Base
