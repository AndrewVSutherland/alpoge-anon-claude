module

public import P.ResidueBoxFamilies.FamilyOperations.SqrtLogCondition

@[expose] public section

noncomputable section

namespace ArtinLSeries.RampProfiles.LeOfPowLePowLeftSqrtTheory.SubmoduleSubmoduleConditionCondition

set_option maxHeartbeats 800000 in
theorem algebraMapMapRingHom (C₀ T h Θ Λ r M L R unpairPair o S σ ϖ : ℝ) (K : ℕ) (D ch measureInProof_22 submoduleInProof_30 KillKillData MapMulMapPCondition MatrixIffCondition elimIdentity_3 ν : ℝ) (hIntermediateFieldNonneg : K = ⌈1000 * C₀⌉₊ + 1) (hC₀ : 1 ≤ C₀) (hT : 100 ≤ T) (hΘ : 100 ≤ Θ)
    (hPowBound_3 : Θ ^ (10000 * K) ≤ T) (intermediateFieldInProof_131 : T ^ (10000 * K) ≤ h) (hΛ : (h * T) ^ (10000 * K) ≤ Λ)
    (hhT : Real.log (h * T) ≤ Θ) (hr : 1 ≤ r) (hrM : r + 1 ≤ M) (hMBound_10 : M ≤ Θ) (hL1Impl : 1 ≤ L) (hLBound_3 : L ≤ Θ)
    (sqrtInProof_23 : 1000 * C₀ * r ^ 2 * (R + Real.sqrt (M * L) * Real.log T) * (2 / 5 * h) ≤ unpairPair)
    (unpairPair_7 : unpairPair ≤ 2 / 5 * h * Θ ^ (1000 * C₀)) (hR : 1 ≤ R) (hPrimrecSuccIdentity : o ≤ T ^ (-(6 / 10 : ℝ)))
    (hSd : S = (h * T) ^ 3) (hSqrtIdentity : σ = Real.sqrt (M * L) + 1) (hMulIdentity_107 : ϖ = 2 / 5 * h)
    (hD0 : 0 ≤ D) (hD1 : D ≤ h * T) (hChNonneg : 0 ≤ ch) (hChLeAdd : ch ≤ (r + 1) ^ 2) (hONonneg_2 : 0 ≤ o) (realInProof_32 : 0 ≤ measureInProof_22)
    (onePoint_30 : measureInProof_22 ≤ R + o) (hSubmoduleEqAdd : submoduleInProof_30 = (r + 1) ^ 2 * (R + T⁻¹))
    (hAddIdentity_107 : KillKillData = ch * D + (r + 1) ^ 2 * T ^ 6 * Real.log S)
    (hRed : MapMulMapPCondition = submoduleInProof_30 + 20 * (r + 1) * σ * (1 + Real.log (σ / T⁻¹)) + r + 2)
    (hAddIdentity_17 : MatrixIffCondition = KillKillData + (r + 2) * T ^ 6 * Real.log S)
    (hElimIdentityEqAdd : elimIdentity_3 = (r + 1) ^ 2 * (o + T⁻¹) + (2 * r + r + 3) * T⁻¹) (hSqrtIdentity_5 : ν = Real.sqrt (r ^ 3) * measureInProof_22) :
    ∃ Q u X Y : ℝ, SubIsomFinIsomData.SqrtLogCondition C₀ T h Θ Λ r M L R unpairPair o S σ ϖ K Q u X Y ∧
      (r + 1 ≤ Q) ∧ (r + 2 ≤ Q) ∧ ((r + 1) ^ 2 ≤ Q ^ 2) ∧ (T ^ 6 * Real.log S ≤ 3 * Q * Y) ∧
      (0 ≤ T ^ 6 * Real.log S) ∧ ((r + 1) ^ 2 * (R + 1) ≤ T) ∧
      ((r + 1) ^ 2 * (D + T ^ 6 * Real.log S) ≤ S / 10 ^ 9) ∧ (0 ≤ submoduleInProof_30) ∧
      (0 ≤ 20 * (r + 1) * σ * (1 + Real.log (σ / T⁻¹))) ∧
      (20 * (r + 1) * σ * (1 + Real.log (σ / T⁻¹)) ≤ 20 * Q ^ 3) ∧ (submoduleInProof_30 ≤ 2 * Q ^ 3) ∧ (0 ≤ MapMulMapPCondition) ∧
      (MapMulMapPCondition ≤ Q ^ 4) ∧ (0 ≤ MatrixIffCondition) ∧ (MatrixIffCondition ≤ Q ^ 4 * Y) ∧ (MatrixIffCondition ≤ S / 10 ^ 9) ∧ (0 ≤ elimIdentity_3) ∧
      (elimIdentity_3 ≤ 5 * Q ^ 2 * u⁻¹) ∧ (elimIdentity_3 ≤ 1) ∧ (ϖ * (4 * MapMulMapPCondition + 4 * elimIdentity_3 + 2) + 4 ≤ unpairPair) ∧
      (unpairPair / ϖ + 4 * MapMulMapPCondition + 4 * elimIdentity_3 + 10 ≤ T) ∧ (0 ≤ ν) ∧ (measureInProof_22 ≤ 2 * Q) ∧ (ν ≤ 2 * Q ^ 3) ∧
      (ν + elimIdentity_3 + 1 ≤ 3 * Q ^ 3) ∧ (0 ≤ ν + elimIdentity_3 + 1) ∧ (ϖ * (ν + elimIdentity_3 + 1) ^ 2 ≤ 9 * Q ^ 6 * Y) ∧
      (10 * MatrixIffCondition + ϖ * (ν + elimIdentity_3 + 1) ^ 2 + unpairPair * Real.log (6 * unpairPair) / ϖ + T ^ 6 * Real.log S ≤ Q ^ 7 * Y) ∧
      (0 ≤ 10 * MatrixIffCondition + ϖ * (ν + elimIdentity_3 + 1) ^ 2 + unpairPair * Real.log (6 * unpairPair) / ϖ + T ^ 6 * Real.log S) ∧
      (C₀ * (10 * MatrixIffCondition + ϖ * (ν + elimIdentity_3 + 1) ^ 2 + unpairPair * Real.log (6 * unpairPair) / ϖ + T ^ 6 * Real.log S) ≤ S / 10 ^ 9) := by
  obtain ⟨Q, u, X, Y, hA⟩ := SubIsomFinIsomData.algebraMapMapRingHom C₀ T h Θ Λ r M L R unpairPair o S σ ϖ K hIntermediateFieldNonneg hC₀ hT hΘ hPowBound_3 intermediateFieldInProof_131 hΛ hhT hr hrM hMBound_10 hL1Impl hLBound_3 sqrtInProof_23 unpairPair_7 hR hPrimrecSuccIdentity hSd hSqrtIdentity hMulIdentity_107
  refine ⟨Q, u, X, Y, hA, ?_⟩
  unfold SubIsomFinIsomData.SqrtLogCondition at hA
  obtain ⟨hNatDegreeLeN_2, hud, hDerivativeIdentity_3, differentiableOnBall_3, hK, hOneStrictBound_2, hT0Impl, coefficientNormInProof, hr0, hC0Impl, hTBound_3, hLogEqBy_43, hAevalGtElim, hQ1Impl, hMulEqBy_53, hQp,
      hleInProof, hQs, hSqrt_5, hPowEqPowLePowRight_38, listHeightLog, hh1Impl, ht0Impl, ht1Impl, hValueNeZero_16, hSqrt_4, hByIdentity_8, hOneStrictBound_5, hOneDivPosIdentity_2, hAevalEqPow, hMulEqMulOneDivCancel,
      hu0, hAevalEqZero_3, hu1, logNumberField_3, hInvPosIdentity_4, hIdealGtElim, hMulLeMulOfNonnegRightIdentity_27, htu, onePosFinrank, hPowEqMul_5, hPowIdentity_161, hLogEqBy_64, hMulEqOneLeMulOfOneLeOfOneLe, hLogBound_42, hLogBound_44,
      hLogEqLogNonneg_40, hLogIdentity_100, hMulEqMulNonneg_25, hPowEqMulLeMul_6, hs0, hs2Impl, hs1, hSupportEqMemCoe, hσ1, algebraMapInProof_167, cardInProof_130, hlam, hLogEqLogNonneg_22, hLogEqLogLeLog_17, hLamNonneg_2,
      hLogIdentity_146, hr2Impl, hPowEqLeSelfPow_17, hSideEqMulNonneg, hUnpairPairIdentity_2, extInProof_16, hSqrt_6, hCastNonnegIdentity_12, hUnpairPairEqMulLeMulOfNonnegLeft, hUnpairPairEqDivLeIff, hUnpairPairEqDivNonneg, hLogEqLogNonneg_11, hLogEqBy_86, hUnpairPairEqBy,
      hUnpairPairEqDivNonneg_2, hSqrtEqSqrtNonneg_4, hSqrtEqBy_13, hSqrtEqSqrtLeSqrt_4, hr3Impl, hSqrtEqOneLeMulOfOneLeOfOneLe, hSqrtEqBy_8, hSqrtEqMulPow, subgroupInProof_18, hPowEqLeSelfPow_9, hY0Impl, hMulEqBy_55, hPowEqLeMulOfOneLeLeft_7, hLogEqBy_16,
      hHahnSeriesIdentity, hS, containsSpecialLinearLog, hTS, hPowEqBy_122, hPowLeT_3, hPowEqBy_121⟩ := hA
  have hAddIdentity_123 : r + 1 ≤ Q := by linarith
  have hAddIdentity_161 : r + 2 ≤ Q := by linarith
  have hPowEqPowLePowLeft_24 : (r + 1) ^ 2 ≤ Q ^ 2 := pow_le_pow_left₀ (by linarith) hAddIdentity_123 2
  have hLogEqBy_141 : T ^ 6 * Real.log S ≤ 3 * Q * Y := by
    linarith [mul_le_mul_of_nonneg_left hLogIdentity_100 subgroupInProof_18.le,
      mul_le_mul_of_nonneg_left hPowEqLeMulOfOneLeLeft_7 (by linarith : (0 : ℝ) ≤ 3 * Q)]
  have hLogEqMulNonneg_17 : 0 ≤ T ^ 6 * Real.log S := mul_nonneg subgroupInProof_18.le hLogEqLogNonneg_40
  have mvPolynomialGtInl : (r + 1) ^ 2 * (R + 1) ≤ T := by
    calc (r + 1) ^ 2 * (R + 1) ≤ Q ^ 2 * (2 * Q) :=
          mul_le_mul hPowEqPowLePowLeft_24 (by linarith) (by linarith) (sq_nonneg Q)
      _ = 2 * Q ^ 3 := by ring
      _ ≤ Q ^ 4 := hQs 3 2 (by norm_num)
      _ ≤ T := hQp 4 (by norm_num)
  have hLogEqBy_164 : (r + 1) ^ 2 * (D + T ^ 6 * Real.log S) ≤ S / 10 ^ 9 := by
    have e1 : D + T ^ 6 * Real.log S ≤ 4 * Q * Y := by
      linarith [mul_le_mul_of_nonneg_right hQ1Impl hY0Impl]
    calc (r + 1) ^ 2 * (D + T ^ 6 * Real.log S) ≤ Q ^ 2 * (4 * Q * Y) :=
          mul_le_mul hPowEqPowLePowLeft_24 e1 (add_nonneg hD0 hLogEqMulNonneg_17) (sq_nonneg Q)
      _ = 4 * Q ^ 3 * Y := by ring
      _ ≤ Q ^ 11 * Y :=
          mul_le_mul_of_nonneg_right ((hQs 3 4 (by norm_num)).trans (hleInProof 4 11 (by norm_num))) hY0Impl
      _ ≤ S / 10 ^ 9 := containsSpecialLinearLog
  have hSqrtCard_2 : 0 ≤ submoduleInProof_30 := by rw [hSubmoduleEqAdd]; exact mul_nonneg (sq_nonneg _) (by linarith)
  have hLogIdentity_206 : 0 ≤ 20 * (r + 1) * σ * (1 + Real.log (σ / T⁻¹)) :=
    mul_nonneg (mul_nonneg (by linarith) (by linarith)) (by linarith)
  have hLogEqBy_155 : 20 * (r + 1) * σ * (1 + Real.log (σ / T⁻¹)) ≤ 20 * Q ^ 3 := by
    have a1 : (r + 1) * σ ≤ Q * Q := mul_le_mul hAddIdentity_123 algebraMapInProof_167 (by linarith) hAevalGtElim.le
    have a2 : (r + 1) * σ * (1 + Real.log (σ / T⁻¹)) ≤ Q * Q * Q :=
      mul_le_mul a1 hLogIdentity_146 (by linarith) (mul_pos hAevalGtElim hAevalGtElim).le
    linarith
  have hSubmoduleEqBy_25 : submoduleInProof_30 ≤ 2 * Q ^ 3 := by
    rw [hSubmoduleEqAdd]
    calc (r + 1) ^ 2 * (R + T⁻¹) ≤ Q ^ 2 * (2 * Q) :=
          mul_le_mul hPowEqPowLePowLeft_24 (by linarith) (by linarith) (sq_nonneg Q)
      _ = 2 * Q ^ 3 := by ring
  have hIdealMembershipEqRpowNonneg : 0 ≤ MapMulMapPCondition := by rw [hRed]; linarith
  have hPowEqBy_267 : MapMulMapPCondition ≤ Q ^ 4 := by
    rw [hRed]
    have b1Impl : 23 * Q ^ 3 ≤ Q ^ 4 := hQs 3 23 (by norm_num)
    have b2Impl : Q ≤ Q ^ 3 := le_self_pow₀ hQ1Impl (by norm_num)
    linarith
  have hERk : 0 ≤ MatrixIffCondition := by
    rw [hAddIdentity_17, hAddIdentity_107]
    have := mul_nonneg hChNonneg hD0
    have := mul_nonneg (sq_nonneg (r + 1)) hLogEqMulNonneg_17
    have := mul_nonneg (by linarith : (0 : ℝ) ≤ r + 2) hLogEqMulNonneg_17
    linarith
  have hPowEqBy_167 : MatrixIffCondition ≤ Q ^ 4 * Y := by
    rw [hAddIdentity_17, hAddIdentity_107]
    have d1 : ch * D ≤ Q ^ 2 * Y := mul_le_mul (hChLeAdd.trans hPowEqPowLePowLeft_24) (hD1.trans hMulEqBy_55) hD0 (sq_nonneg Q)
    have d2 : (r + 1) ^ 2 * (T ^ 6 * Real.log S) ≤ Q ^ 2 * (3 * Q * Y) :=
      mul_le_mul hPowEqPowLePowLeft_24 hLogEqBy_141 hLogEqMulNonneg_17 (sq_nonneg Q)
    have d3 : (r + 2) * (T ^ 6 * Real.log S) ≤ Q * (3 * Q * Y) := mul_le_mul hAddIdentity_161 hLogEqBy_141 hLogEqMulNonneg_17 hAevalGtElim.le
    have mulLePow : Q ^ 2 * Y ≤ Q ^ 3 * Y := mul_le_mul_of_nonneg_right (hleInProof 2 3 (by norm_num)) hY0Impl
    have valuationIdentity_8 : 7 * Q ^ 3 * Y ≤ Q ^ 4 * Y := mul_le_mul_of_nonneg_right (hQs 3 7 (by norm_num)) hY0Impl
    linarith
  have hPowIdentity_339 : MatrixIffCondition ≤ S / 10 ^ 9 :=
    calc MatrixIffCondition ≤ Q ^ 4 * Y := hPowEqBy_167
      _ ≤ Q ^ 11 * Y := mul_le_mul_of_nonneg_right (hleInProof 4 11 (by norm_num)) hY0Impl
      _ ≤ S / 10 ^ 9 := containsSpecialLinearLog
  have hElimIdentityEqBy : 0 ≤ elimIdentity_3 := by
    rw [hElimIdentityEqAdd]
    exact add_nonneg (mul_nonneg (sq_nonneg _) (by linarith)) (mul_nonneg (by linarith) ht0Impl.le)
  have hElimIdentityEqBy_2 : elimIdentity_3 ≤ 5 * Q ^ 2 * u⁻¹ := by
    rw [hElimIdentityEqAdd]
    have oneMemPow : (r + 1) ^ 2 * (o + T⁻¹) ≤ Q ^ 2 * (2 * u⁻¹) :=
      mul_le_mul hPowEqPowLePowLeft_24 (by linarith) (by linarith) (sq_nonneg Q)
    have powBoundInProof : (2 * r + r + 3) * T⁻¹ ≤ (3 * Q) * u⁻¹ := mul_le_mul (by linarith) htu ht0Impl.le (by linarith)
    have oneBound : Q * u⁻¹ ≤ Q ^ 2 * u⁻¹ := mul_le_mul_of_nonneg_right (le_self_pow₀ hQ1Impl (by norm_num)) hInvPosIdentity_4.le
    linarith
  have hElimIdentityEqBy_3 : elimIdentity_3 ≤ 1 := by
    have := hPowIdentity_161 3 (by norm_num)
    have h5 : 5 * Q ^ 2 * u⁻¹ ≤ Q ^ 3 * u⁻¹ := mul_le_mul_of_nonneg_right (hQs 2 5 (by norm_num)) hInvPosIdentity_4.le
    linarith
  have hElimIdentityEqBy_4 : ϖ * (4 * MapMulMapPCondition + 4 * elimIdentity_3 + 2) + 4 ≤ unpairPair := by
    have p1 : (r + 1) ^ 2 ≤ 4 * r ^ 2 := by
      linarith [mul_nonneg (by linarith : (0 : ℝ) ≤ 3 * r + 1) (by linarith : (0 : ℝ) ≤ r - 1)]
    have p2 : submoduleInProof_30 ≤ 4 * r ^ 2 * (R + 1) := by
      rw [hSubmoduleEqAdd]; exact mul_le_mul p1 (by linarith) (by linarith) (by positivity)
    have p3Impl : (r + 1) * σ ≤ (2 * r) * (2 * Real.sqrt (M * L)) :=
      mul_le_mul (by linarith) (by rw [hSqrtIdentity]; linarith) (by linarith) (by linarith)
    have primrecGtPair : (r + 1) * σ * (1 + Real.log (σ / T⁻¹)) ≤
        (2 * r) * (2 * Real.sqrt (M * L)) * (3 * Real.log T) :=
      mul_le_mul p3Impl (by rw [hlam]; linarith) (by linarith) (mul_nonneg (by linarith) (by linarith))
    have primrecGt : r * (Real.sqrt (M * L) * Real.log T) ≤ r ^ 2 * (Real.sqrt (M * L) * Real.log T) :=
      mul_le_mul_of_nonneg_right hPowEqLeSelfPow_17 hSideEqMulNonneg
    have mulVecAddMulVecSmul : r ^ 2 ≤ r ^ 2 * R := le_mul_of_one_le_right (by positivity) hR
    have baseInProof : 1000 * (r ^ 2 * (R + Real.sqrt (M * L) * Real.log T)) ≤ X := by
      rw [hDerivativeIdentity_3]
      linarith [mul_le_mul_of_nonneg_right hC₀ (mul_nonneg (by positivity : (0 : ℝ) ≤ r ^ 2)
        (by linarith : (0 : ℝ) ≤ R + Real.sqrt (M * L) * Real.log T))]
    have hSqrtEqMulNonneg_2 : 0 ≤ r ^ 2 * (Real.sqrt (M * L) * Real.log T) := mul_nonneg (sq_nonneg r) hSideEqMulNonneg
    have q : 4 * MapMulMapPCondition + 4 * elimIdentity_3 + 2 + 4 * (1 / ϖ) ≤ X := by
      rw [hRed]; linarith
    have := mul_le_mul_of_nonneg_left q hValueNeZero_16.le
    linarith
  have hUnpairPairEqBy_2 : unpairPair / ϖ + 4 * MapMulMapPCondition + 4 * elimIdentity_3 + 10 ≤ T := by
    have a1 : Q ≤ Q ^ 4 := le_self_pow₀ hQ1Impl (by norm_num)
    have a2 : 6 * Q ^ 4 ≤ Q ^ 5 := hQs 4 6 (by norm_num)
    have a3 := hQp 5 (by norm_num)
    linarith
  have hMulNonnegIdentity_19 : 0 ≤ ν := by rw [hSqrtIdentity_5]; exact mul_nonneg (Real.sqrt_nonneg _) realInProof_32
  have hMulIdentity_193 : measureInProof_22 ≤ 2 * Q := by linarith
  have hPowIdentity_74 : ν ≤ 2 * Q ^ 3 := by
    rw [hSqrtIdentity_5, hr3Impl]
    calc r * Real.sqrt r * measureInProof_22 ≤ Q ^ 2 * (2 * Q) := mul_le_mul hSqrtEqBy_8 hMulIdentity_193 realInProof_32 (sq_nonneg Q)
      _ = 2 * Q ^ 3 := by ring
  have hLa : ν + elimIdentity_3 + 1 ≤ 3 * Q ^ 3 := by
    have := le_self_pow₀ hQ1Impl (by norm_num : 3 ≠ 0); linarith
  have hDerivativeLeMul : 0 ≤ ν + elimIdentity_3 + 1 := by linarith
  have hW1Impl : ϖ * (ν + elimIdentity_3 + 1) ^ 2 ≤ 9 * Q ^ 6 * Y := by
    have a1 : (ν + elimIdentity_3 + 1) ^ 2 ≤ (3 * Q ^ 3) ^ 2 := pow_le_pow_left₀ hDerivativeLeMul hLa 2
    have a2 : ϖ * (ν + elimIdentity_3 + 1) ^ 2 ≤ Y * (3 * Q ^ 3) ^ 2 :=
      mul_le_mul (hSqrt_4.trans hLogEqBy_16) a1 (sq_nonneg _) hY0Impl
    linarith
  have hW : 10 * MatrixIffCondition + ϖ * (ν + elimIdentity_3 + 1) ^ 2 + unpairPair * Real.log (6 * unpairPair) / ϖ + T ^ 6 * Real.log S ≤
      Q ^ 7 * Y := by
    have a1 : Q ^ 4 * Y ≤ Q ^ 6 * Y := mul_le_mul_of_nonneg_right (hleInProof 4 6 (by norm_num)) hY0Impl
    have a2 : Q ^ 2 * Y ≤ Q ^ 6 * Y := mul_le_mul_of_nonneg_right (hleInProof 2 6 (by norm_num)) hY0Impl
    have a3 : Q * Y ≤ Q ^ 6 * Y := mul_le_mul_of_nonneg_right (le_self_pow₀ hQ1Impl (by norm_num)) hY0Impl
    have a4Impl : 25 * Q ^ 6 * Y ≤ Q ^ 7 * Y := mul_le_mul_of_nonneg_right (hQs 6 25 (by norm_num)) hY0Impl
    have ackBound_2 : Q ^ 2 ≤ Q ^ 2 * Y := le_mul_of_one_le_right (sq_nonneg Q) hHahnSeriesIdentity
    linarith
  have hPolynomialGtAlgebraMap : 0 ≤ 10 * MatrixIffCondition + ϖ * (ν + elimIdentity_3 + 1) ^ 2 + unpairPair * Real.log (6 * unpairPair) / ϖ + T ^ 6 * Real.log S := by
    have := mul_nonneg hValueNeZero_16.le (sq_nonneg (ν + elimIdentity_3 + 1)); linarith
  have hElimIdentityUnpairPair : C₀ * (10 * MatrixIffCondition + ϖ * (ν + elimIdentity_3 + 1) ^ 2 + unpairPair * Real.log (6 * unpairPair) / ϖ +
      T ^ 6 * Real.log S) ≤ S / 10 ^ 9 := by
    calc _ ≤ Q * (Q ^ 7 * Y) := mul_le_mul hSqrt_6 hW hPolynomialGtAlgebraMap hAevalGtElim.le
      _ = Q ^ 8 * Y := by ring
      _ ≤ Q ^ 11 * Y := mul_le_mul_of_nonneg_right (hleInProof 8 11 (by norm_num)) hY0Impl
      _ ≤ S / 10 ^ 9 := containsSpecialLinearLog
  exact ⟨hAddIdentity_123, hAddIdentity_161, hPowEqPowLePowLeft_24, hLogEqBy_141, hLogEqMulNonneg_17, mvPolynomialGtInl, hLogEqBy_164, hSqrtCard_2, hLogIdentity_206, hLogEqBy_155, hSubmoduleEqBy_25, hIdealMembershipEqRpowNonneg, hPowEqBy_267,
    hERk, hPowEqBy_167, hPowIdentity_339, hElimIdentityEqBy, hElimIdentityEqBy_2, hElimIdentityEqBy_3, hElimIdentityEqBy_4, hUnpairPairEqBy_2, hMulNonnegIdentity_19, hMulIdentity_193, hPowIdentity_74, hLa, hDerivativeLeMul, hW1Impl, hW,
    hPolynomialGtAlgebraMap, hElimIdentityUnpairPair⟩

end ArtinLSeries.RampProfiles.LeOfPowLePowLeftSqrtTheory.SubmoduleSubmoduleConditionCondition
