module

public import P.ResidueBoxFamilies.FamilyOperations.Restrict
public import P.ResidueBoxFamilies.FamilyOperations.AlgebraMapMapRingHom

@[expose] public section

noncomputable section

namespace ArtinLSeries.RampProfiles.LeOfPowLePowLeftSqrtTheory

set_option maxHeartbeats 800000 in
theorem normLeEval (C₀ T h Θ Λ r M L R D o unpairPair measureInProof_22 ch : ℝ) (hC₀ : 1 ≤ C₀) (hT : 100 ≤ T) (hΘ : 100 ≤ Θ)
    (hPowBound_3 : Θ ^ (10000 * (⌈1000 * C₀⌉₊ + 1)) ≤ T) (intermediateFieldInProof_131 : T ^ (10000 * (⌈1000 * C₀⌉₊ + 1)) ≤ h)
    (hΛ : (h * T) ^ (10000 * (⌈1000 * C₀⌉₊ + 1)) ≤ Λ) (hhT : Real.log (h * T) ≤ Θ) (hr : 1 ≤ r)
    (hrM : r + 1 ≤ M) (hMBound_10 : M ≤ Θ) (hL1Impl : 1 ≤ L) (hLBound_3 : L ≤ Θ)
    (sqrtInProof_23 : 1000 * C₀ * r ^ 2 * (R + Real.sqrt (M * L) * Real.log T) * (2 / 5 * h) ≤ unpairPair)
    (unpairPair_7 : unpairPair ≤ 2 / 5 * h * Θ ^ (1000 * C₀)) (hD0 : 0 ≤ D) (hD1 : D ≤ h * T) (hR : 1 ≤ R) (hONonneg_2 : 0 ≤ o)
    (hPrimrecSuccIdentity : o ≤ T ^ (-(6 / 10 : ℝ))) (realInProof_32 : 0 ≤ measureInProof_22) (onePoint_30 : measureInProof_22 ≤ R + o) (hChNonneg : 0 ≤ ch) (hChLeAdd : ch ≤ (r + 1) ^ 2) :
    let S := (h * T) ^ 3
    let σ := Real.sqrt (M * L) + 1
    let submoduleInProof_30 := (r + 1) ^ 2 * (R + T⁻¹)
    let KillKillData := ch * D + (r + 1) ^ 2 * T ^ 6 * Real.log S
    let MapMulMapPCondition := submoduleInProof_30 + 20 * (r + 1) * σ * (1 + Real.log (σ / T⁻¹)) + r + 2
    let MatrixIffCondition := KillKillData + (r + 2) * T ^ 6 * Real.log S
    let elimIdentity_3 := (r + 1) ^ 2 * (o + T⁻¹) + (2 * r + r + 3) * T⁻¹
    let ν := Real.sqrt (r ^ 3) * measureInProof_22
    let ϖ := 2 / 5 * h
    let unpairPairElimIdentity := 3 * (unpairPair / ϖ) + C₀ * (elimIdentity_3 + T⁻¹ + 1 / ϖ)
    let elimIdentityUnpairPair := 10 * MatrixIffCondition + C₀ * (ϖ * (ν + elimIdentity_3 + 1) ^ 2 + unpairPair * Real.log (6 * unpairPair) / ϖ + T ^ 6 * Real.log S)
    (0 < h ∧ 100 ≤ S ∧ 10 ^ 9 ≤ T ∧ T ≤ S ∧ T ^ 8 ≤ S ∧ 1 / T ≤ T⁻¹ ∧ T⁻¹ ≤ 1 ∧ S ^ 140 ≤ Λ) ∧
    ((r + 1) ^ 2 * (R + 1) ≤ T ∧ (r + 1) ^ 2 * (D + T ^ 6 * Real.log S) ≤ S / 10 ^ 9) ∧
    (r ≤ T ∧ 1 ≤ σ ∧ σ ≤ T ∧ M * L ≤ σ ^ 2 ∧ MapMulMapPCondition ≤ T ∧ MatrixIffCondition ≤ S / 10 ^ 9) ∧
    (1 ≤ ϖ ∧ 0 ≤ MapMulMapPCondition ∧ 0 ≤ elimIdentity_3 ∧ 0 ≤ MatrixIffCondition ∧ ϖ * (4 * MapMulMapPCondition + 4 * elimIdentity_3 + 2) + 4 ≤ unpairPair ∧
      unpairPair / ϖ + 4 * MapMulMapPCondition + 4 * elimIdentity_3 + 10 ≤ T ∧
      C₀ * (10 * MatrixIffCondition + ϖ * (ν + elimIdentity_3 + 1) ^ 2 + unpairPair * Real.log (6 * unpairPair) / ϖ + T ^ 6 * Real.log S) ≤ S / 10 ^ 9) ∧
    ((10 * r)⁻¹ ≤ T ∧ unpairPairElimIdentity ≤ T ∧ elimIdentityUnpairPair ≤ S / 10 ^ 9) ∧
    ((10 * r)⁻¹ * unpairPairElimIdentity + T⁻¹ ≤ unpairPair / ϖ + 2 ∧
      (10 * r)⁻¹ * elimIdentityUnpairPair + T ^ 6 * Real.log S ≤
        (10 * r)⁻¹ * (10 * ch * D + 1000 * C₀ * ϖ * r ^ 3 * (measureInProof_22 + 1) ^ 2) + T ^ (10000 * (⌈1000 * C₀⌉₊ + 1)) ∧
      (10 * r)⁻¹ * (C₀ * (elimIdentity_3 + T⁻¹ + 1 / ϖ)) + T⁻¹ ≤ 1000 * C₀ * r ^ 2 * o + T ^ (-(9 / 10 : ℝ))) ∧
    ((10 * r)⁻¹ * (C₀ * (ν + elimIdentity_3 + 1)) ≤ 1000 * C₀ * Real.sqrt r * (measureInProof_22 + 1) ∧
      M * L ≤ T ^ (1 / 1000 : ℝ) ∧ (10 * r)⁻¹ * (3 * (8 * r)) ≤ 100 ∧
      (10 * r)⁻¹ * (3 * (0 + 2 / ϖ)) ≤ 1000 * C₀ / T) := by
  obtain ⟨K, hIntermediateFieldNonneg⟩ : ∃ K : ℕ, K = ⌈1000 * C₀⌉₊ + 1 := ⟨_, rfl⟩
  rw [← hIntermediateFieldNonneg] at hPowBound_3 intermediateFieldInProof_131 hΛ ⊢
  intro S σ submoduleInProof_30 KillKillData MapMulMapPCondition MatrixIffCondition elimIdentity_3 ν ϖ unpairPairElimIdentity elimIdentityUnpairPair
  have hSd : S = (h * T) ^ 3 := rfl
  have hSqrtIdentity : σ = Real.sqrt (M * L) + 1 := rfl
  have hSubmoduleEqAdd : submoduleInProof_30 = (r + 1) ^ 2 * (R + T⁻¹) := rfl
  have hAddIdentity_107 : KillKillData = ch * D + (r + 1) ^ 2 * T ^ 6 * Real.log S := rfl
  have hRed : MapMulMapPCondition = submoduleInProof_30 + 20 * (r + 1) * σ * (1 + Real.log (σ / T⁻¹)) + r + 2 := rfl
  have hAddIdentity_17 : MatrixIffCondition = KillKillData + (r + 2) * T ^ 6 * Real.log S := rfl
  have hElimIdentityEqAdd : elimIdentity_3 = (r + 1) ^ 2 * (o + T⁻¹) + (2 * r + r + 3) * T⁻¹ := rfl
  have hSqrtIdentity_5 : ν = Real.sqrt (r ^ 3) * measureInProof_22 := rfl
  have hMulIdentity_107 : ϖ = 2 / 5 * h := rfl
  have hUnpairPairIdentity_3 : unpairPairElimIdentity = 3 * (unpairPair / ϖ) + C₀ * (elimIdentity_3 + T⁻¹ + 1 / ϖ) := rfl
  have hElimIdentityIdentity : elimIdentityUnpairPair = 10 * MatrixIffCondition + C₀ * (ϖ * (ν + elimIdentity_3 + 1) ^ 2 + unpairPair * Real.log (6 * unpairPair) / ϖ +
      T ^ 6 * Real.log S) := rfl
  clear_value S σ submoduleInProof_30 KillKillData MapMulMapPCondition MatrixIffCondition elimIdentity_3 ν ϖ unpairPairElimIdentity elimIdentityUnpairPair
  obtain ⟨Q, u, X, Y, hA, hAddIdentity_123, hAddIdentity_161, hPowEqPowLePowLeft_24, hLogEqBy_141, hLogEqMulNonneg_17, mvPolynomialGtInl, hLogEqBy_164, hSqrtCard_2, hLogIdentity_206, hLogEqBy_155, hSubmoduleEqBy_25, hIdealMembershipEqRpowNonneg, hPowEqBy_267,
      hERk, hPowEqBy_167, hPowIdentity_339, hElimIdentityEqBy, hElimIdentityEqBy_2, hElimIdentityEqBy_3, hElimIdentityEqBy_4, hUnpairPairEqBy_2, hMulNonnegIdentity_19, hMulIdentity_193, hPowIdentity_74, hLa, hDerivativeLeMul, hW1Impl, hW,
      hPolynomialGtAlgebraMap, hElimIdentityUnpairPair⟩ :=
    SubmoduleSubmoduleConditionCondition.algebraMapMapRingHom C₀ T h Θ Λ r M L R unpairPair o S σ ϖ K D ch measureInProof_22 submoduleInProof_30 KillKillData MapMulMapPCondition MatrixIffCondition elimIdentity_3 ν hIntermediateFieldNonneg hC₀ hT hΘ hPowBound_3 intermediateFieldInProof_131 hΛ hhT hr hrM hMBound_10 hL1Impl hLBound_3 sqrtInProof_23 unpairPair_7 hR hPrimrecSuccIdentity hSd hSqrtIdentity hMulIdentity_107 hD0 hD1 hChNonneg hChLeAdd hONonneg_2 realInProof_32 onePoint_30 hSubmoduleEqAdd hAddIdentity_107
      hRed hAddIdentity_17 hElimIdentityEqAdd hSqrtIdentity_5
  unfold SubIsomFinIsomData.SqrtLogCondition at hA
  obtain ⟨hNatDegreeLeN_2, hud, hDerivativeIdentity_3, differentiableOnBall_3, hK, hOneStrictBound_2, hT0Impl, coefficientNormInProof, hr0, hC0Impl, hTBound_3, hLogEqBy_43, hAevalGtElim, hQ1Impl, hMulEqBy_53, hQp,
      hleInProof, hQs, hSqrt_5, hPowEqPowLePowRight_38, listHeightLog, hh1Impl, ht0Impl, ht1Impl, hValueNeZero_16, hSqrt_4, hByIdentity_8, hOneStrictBound_5, hOneDivPosIdentity_2, hAevalEqPow, hMulEqMulOneDivCancel,
      hu0, hAevalEqZero_3, hu1, logNumberField_3, hInvPosIdentity_4, hIdealGtElim, hMulLeMulOfNonnegRightIdentity_27, htu, onePosFinrank, hPowEqMul_5, hPowIdentity_161, hLogEqBy_64, hMulEqOneLeMulOfOneLeOfOneLe, hLogBound_42, hLogBound_44,
      hLogEqLogNonneg_40, hLogIdentity_100, hMulEqMulNonneg_25, hPowEqMulLeMul_6, hs0, hs2Impl, hs1, hSupportEqMemCoe, hσ1, algebraMapInProof_167, cardInProof_130, hlam, hLogEqLogNonneg_22, hLogEqLogLeLog_17, hLamNonneg_2,
      hLogIdentity_146, hr2Impl, hPowEqLeSelfPow_17, hSideEqMulNonneg, hUnpairPairIdentity_2, extInProof_16, hSqrt_6, hCastNonnegIdentity_12, hUnpairPairEqMulLeMulOfNonnegLeft, hUnpairPairEqDivLeIff, hUnpairPairEqDivNonneg, hLogEqLogNonneg_11, hLogEqBy_86, hUnpairPairEqBy,
      hUnpairPairEqDivNonneg_2, hSqrtEqSqrtNonneg_4, hSqrtEqBy_13, hSqrtEqSqrtLeSqrt_4, hr3Impl, hSqrtEqOneLeMulOfOneLeOfOneLe, hSqrtEqBy_8, hSqrtEqMulPow, subgroupInProof_18, hPowEqLeSelfPow_9, hY0Impl, hMulEqBy_55, hPowEqLeMulOfOneLeLeft_7, hLogEqBy_16,
      hHahnSeriesIdentity, hS, containsSpecialLinearLog, hTS, hPowEqBy_122, hPowLeT_3, hPowEqBy_121⟩ := hA
  have hAlgebraMapNeRoot : 0 < (10 * r)⁻¹ := inv_pos.2 (by linarith)
  have hIsFractionRingDistinct : (10 * r)⁻¹ * r = 1 / 10 := by rw [mul_inv, inv_mul_cancel_right₀ hr0.ne']; norm_num
  have hOneLeInvIdentity : (10 * r)⁻¹ ≤ 1 / 10 := by
    linarith [mul_le_mul_of_nonneg_left hr hAlgebraMapNeRoot.le]
  have hByIdentity_397 : unpairPairElimIdentity ≤ T := by
    rw [hUnpairPairIdentity_3]
    have a1 : C₀ * (elimIdentity_3 + T⁻¹ + 1 / ϖ) ≤ Q * 3 := mul_le_mul hSqrt_6 (by linarith) (by linarith) hAevalGtElim.le
    have a2 : 6 * Q ≤ Q ^ 2 := by rw [sq]; exact mul_le_mul_of_nonneg_right (by linarith) hAevalGtElim.le
    have a3 := hQp 2 (by norm_num)
    linarith
  have hPowEqBy_404 : elimIdentityUnpairPair ≤ S / 10 ^ 9 := by
    rw [hElimIdentityIdentity]
    have a1 : 10 * MatrixIffCondition ≤ C₀ * (10 * MatrixIffCondition) := le_mul_of_one_le_left (by linarith) hC₀
    linarith
  have hElimIdentityEqBy_5 : C₀ * (elimIdentity_3 + T⁻¹ + 1 / ϖ) ≤ 1 := by
    have a1 : elimIdentity_3 + T⁻¹ + 1 / ϖ ≤ 7 * Q ^ 2 * u⁻¹ := by
      have := mul_le_mul_of_nonneg_right (one_le_pow₀ (n := 2) hQ1Impl) hInvPosIdentity_4.le
      linarith
    have a2 : C₀ * (elimIdentity_3 + T⁻¹ + 1 / ϖ) ≤ Q * (7 * Q ^ 2 * u⁻¹) :=
      mul_le_mul hSqrt_6 a1 (by linarith) hAevalGtElim.le
    have a3 : 7 * Q ^ 3 * u⁻¹ ≤ Q ^ 4 * u⁻¹ :=
      mul_le_mul_of_nonneg_right (hQs 3 7 (by norm_num)) hInvPosIdentity_4.le
    have a4Impl := hPowIdentity_161 4 (by norm_num)
    linarith
  have hUnpairPairEqBy_3 : (10 * r)⁻¹ * unpairPairElimIdentity + T⁻¹ ≤ unpairPair / ϖ + 2 := by
    rw [hUnpairPairIdentity_3]
    have a1 : (10 * r)⁻¹ * (3 * (unpairPair / ϖ)) ≤ 1 * (unpairPair / ϖ) := by
      rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right (by linarith) hUnpairPairEqDivNonneg
    have a2 : (10 * r)⁻¹ * (C₀ * (elimIdentity_3 + T⁻¹ + 1 / ϖ)) ≤ (10 * r)⁻¹ * 1 :=
      mul_le_mul_of_nonneg_left hElimIdentityEqBy_5 hAlgebraMapNeRoot.le
    linarith
  have hLogBound_108 : (10 * r)⁻¹ * elimIdentityUnpairPair + T ^ 6 * Real.log S ≤
      (10 * r)⁻¹ * (10 * ch * D + 1000 * C₀ * ϖ * r ^ 3 * (measureInProof_22 + 1) ^ 2) + T ^ (10000 * K) := by
    have k1Impl : (ν + elimIdentity_3 + 1) ^ 2 ≤ 1000 * r ^ 3 * (measureInProof_22 + 1) ^ 2 := by
      have a1 : ν + elimIdentity_3 + 1 ≤ 2 * (r * Real.sqrt r) * (measureInProof_22 + 1) := by
        rw [hSqrtIdentity_5, hr3Impl]
        linarith [mul_le_mul_of_nonneg_right hSqrtEqOneLeMulOfOneLeOfOneLe (by linarith : (0 : ℝ) ≤ measureInProof_22 + 1)]
      have a2 : (ν + elimIdentity_3 + 1) ^ 2 ≤ (2 * (r * Real.sqrt r) * (measureInProof_22 + 1)) ^ 2 :=
        pow_le_pow_left₀ hDerivativeLeMul a1 2
      have a3 : (2 * (r * Real.sqrt r) * (measureInProof_22 + 1)) ^ 2 = 4 * r ^ 3 * (measureInProof_22 + 1) ^ 2 := by
        rw [show (2 * (r * Real.sqrt r) * (measureInProof_22 + 1)) ^ 2 = 4 * (r * Real.sqrt r) ^ 2 * (measureInProof_22 + 1) ^ 2 by ring,
          hSqrtEqMulPow]
      have a4Impl : 0 ≤ r ^ 3 * (measureInProof_22 + 1) ^ 2 := mul_nonneg (pow_pos hr0 3).le (sq_nonneg _)
      linarith
    have k1' : C₀ * (ϖ * (ν + elimIdentity_3 + 1) ^ 2) ≤ 1000 * C₀ * ϖ * r ^ 3 * (measureInProof_22 + 1) ^ 2 := by
      have := mul_le_mul_of_nonneg_left k1Impl (mul_nonneg hC0Impl hValueNeZero_16.le)
      linarith
    obtain ⟨V, hDerivBound⟩ : ∃ V : ℝ, V = 10 * (((r + 1) ^ 2 + (r + 2)) * (T ^ 6 * Real.log S)) +
        C₀ * (unpairPair * Real.log (6 * unpairPair) / ϖ + T ^ 6 * Real.log S) := ⟨_, rfl⟩
    have k2Impl : 0 ≤ V := by
      rw [hDerivBound]
      have := mul_nonneg (add_nonneg (sq_nonneg (r + 1)) (by linarith : (0 : ℝ) ≤ r + 2)) hLogEqMulNonneg_17
      have := mul_nonneg hC0Impl (add_nonneg hUnpairPairEqDivNonneg_2 hLogEqMulNonneg_17)
      linarith
    have k3 : V + T ^ 6 * Real.log S ≤ T ^ (10000 * K) := by
      rw [hDerivBound]
      have b1Impl : T ^ 6 * Real.log S ≤ 3 * Q * T ^ 6 := by
        linarith [mul_le_mul_of_nonneg_left hLogIdentity_100 subgroupInProof_18.le]
      have b0Impl : (r + 1) ^ 2 + (r + 2) ≤ 2 * Q ^ 2 := by
        linarith [le_self_pow₀ hQ1Impl (by norm_num : 2 ≠ 0)]
      have b2Impl : ((r + 1) ^ 2 + (r + 2)) * (T ^ 6 * Real.log S) ≤ (2 * Q ^ 2) * (3 * Q * T ^ 6) :=
        mul_le_mul b0Impl b1Impl hLogEqMulNonneg_17 (by positivity)
      have b4Impl : C₀ * (unpairPair * Real.log (6 * unpairPair) / ϖ + T ^ 6 * Real.log S) ≤
          Q * (3 * Q ^ 2 + 3 * Q * T ^ 6) :=
        mul_le_mul hSqrt_6 (by linarith) (add_nonneg hUnpairPairEqDivNonneg_2 hLogEqMulNonneg_17) hAevalGtElim.le
      have pointSubmoduleLePow : Q ^ 3 ≤ Q ^ 3 * T ^ 6 := le_mul_of_one_le_right (pow_pos hAevalGtElim 3).le hPowEqLeSelfPow_9
      have phiInProof : Q * T ^ 6 ≤ Q ^ 3 * T ^ 6 :=
        mul_le_mul_of_nonneg_right (le_self_pow₀ hQ1Impl (by norm_num)) subgroupInProof_18.le
      have phiInProof_2 : Q ^ 2 * T ^ 6 ≤ Q ^ 3 * T ^ 6 :=
        mul_le_mul_of_nonneg_right (hleInProof 2 3 (by norm_num)) subgroupInProof_18.le
      have aclInProof : 70 * Q ^ 3 * T ^ 6 ≤ Q ^ 4 * T ^ 6 :=
        mul_le_mul_of_nonneg_right (hQs 3 70 (by norm_num)) subgroupInProof_18.le
      have reindexFromBlocks : Q ^ 4 * T ^ 6 ≤ T * T ^ 6 := mul_le_mul_of_nonneg_right (hQp 4 (by norm_num)) subgroupInProof_18.le
      have artinLSeriesFilter_4 : 0 ≤ Q ^ 3 * T ^ 6 := (mul_pos (pow_pos hAevalGtElim 3) subgroupInProof_18).le
      have hMulEqMulLeMul_2 : T * T ^ 6 ≤ T ^ (10000 * K) := by
        rw [← pow_succ']; exact pow_le_pow_right₀ coefficientNormInProof (by omega)
      linarith
    have split : elimIdentityUnpairPair = 10 * (ch * D) + V + C₀ * (ϖ * (ν + elimIdentity_3 + 1) ^ 2) := by
      rw [hElimIdentityIdentity, hAddIdentity_17, hAddIdentity_107, hDerivBound]; ring
    rw [split]
    have m1 := mul_le_mul_of_nonneg_left k1' hAlgebraMapNeRoot.le
    have prodEqMul : (10 * r)⁻¹ * V ≤ V := mul_le_of_le_one_left k2Impl (by linarith)
    linarith
  have hElimIdentityBound : (10 * r)⁻¹ * (C₀ * (elimIdentity_3 + T⁻¹ + 1 / ϖ)) + T⁻¹ ≤
      1000 * C₀ * r ^ 2 * o + T ^ (-(9 / 10 : ℝ)) := by
    rw [hPowEqMul_5, hElimIdentityEqAdd]
    have p1 : (r + 1) ^ 2 ≤ 4 * r ^ 2 := by
      linarith [mul_nonneg (by linarith : (0 : ℝ) ≤ 3 * r + 1) (by linarith : (0 : ℝ) ≤ r - 1)]
    have hPowEqMulAssoc_5 : (10 * r)⁻¹ * r ^ 2 = r / 10 := by rw [sq, ← mul_assoc, hIsFractionRingDistinct]; ring
    have c1 : (10 * r)⁻¹ * (r + 1) ^ 2 ≤ 1000 * r ^ 2 := by
      have := mul_le_mul_of_nonneg_left p1 hAlgebraMapNeRoot.le
      linarith
    have c2 := mul_le_mul_of_nonneg_right c1 (mul_nonneg hC0Impl hONonneg_2)
    obtain ⟨G, differentiableAtInProof_33⟩ : ∃ G : ℝ, G = (r + 1) ^ 2 * T⁻¹ + (2 * r + r + 3) * T⁻¹ + T⁻¹ + 1 / ϖ :=
      ⟨_, rfl⟩
    have hByIdentity_766 : 0 ≤ G := by
      rw [differentiableAtInProof_33]
      have := mul_nonneg (sq_nonneg (r + 1)) ht0Impl.le
      have := mul_nonneg (by linarith : (0 : ℝ) ≤ 2 * r + r + 3) ht0Impl.le
      linarith
    have c3Impl : C₀ * G ≤ Q * (2 * Q ^ 2 * T⁻¹) := by
      refine mul_le_mul hSqrt_6 ?_ hByIdentity_766 hAevalGtElim.le
      rw [differentiableAtInProof_33]
      have d1 := mul_le_mul_of_nonneg_right hPowEqPowLePowLeft_24 ht0Impl.le
      have d2 := mul_le_mul_of_nonneg_right (by linarith : 2 * r + r + 3 ≤ 3 * Q) ht0Impl.le
      have d3 : 3 * Q + 2 ≤ Q ^ 2 := by
        rw [sq]; linarith [mul_le_mul_of_nonneg_right (by linarith : (5 : ℝ) ≤ Q) hAevalGtElim.le]
      have mulLePow := mul_le_mul_of_nonneg_right d3 ht0Impl.le
      linarith
    have ofNatCond : (10 * r)⁻¹ * (C₀ * G) ≤ C₀ * G :=
      mul_le_of_le_one_left (mul_nonneg hC0Impl hByIdentity_766) (by linarith)
    have ofNatCond_2 : (2 * Q ^ 3 + 1) * T⁻¹ ≤ u * T⁻¹ := by
      refine mul_le_mul_of_nonneg_right ?_ ht0Impl.le
      have e1 : 3 * Q ^ 3 ≤ Q ^ 4 := hQs 3 3 (by norm_num)
      have e2 : Q ^ 4 ≤ Q ^ 1000 := hleInProof 4 1000 (by norm_num)
      have e3Impl : 1 ≤ Q ^ 3 := one_le_pow₀ hQ1Impl
      linarith
    have split : C₀ * ((r + 1) ^ 2 * (o + T⁻¹) + (2 * r + r + 3) * T⁻¹ + T⁻¹ + 1 / ϖ) =
        C₀ * (r + 1) ^ 2 * o + C₀ * G := by
      rw [differentiableAtInProof_33]; ring
    rw [split]
    linarith
  have hElimIdentityEqBy_6 : (10 * r)⁻¹ * (C₀ * (ν + elimIdentity_3 + 1)) ≤ 1000 * C₀ * Real.sqrt r * (measureInProof_22 + 1) := by
    have hAlgebraMapDistinct_11 : (10 * r)⁻¹ * ν = Real.sqrt r * measureInProof_22 / 10 := by
      rw [hSqrtIdentity_5, hr3Impl]
      calc (10 * r)⁻¹ * (r * Real.sqrt r * measureInProof_22) = ((10 * r)⁻¹ * r) * Real.sqrt r * measureInProof_22 := by ring
        _ = Real.sqrt r * measureInProof_22 / 10 := by rw [hIsFractionRingDistinct]; ring
    have a1 : (10 * r)⁻¹ * (elimIdentity_3 + 1) ≤ (10 * r)⁻¹ * 2 := mul_le_mul_of_nonneg_left (by linarith) hAlgebraMapNeRoot.le
    have a2 : 0 ≤ Real.sqrt r * measureInProof_22 := mul_nonneg hSqrtEqSqrtNonneg_4 realInProof_32
    have a3 : (10 * r)⁻¹ * (ν + elimIdentity_3 + 1) ≤ 1000 * Real.sqrt r * (measureInProof_22 + 1) := by linarith
    have := mul_le_mul_of_nonneg_left a3 hC0Impl
    linarith
  have hPowEqBy_402 : M * L ≤ T ^ (1 / 1000 : ℝ) := by
    have hw0 : 0 < T ^ (1 / 1000 : ℝ) := Real.rpow_pos_of_pos hT0Impl _
    have hw : (T ^ (1 / 1000 : ℝ)) ^ 1000 = T := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hT0Impl.le]; norm_num
    have hAevalEqZero_2 : Q ^ 10 ≤ T ^ (1 / 1000 : ℝ) := by
      refine le_of_pow_le_pow_left₀ (n := 1000) (by norm_num) hw0.le ?_
      rw [hw, ← pow_mul]; exact hQp _ (by norm_num)
    have := le_self_pow₀ hQ1Impl (by norm_num : 10 ≠ 0)
    linarith
  have hMulIdentity_433 : (10 * r)⁻¹ * (3 * (8 * r)) ≤ 100 := by linarith
  have hAddEqBy_119 : (10 * r)⁻¹ * (3 * (0 + 2 / ϖ)) ≤ 1000 * C₀ / T := by
    have a1 : 1000 * C₀ / T = 1000 * C₀ * T⁻¹ := div_eq_mul_inv _ _
    have a2 : (2 : ℝ) / ϖ = 2 * (1 / ϖ) := by ring
    have a3 : (10 * r)⁻¹ * (1 / ϖ) ≤ 1 / 10 * T⁻¹ := mul_le_mul hOneLeInvIdentity hAevalEqPow hOneDivPosIdentity_2.le (by norm_num)
    have a4Impl : T⁻¹ ≤ C₀ * T⁻¹ := le_mul_of_one_le_left ht0Impl.le hC₀
    rw [a1, a2]
    linarith
  refine ⟨⟨listHeightLog, by linarith, hPowLeT_3, hTS, hPowEqBy_122, (one_div T).le, ht1Impl, hPowEqBy_121⟩, ⟨mvPolynomialGtInl, hLogEqBy_164⟩,
    ⟨by linarith, hσ1, cardInProof_130, by rw [hSqrtIdentity]; linarith [hs2Impl, hs0], hPowEqBy_267.trans (hQp 4 (by norm_num)), hPowIdentity_339⟩,
    ⟨hOneStrictBound_5, hIdealMembershipEqRpowNonneg, hElimIdentityEqBy, hERk, hElimIdentityEqBy_4, hUnpairPairEqBy_2, hElimIdentityUnpairPair⟩, ⟨by linarith, hByIdentity_397, hPowEqBy_404⟩, ⟨hUnpairPairEqBy_3, hLogBound_108, hElimIdentityBound⟩,
    ⟨hElimIdentityEqBy_6, hPowEqBy_402, hMulIdentity_433, hAddEqBy_119⟩⟩

end ArtinLSeries.RampProfiles.LeOfPowLePowLeftSqrtTheory
