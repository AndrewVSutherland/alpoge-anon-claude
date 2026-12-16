module
public import P.ResidueBoxFamilies.ParameterRegimes.AlgebraMapLenLogEnvData
public import P.ResidueBoxFamilies.ProductApproximation.HUSqrtNonneg

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ArtinLSeries.FilterExpCondition.NSideTheory_2
open ZeroFreeHalfPlane ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction ArtinLSeries.FamilyOperations ArtinLSeries.BoxShearEstimates ArtinLSeries.RpowLeRpowOfExponentLeRpowOneTheory ArtinLSeries.FilterExpCondition

theorem expBound_38 {η : ℝ} (hη : 0 < η) (hSupportMembership_2 : η ≤ 100⁻¹) : Real.exp (logInProof_3 η * η) ≤ 1.9 := by
  have h1 : (logInProof_3 η : ℝ) * η ≤ Real.log 1.8 + η := by
    unfold logInProof_3
    have h3 := mul_lt_mul_of_pos_right (Int.ceil_lt_add_one (Real.log 1.8 / η)) hη
    have h2 : Real.log 1.8 / η * η = Real.log 1.8 := div_mul_cancel₀ _ hη.ne'
    nlinarith
  have h3 : Real.exp (logInProof_3 η * η) ≤ 1.8 * Real.exp η := by
    calc Real.exp (logInProof_3 η * η) ≤ Real.exp (Real.log 1.8 + η) := Real.exp_le_exp.mpr h1
      _ = 1.8 * Real.exp η := by rw [Real.exp_add, Real.exp_log (by norm_num)]
  have he : Real.exp η * Real.exp (-η) = 1 := by rw [← Real.exp_add]; simp
  have hA := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (-η)) (Real.exp_pos η).le
  have hB := mul_le_mul_of_nonneg_left hSupportMembership_2 (Real.exp_pos η).le
  norm_num at hA hB h3 ⊢
  nlinarith

theorem coefficientNormLeMulOfOneLeLeft {ω : TotalDegreeRegularCondition} {h T : ℝ} (hh1Impl : 1 ≤ h) (hPowLeT_3 : 10 ^ 9 ≤ T) (hPowLeH_2 : T ^ 15 ≤ h)
    (hΛ : (h * T) ^ 420 ≤ ω.Λ) : FamilyOperations.ElimBoundHRData ((h * T) ^ 3) (T ^ 2) (T ^ 2)⁻¹ := by
  have coefficientNormInProof : (1 : ℝ) ≤ T := by linarith
  have hT0Impl : (0 : ℝ) < T := by linarith
  have hhT : T ≤ h * T := le_mul_of_one_le_left hT0Impl.le hh1Impl
  have hMulEqOneLeMulOfOneLeOfOneLe : (1 : ℝ) ≤ h * T := one_le_mul_of_one_le_of_one_le hh1Impl coefficientNormInProof
  have hPowEqPowSucc_6 : T ^ 16 ≤ h * T := by rw [pow_succ]; exact mul_le_mul_of_nonneg_right hPowLeH_2 hT0Impl.le
  have hPowEqLeSelfPow_73 : h * T ≤ (h * T) ^ 3 := le_self_pow₀ hMulEqOneLeMulOfOneLeOfOneLe (by norm_num)
  have hT2Impl : T ≤ T ^ 2 := le_self_pow₀ coefficientNormInProof (by norm_num)
  have hPowEqPowLePowRight_205 : T ^ 2 ≤ T ^ 16 := pow_le_pow_right₀ coefficientNormInProof (by norm_num)
  exact
    { hPowLeS := by linarith
      hPowBound_6 := by  linarith
      hSBound := by  linarith
      hPowLeS_2 := by
        calc (T ^    2) ^ 8 = T ^ 16 := by ring
          _ ≤ _ :=   by linarith
      hLe_9 := by rw [one_div]
      hOneBound := inv_le_one_of_one_le₀ (by linarith)
      elimBound := ⟨ω, by
        calc ((h *   T) ^ 3) ^ 140 = (h * T) ^ 420 := by ring
          _ ≤ _ :=   hΛ⟩ }

theorem algebraMapLeOne_26 {Θ k ϖ : ℝ} {algebraMapInProof c : ℕ} (hΘ : 2 ≤ Θ) (hk0Impl : 0 ≤ k)
    (hk : k ≤ 2 * ((Θ ^ 4) ^ algebraMapInProof * Θ ^ 20)) (hValueNeZero_16 : 0 ≤ ϖ) (hϖ : ϖ ≤ Θ ^ (-((c : ℝ) / 10)))
    (hc : (8 * algebraMapInProof + 21) * 10 ≤ c) : k * (Θ ^ 4) ^ algebraMapInProof * ϖ ≤ 1 := by
  have hFrameIdentity_4 : (0 : ℝ) < Θ := by linarith
  have hA : k * (Θ ^ 4) ^ algebraMapInProof ≤ Θ ^ (8 * algebraMapInProof + 21) := by
    calc k * (Θ ^ 4) ^ algebraMapInProof ≤ 2 * ((Θ ^ 4) ^ algebraMapInProof * Θ ^ 20) * (Θ ^ 4) ^ algebraMapInProof := by gcongr
      _ = 2 * Θ ^ (8 * algebraMapInProof + 20) := by rw [← pow_mul]; ring
      _ ≤ Θ * Θ ^ (8 * algebraMapInProof + 20) := by gcongr
      _ = Θ ^ (8 * algebraMapInProof + 21) := by ring
  have hB : Θ ^ (8 * algebraMapInProof + 21) * Θ ^ (-((c : ℝ) / 10)) ≤ 1 := by
    rw [← Real.rpow_natCast, ← Real.rpow_add hFrameIdentity_4]
    apply Real.rpow_le_one_of_one_le_of_nonpos (by linarith)
    have : ((8 * algebraMapInProof + 21 : ℕ) : ℝ) * 10 ≤ c := by exact_mod_cast hc
    push_cast at this ⊢
    linarith
  calc k * (Θ ^ 4) ^ algebraMapInProof * ϖ ≤ Θ ^ (8 * algebraMapInProof + 21) * Θ ^ (-((c : ℝ) / 10)) :=
        mul_le_mul hA hϖ hValueNeZero_16 (by positivity)
    _ ≤ 1 := hB

theorem logLePow_116 {Θ k : ℝ} {K : ℕ} (hΘ : 2 ≤ Θ) (hk : 0 < k) (hKBound : 2 * k ≤ Θ ^ K)
    (hK : (K : ℝ) ≤ 3 * Θ) : Real.log (2 * k) ≤ Θ ^ 4 := by
  have hFrameIdentity_4 : (0 : ℝ) < Θ := by linarith
  have hLogEqLogLeLog_5 : Real.log Θ ≤ Θ := by have := Real.log_le_sub_one_of_pos hFrameIdentity_4; linarith
  have hLogEqLogNonneg_63 : 0 ≤ Real.log Θ := Real.log_nonneg (by linarith)
  have hTBound_3 : (3 : ℝ) ≤ Θ ^ 2 := by nlinarith
  calc Real.log (2 * k) ≤ Real.log (Θ ^ K) := Real.log_le_log (by linarith) hKBound
    _ = (K : ℝ) * Real.log Θ := Real.log_pow _ _
    _ ≤ (3 * Θ) * Θ := mul_le_mul hK hLogEqLogLeLog_5 hLogEqLogNonneg_63 (by positivity)
    _ ≤ Θ ^ 4 := by nlinarith [mul_le_mul_of_nonneg_left hTBound_3 (sq_nonneg Θ)]

theorem algebraMapInProof_94 {algebraMapInProof c : ℕ} {Θ : ℝ} {sc : UltrafilterTendstoAtTopRepData} {h η : ℝ} {M : ℕ} (hOneStrictBound_2 : 1 ≤ Θ) (hc : 4 * algebraMapInProof ≤ c)
    (hE : padicAlgCl c Θ sc h η M) : padicAlgCl algebraMapInProof (Θ ^ 4) sc h η M := by
  have hFrameIdentity_4 : (0 : ℝ) < Θ := by linarith
  have hPowEqPowPos_2 : Θ ≤ Θ ^ 4 := le_self_pow₀ hOneStrictBound_2 (by norm_num)
  have E1Impl := ArtinLSeries.BoxShearEstimates.padicAlgCl.mono (show algebraMapInProof ≤ c by omega) hE
  have SubPairwiseCondition := ArtinLSeries.BoxShearEstimates.padicAlgCl.mono hc hE
  exact { E1Impl with
    hPowBound_10 := by rw [← pow_mul]; exact SubPairwiseCondition.hPowBound_10
    hLe_3 := by
      have h := SubPairwiseCondition.hLe_3
      have hh : (Θ ^ 4) ^ (-(algebraMapInProof : ℝ)) = Θ ^ (-((4 * algebraMapInProof : ℕ) : ℝ)) := by
        rw [← Real.rpow_natCast Θ 4, ← Real.rpow_mul hFrameIdentity_4.le]; congr 1; push_cast; ring
      rw [hh]; exact h
    logBound_22 := E1Impl.logBound_22.trans hPowEqPowPos_2
    hLogBound_13 := E1Impl.hLogBound_13.trans hPowEqPowPos_2
    hLogBound_7 := E1Impl.hLogBound_7.trans hPowEqPowPos_2 }

theorem algebraMapMinSqrt_3 (algebraMapInProof matrixInProof_11 cS : ℕ) (c₁ : ℝ) (hc₁ : (4 * algebraMapInProof + 20 : ℝ) ≤ c₁) (c : ℕ)
    (hc : 10 ^ 6 * (algebraMapInProof + matrixInProof_11 + cS + ⌈c₁⌉₊ + 1) ≤ c) {Θ : ℝ} {w : PairMemDomUpperData} {sc : UltrafilterTendstoAtTopRepData} {h η : ℝ}
    {m : ℕ} {Λ : Type} [Fintype Λ] [DecidableEq Λ] [Nonempty Λ] {f : Λ → ℤ → ℕ} {e e' : ℕ → ℕ} {G : ℕ}
    {E ρ o ε lo U δ zc : ℝ} {L : List ℕ}
    (hm : 1 ≤ m) (H : SqrtData (c : ℝ) c Θ w sc h η m f e e' G E ρ o ε lo U δ zc)
    (F : AlgebraMapLenLogEnvData algebraMapInProof c Θ sc h η m (Fintype.card (Λ × Fin (m + 1)) : ℝ) e e' G L.sum L.length) :
    LamEnvCardCeilData algebraMapInProof (Θ ^ 4) w sc h η m f (toNNRealAlgebraMap Θ) (minSqrtMin (matrixValuationSubring algebraMapInProof Θ)) (matrixValuationSubring algebraMapInProof Θ) (minSqrt sc G (matrixValuationSubring algebraMapInProof Θ))
    (sqrtLog_4 (minSqrt sc G (matrixValuationSubring algebraMapInProof Θ))) (algebraMapToNNReal h Θ) (generalTypeAdjoin algebraMapInProof h Θ) lo U zc ((Θ + 2) * Real.log 2 + 1) ((h * sc.T) ^ 3)
    (sc.T ^ 2) (sc.T ^ 2)⁻¹ ((e 0 : ℝ) - 1) (Θ + 2) (Θ ^ 3 * Real.sqrt (Fintype.card (Λ × Fin (m + 1)) : ℝ) / 4) (o + sc.T⁻¹ / 4)
    (Θ ^ (-c₁) / 4) := by
  have hLe_50 : (100 : ℝ) ≤ Θ := by have := F.leTransLe; norm_num at this; linarith
  have hOneStrictBound_2 : (1 : ℝ) ≤ Θ := by linarith
  have hFrameIdentity_4 : (0 : ℝ) < Θ := by linarith
  have hTBound_2 : (100 : ℝ) ≤ sc.T := sc.tEqLeSelfPowLe
  have coefficientNormInProof : (1 : ℝ) ≤ sc.T := by linarith
  have hT0Impl : (0 : ℝ) < sc.T := by linarith
  have hh1Impl : (1 : ℝ) ≤ h := by simpa using F.T_pow 0 (Nat.zero_le _)
  have listHeightLog : (0 : ℝ) < h := by linarith
  have hPowBound_3 : Θ ≤ sc.T := by simpa using F.hPowBound_7 1 (by omega)
  have hPowEqPowPos_2 : Θ ≤ Θ ^ 4 := le_self_pow₀ hOneStrictBound_2 (by norm_num)
  have hPowEqLeTrans : (4 : ℝ) ≤ Θ ^ 3 := le_trans (by linarith) (le_self_pow₀ hOneStrictBound_2 (by norm_num))
  have hMulEqBy_71 : 4 * Θ ≤ Θ ^ 4 := by nlinarith only [hPowEqLeTrans, hFrameIdentity_4]
  have hPowEqInvAnti : (8 : ℝ) ≤ Θ ^ 10 := le_trans (by linarith) (le_self_pow₀ hOneStrictBound_2 (by norm_num))
  have hcR : (10 ^ 6 : ℝ) ≤ c := by exact_mod_cast (by omega : 10 ^ 6 ≤ c)
  have hLogEqLogNonneg_5 : 0 ≤ Real.log sc.T := Real.log_nonneg coefficientNormInProof
  have hLogEqBy_37 : 1 ≤ Real.log sc.T := by
    have h1 := Real.exp_one_lt_d9
    norm_num at h1
    calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
      _ ≤ Real.log sc.T := Real.log_le_log (Real.exp_pos 1) (by linarith)
  have hPowEqMulNonneg_4 : (c : ℝ) ≤ 3 * Θ := by
    linarith only [F.hLogLeMul, mul_le_mul_of_nonneg_left hLogEqBy_37 (Nat.cast_nonneg (α := ℝ) c)]
  have hl2Impl : Real.log 2 < 1 := by have := Real.log_two_lt_d9; norm_num at this; linarith
  have hLogEqLogNonneg_6 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hz4Impl : (Θ + 2) * Real.log 2 + 1 ≤ 4 * Θ := by
    linarith only [mul_le_mul_of_nonneg_left hl2Impl.le (by linarith : (0 : ℝ) ≤ Θ + 2), hLe_50]
  have hM2 : (2 : ℝ) ≤ (Fintype.card (Λ × Fin (m + 1)) : ℝ) := F.hMBound_5
  have hPowEqPowLePowRight_4 : sc.T ^ (1 / 1000 : ℝ) ≤ sc.T := by
    simpa using Real.rpow_le_rpow_of_exponent_le coefficientNormInProof (by norm_num : (1 / 1000 : ℝ) ≤ 1)
  have hLogLePow_14 : (Fintype.card (Λ × Fin (m + 1)) : ℝ) ≤ sc.T := by
    have h1 : (Fintype.card (Λ × Fin (m + 1)) : ℝ) ≤ (Fintype.card (Λ × Fin (m + 1)) : ℝ) * (4 * Θ) :=
      le_mul_of_one_le_right (by linarith) (by linarith)
    linarith only [h1, F.hCardLePow, hPowEqPowLePowRight_4]
  have hk3 : (3 : ℝ) ≤ (matrixValuationSubring algebraMapInProof Θ : ℝ) := by
    have h1 : (1 : ℝ) ≤ (Θ ^ 4) ^ algebraMapInProof := one_le_pow₀ (one_le_pow₀ hOneStrictBound_2)
    have h2 : Θ ≤ Θ ^ 20 := le_self_pow₀ hOneStrictBound_2 (by norm_num)
    have h3 := mul_le_mul h1 h2 hFrameIdentity_4.le (by positivity)
    linarith only [h3, F.powLeCur, hLe_50]
  have hAlgebraMapIdentity_136 : (Θ ^ 4) ^ algebraMapInProof * Θ ^ 20 = Θ ^ (4 * algebraMapInProof + 20) := by rw [← pow_mul, ← pow_add]
  have hk2Impl : (matrixValuationSubring algebraMapInProof Θ : ℝ) ≤ 2 * Θ ^ (4 * algebraMapInProof + 20) := hAlgebraMapIdentity_136 ▸ F.submoduleMatrixBound
  have hKBound : 2 * (matrixValuationSubring algebraMapInProof Θ : ℝ) ≤ Θ ^ (4 * algebraMapInProof + 21) := by
    calc 2 * (matrixValuationSubring algebraMapInProof Θ : ℝ) ≤ 4 * Θ ^ (4 * algebraMapInProof + 20) := by linarith
      _ ≤ Θ * Θ ^ (4 * algebraMapInProof + 20) := by gcongr; linarith
      _ = Θ ^ (4 * algebraMapInProof + 21) := by ring
  have hkT : (matrixValuationSubring algebraMapInProof Θ : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ) := by
    have hK : Θ ^ (4 * algebraMapInProof + 21) ≤ sc.T ^ (1 / 1000 : ℝ) := by
      calc Θ ^ (4 * algebraMapInProof + 21) = Θ ^ (((1000 * (4 * algebraMapInProof + 21) : ℕ) : ℝ) * (1 / 1000 : ℝ)) := by
            rw [← Real.rpow_natCast]; congr 1; push_cast; ring
        _ = (Θ ^ (1000 * (4 * algebraMapInProof + 21))) ^ (1 / 1000 : ℝ) := by
            rw [Real.rpow_mul hFrameIdentity_4.le, Real.rpow_natCast]
        _ ≤ sc.T ^ (1 / 1000 : ℝ) := Real.rpow_le_rpow (by positivity) (F.hPowBound_7 _ (by omega)) (by norm_num)
    linarith
  have hPlace_2 : sc.T ^ algebraMapInProof ≤ (generalTypeAdjoin algebraMapInProof h Θ : ℝ) := by
    calc sc.T ^ algebraMapInProof = sc.T ^ (algebraMapInProof + 1) / sc.T := by rw [pow_succ]; field_simp
      _ ≤ h / Θ ^ (4 * algebraMapInProof + 10) :=
          div_le_div₀ listHeightLog.le (F.T_pow _ (by omega))      (by positivity) (F.hPowBound_7 _ (by omega))
      _ ≤ _ := F.hLe_6
  have hθ : (toNNRealAlgebraMap Θ : ℝ) = (Θ ^ 10)⁻¹ := by
    rw [toNNRealAlgebraMap, Real.coe_toNNReal _ (by positivity), Real.rpow_neg hFrameIdentity_4.le,
      show (10 : ℝ) = ((10 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  have extInProof_18 : (4 : ℝ) ≤ minSqrt sc G (matrixValuationSubring algebraMapInProof Θ) := by
    have h1 : Θ ^ (1 : ℝ) ≤ Θ ^ ((c : ℝ) / 2) :=
      Real.rpow_le_rpow_of_exponent_le hOneStrictBound_2 (by linarith)
    rw [Real.rpow_one] at h1
    linarith [F.powBoundInProof_9]
  have hSupportMembership_2 : η ≤ 100⁻¹ := by
    have h1 : Θ ^ (-(c : ℝ)) ≤ Θ ^ (-1 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le hOneStrictBound_2 (by linarith)
    rw [Real.rpow_neg_one] at h1
    exact F.hLe_3.trans (h1.trans (inv_anti₀ (by norm_num) hLe_50))
  have hOneLeSM : Real.sqrt (Fintype.card (Λ × Fin (m + 1)) : ℝ) ≤ (Fintype.card (Λ × Fin (m + 1)) : ℝ) := by
    have hsq : ∀ x : ℝ, 1 ≤ x → Real.sqrt x ≤ x := fun x hx =>
      (Real.sqrt_le_sqrt (by nlinarith only [hx] : x ≤ x ^ 2)).trans_eq (Real.sqrt_sq (by linarith))
    exact hsq _ (by linarith)
  have hT2Impl : sc.T ≤ sc.T ^ 2 := le_self_pow₀ coefficientNormInProof (by norm_num)
  have isLtInProof_6 : Θ ^ 3 * Real.sqrt (Fintype.card (Λ × Fin (m + 1)) : ℝ) ≤ sc.T ^ 2 := by
    calc Θ ^ 3 * Real.sqrt (Fintype.card (Λ × Fin (m + 1)) : ℝ)
        ≤ Θ ^ 3 * (Fintype.card (Λ × Fin (m + 1)) : ℝ) := mul_le_mul_of_nonneg_left hOneLeSM (by positivity)
      _ ≤ sc.T * sc.T := mul_le_mul (F.hPowBound_7 3 (by omega)) hLogLePow_14 (by positivity) (by positivity)
      _ = sc.T ^ 2 := by ring
  have hPowerSeriesBound : (Fintype.card (Λ × Fin (m + 1)) : ℝ) * ((Θ + 2) * Real.log 2 + 1) ≤ sc.T ^ (1 / 1000 : ℝ) :=
    (mul_le_mul_of_nonneg_left hz4Impl (by positivity)).trans F.hCardLePow
  have hPowEqCastNonneg := H.hLogBound_27 0 (Nat.zero_le _)
  rw [Real.log_pow] at hPowEqCastNonneg
  have hcc : (algebraMapInProof : ℝ) + 1 ≤ c := by exact_mod_cast (by omega : algebraMapInProof + 1 ≤ c)
  have hl : Real.log 2 ≤ Real.log sc.T := Real.log_le_log (by norm_num) (by linarith)
  exact {
    ne := inferInstance
    env := by rw [Fintype.card_prod, Fintype.card_fin]; exact algebraMapInProof_94 hOneStrictBound_2 (by omega) H.env
    hLe_6 := hPlace_2
    logInProof_10 := H.logInProof_10
    subInProof := H.subInProof
    valuationLeOne_2 := H.valuationLeOne_2
    ratio := expBound_38 F.hValuePos_2 hSupportMembership_2
    hLamBound_2 := by
      have hAevalDistinct_3 : h ≠ 0 := listHeightLog.ne'
      have hNeDistinct_7 : Θ ≠ 0 := hFrameIdentity_4.ne'
      rw [hθ, algebraMapToNNReal]; exact le_of_eq (by field_simp)
    normLeT := by
      have h8Impl : (toNNRealAlgebraMap Θ : ℝ) ≤ 1 / 8 := by rw [hθ, one_div]; exact inv_anti₀ (by norm_num) hPowEqInvAnti
      exact_mod_cast h8Impl
    powLeCur := by exact_mod_cast hk3
    submoduleMatrixBound := hkT
    inj := by
      intro a b hab
      apply Fin.ext
      simp only [minSqrtMin, add_left_inj] at hab
      exact_mod_cast hab
    nodes := by
      intro v
      refine ⟨?_, ?_⟩
      · simp only [minSqrtMin]; omega
      · simp only [minSqrtMin]; push_cast
        exact_mod_cast (by have := v.isLt; omega : (v : ℕ) + 1 ≤ matrixValuationSubring algebraMapInProof Θ)
    hLogLePow_7 := by
      have h1 := Real.log_le_sub_one_of_pos (by linarith : (0 : ℝ) < matrixValuationSubring algebraMapInProof Θ)
      have h2 := Real.rpow_le_rpow_of_exponent_le coefficientNormInProof (by norm_num : (1 / 1000 : ℝ) ≤ 1 / 100)
      linarith
    valuePos_5 := NNReal.coe_pos.mp (lt_of_lt_of_le (by positivity) hPlace_2)
    univIdentity := by rw [F.t_eq]; field_simp
    powBoundInProof_15 := by rw [algebraMapToNNReal]; nlinarith only [hPowEqInvAnti, listHeightLog]
    wLeV := by
      have h2 : (2 : ℝ) ≤ Θ ^ (4 * algebraMapInProof + 10) := le_trans (by linarith) (le_self_pow₀ hOneStrictBound_2 (by omega))
      calc (generalTypeAdjoin algebraMapInProof h Θ : ℝ) ≤ 2 * h / Θ ^ (4 * algebraMapInProof + 10) := F.wLeV
        _ ≤ h := by rw [div_le_iff₀ (by positivity)]; nlinarith only [h2, listHeightLog]
    powBoundInProof_9 := extInProof_18
    mulBoundInProof_18 := F.mulBoundInProof_18
    hPowEqLog_2 := by
      rw [sqrtLog_4, Real.sq_sqrt]
      exact div_nonneg (mul_nonneg (by norm_num) (Real.log_nonneg (by linarith))) (by linarith)
    hValueNonneg_7 := F.hValueNonneg_7
    hPowLeOne := algebraMapLeOne_26 (by linarith) (Nat.cast_nonneg _) F.submoduleMatrixBound F.hValueNonneg_7 F.hMinSqrtLePow (by omega)
    m_le_n := H.natAbsLeSubgroup
    hZcNonneg := H.hZcNonneg
    addLeMul_4 := H.addLeMul_4
    floor := by linarith only [hPowEqCastNonneg, hl, mul_le_mul_of_nonneg_right hcc hLogEqLogNonneg_5]
    hLogBound_35 := by
      have h2 : (algebraMapInProof : ℝ) * Real.log sc.T ≤ c * Real.log sc.T :=
        mul_le_mul_of_nonneg_right (by linarith) hLogEqLogNonneg_5
      linarith only [H.floor, h2]
    ceil := by linarith
    hOneLeZ := by
      have : 0 ≤ (Θ + 2) * Real.log 2 := mul_nonneg (by linarith) hLogEqLogNonneg_6.le
      linarith
    mulLeDim := hPowerSeriesBound
    natAbsLeSubgroup := by
      have hMultiplicityEqBy : (1 : ℝ) ≤ m := by exact_mod_cast hm
      nlinarith only [F.addBound_122, hMultiplicityEqBy, hPowEqPowPos_2]
    hZBound_3 := by linarith
    hLogBound_34 := logLePow_116 (by linarith) (by linarith) hKBound
      (le_trans (by exact_mod_cast (by omega : 4 * algebraMapInProof + 21 ≤ c)) hPowEqMulNonneg_4)
    rat := coefficientNormLeMulOfOneLeLeft hh1Impl (by have := F.leTransLe; linarith) (F.T_pow 15 (by omega))
      ((pow_le_pow_right₀ (one_le_mul_of_one_le_of_one_le hh1Impl coefficientNormInProof) (by omega)).trans H.env.hPowBound)
    hLe_45 := inv_anti₀ hT0Impl hT2Impl
    hLe_42 := by linarith only [isLtInProof_6, sq_nonneg sc.T]
    hAddLePow_2 := by
      have mvPolynomialInProof_45 : sc.T ^ 5 ≤ sc.G ^ 5 := pow_le_pow_left₀ hT0Impl.le sc.maxBound 5
      have memComplSingletonIff_5 : sc.T ^ 2 ≤ sc.T ^ 5 := pow_le_pow_right₀ coefficientNormInProof (by norm_num)
      linarith only [mvPolynomialInProof_45, memComplSingletonIff_5, isLtInProof_6, hT2Impl, hTBound_2]
    hSqrtBound := by
      have hs : 0 < Real.sqrt (Fintype.card (Λ × Fin (m + 1)) : ℝ) := Real.sqrt_pos.mpr (by linarith)
      rw [mul_div_right_comm, mul_div_assoc, div_self hs.ne', mul_one]
      have h3 := mul_le_mul_of_nonneg_right hOneStrictBound_2 (by positivity : (0 : ℝ) ≤ Θ ^ 3)
      linarith only [h3, hPowEqLeTrans]
    hCardBound_11 := by linarith only [hPowerSeriesBound, hPowEqPowLePowRight_4, hT2Impl]
    hLogBound_33 := by
      rw [Real.log_pow]; push_cast
      linarith only [H.env.logBound_22, hMulEqBy_71, hFrameIdentity_4]
    hPowBound_51 := by
      have powLePowIffRightOfLtOne : sc.T⁻¹ ≤ sc.T ^ (-(1 / 2 : ℝ)) := by
        rw [← Real.rpow_neg_one]; exact Real.rpow_le_rpow_of_exponent_le coefficientNormInProof (by norm_num)
      have : 0 ≤ sc.T ^ (-(1 / 2 : ℝ)) := by positivity
      linarith only [powLePowIffRightOfLtOne, H.powBoundInProof_47, this]
    hOneBound_16 := by
      have : Θ ^ (-c₁) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hOneStrictBound_2
        (by have : (0 : ℝ) ≤ algebraMapInProof := Nat.cast_nonneg _; linarith)
      linarith
    lo_le := by linarith [H.lo_le]
    monotoneLe := H.monotoneLe }

theorem matrixLog_12 (algebraMapInProof matrixInProof_11 cS : ℕ) (c₁ : ℝ) (hc₁ : (4 * algebraMapInProof + 20 : ℝ) ≤ c₁) (c : ℕ)
    (hc : 10 ^ 6 * (algebraMapInProof + matrixInProof_11 + cS + ⌈c₁⌉₊ + 1) ≤ c) {Θ : ℝ} {w : PairMemDomUpperData} {sc : UltrafilterTendstoAtTopRepData} {h η : ℝ}
    {m : ℕ} {Λ : Type} [Fintype Λ] [DecidableEq Λ] [Nonempty Λ] {f : Λ → ℤ → ℕ} {e e' : ℕ → ℕ} {G : ℕ}
    {E ρ o ε lo U δ zc : ℝ} {L : List ℕ}
    (hm : 1 ≤ m) (H : SqrtData (c : ℝ) c Θ w sc h η m f e e' G E ρ o ε lo U δ zc)
    (F : AlgebraMapLenLogEnvData algebraMapInProof c Θ sc h η m (Fintype.card (Λ × Fin (m + 1)) : ℝ) e e' G L.sum L.length) :
    SubfieldIdentityLogCeilData matrixInProof_11 w sc h η m f lo U zc ((Θ + 2) * Real.log 2 + 1) ((h * sc.T) ^ 3) (sc.T ^ 2)
    (sc.T ^ 2)⁻¹ ((e 0 : ℝ) - 1) (Θ + 2) (Θ ^ 3 * Real.sqrt (Fintype.card (Λ × Fin (m + 1)) : ℝ) / 4) := by
  have hLe_50 : (100 : ℝ) ≤ Θ := by have := F.leTransLe; norm_num at this; linarith
  have hOneStrictBound_2 : (1 : ℝ) ≤ Θ := by linarith
  have coefficientNormInProof : (1 : ℝ) ≤ sc.T := by linarith [sc.tEqLeSelfPowLe]
  have hT0Impl : (0 : ℝ) < sc.T := by linarith
  have hh1Impl : (1 : ℝ) ≤ h := by simpa using F.T_pow 0 (Nat.zero_le _)
  have hl2Impl : Real.log 2 < 1 := by have := Real.log_two_lt_d9; norm_num at this; linarith
  have hLogEqLogNonneg_6 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hz4Impl : (Θ + 2) * Real.log 2 + 1 ≤ 4 * Θ := by
    linarith only [mul_le_mul_of_nonneg_left hl2Impl.le (by linarith : (0 : ℝ) ≤ Θ + 2), hLe_50]
  have hM2 : (2 : ℝ) ≤ (Fintype.card (Λ × Fin (m + 1)) : ℝ) := F.hMBound_5
  have hPowEqPowLePowRight_4 : sc.T ^ (1 / 1000 : ℝ) ≤ sc.T := by
    simpa using Real.rpow_le_rpow_of_exponent_le coefficientNormInProof (by norm_num : (1 / 1000 : ℝ) ≤ 1)
  have hLogLePow_14 : (Fintype.card (Λ × Fin (m + 1)) : ℝ) ≤ sc.T := by
    have h1 : (Fintype.card (Λ × Fin (m + 1)) : ℝ) ≤ (Fintype.card (Λ × Fin (m + 1)) : ℝ) * (4 * Θ) :=
      le_mul_of_one_le_right (by linarith) (by linarith)
    linarith only [h1, F.hCardLePow, hPowEqPowLePowRight_4]
  have hOneLeSM : Real.sqrt (Fintype.card (Λ × Fin (m + 1)) : ℝ) ≤ (Fintype.card (Λ × Fin (m + 1)) : ℝ) := by
    have hsq : ∀ x : ℝ, 1 ≤ x → Real.sqrt x ≤ x := fun x hx =>
      (Real.sqrt_le_sqrt (by nlinarith only [hx] : x ≤ x ^ 2)).trans_eq (Real.sqrt_sq (by linarith))
    exact hsq _ (by linarith)
  have hT2Impl : sc.T ≤ sc.T ^ 2 := le_self_pow₀ coefficientNormInProof (by norm_num)
  have isLtInProof_6 : Θ ^ 3 * Real.sqrt (Fintype.card (Λ × Fin (m + 1)) : ℝ) ≤ sc.T ^ 2 := by
    calc Θ ^ 3 * Real.sqrt (Fintype.card (Λ × Fin (m + 1)) : ℝ)
        ≤ Θ ^ 3 * (Fintype.card (Λ × Fin (m + 1)) : ℝ) := mul_le_mul_of_nonneg_left hOneLeSM (by positivity)
      _ ≤ sc.T * sc.T := mul_le_mul (F.hPowBound_7 3 (by omega)) hLogLePow_14 (by positivity) (by positivity)
      _ = sc.T ^ 2 := by ring
  have hPowerSeriesBound : (Fintype.card (Λ × Fin (m + 1)) : ℝ) * ((Θ + 2) * Real.log 2 + 1) ≤ sc.T ^ (1 / 1000 : ℝ) :=
    (mul_le_mul_of_nonneg_left hz4Impl (by positivity)).trans F.hCardLePow
  have hPowEqCastNonneg := H.hLogBound_27 0 (Nat.zero_le _)
  rw [Real.log_pow] at hPowEqCastNonneg
  exact {
    hValuePos_2 := F.hValuePos_2
    hLoNonneg := H.hZcNonneg.trans H.addLeMul_4
    addLeMul_4 := H.addLeMul_4
    subfieldIdentity_2 := H.env.subfieldIdentity_2
    addLeLog := H.env.addLeLog.trans (inv_anti₀ (by positivity) (pow_le_pow_right₀ coefficientNormInProof (by omega)))
    logInProof_10 := H.logInProof_10
    subInProof := H.subInProof
    valuationLeOne_2 := H.valuationLeOne_2
    floor := by
      have : 0 ≤ (c : ℝ) * Real.log sc.T := mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg coefficientNormInProof)
      linarith only [hPowEqCastNonneg, this, hLogEqLogNonneg_6]
    ceil := by linarith
    hOneLeZ := by
      have : 0 ≤ (Θ + 2) * Real.log 2 := mul_nonneg (by linarith) hLogEqLogNonneg_6.le
      linarith
    mulLeDim := hPowerSeriesBound
    rat := coefficientNormLeMulOfOneLeLeft hh1Impl (by have := F.leTransLe; have := F.hPowBound_7 1 (by omega); simp at this; linarith)
      (F.T_pow 15 (by omega))
      ((pow_le_pow_right₀ (one_le_mul_of_one_le_of_one_le hh1Impl coefficientNormInProof) (by omega)).trans H.env.hPowBound)
    hLe_42 := by linarith only [isLtInProof_6, sq_nonneg sc.T]
    hCardBound_11 := by linarith only [hPowerSeriesBound, hPowEqPowLePowRight_4, hT2Impl]
    monotoneLe := H.monotoneLe }

theorem algebraMapMinSqrt_2 (algebraMapInProof matrixInProof_11 cS : ℕ) (c₁ : ℝ) (hc₁ : (4 * algebraMapInProof + 20 : ℝ) ≤ c₁) (c : ℕ)
    (hc : 10 ^ 6 * (algebraMapInProof + matrixInProof_11 + cS + ⌈c₁⌉₊ + 1) ≤ c) {Θ : ℝ} {w : PairMemDomUpperData} {sc : UltrafilterTendstoAtTopRepData} {h η : ℝ}
    {m : ℕ} {Λ : Type} [Fintype Λ] [DecidableEq Λ] [Nonempty Λ] {f : Λ → ℤ → ℕ} {e e' : ℕ → ℕ} {G : ℕ}
    {E ρ o ε lo U δ zc : ℝ} {L : List ℕ}
    (hm : 1 ≤ m) (H : SqrtData (c : ℝ) c Θ w sc h η m f e e' G E ρ o ε lo U δ zc)
    (hL : ∀ S ∈ L, 1 ≤ S ∧ S ≤ m) (hN : L.sum ≤ m * ∑ s ∈ Finset.range (m + 1), (e' s - e s))
    (F : AlgebraMapLenLogEnvData algebraMapInProof c Θ sc h η m (Fintype.card (Λ × Fin (m + 1)) : ℝ) e e' G L.sum L.length) :
    (LamEnvCardCeilData algebraMapInProof (Θ ^ 4) w sc h η m f (toNNRealAlgebraMap Θ) (minSqrtMin (matrixValuationSubring algebraMapInProof Θ)) (matrixValuationSubring algebraMapInProof Θ) (minSqrt sc G (matrixValuationSubring algebraMapInProof Θ))
    (sqrtLog_4 (minSqrt sc G (matrixValuationSubring algebraMapInProof Θ))) (algebraMapToNNReal h Θ) (generalTypeAdjoin algebraMapInProof h Θ) lo U zc ((Θ + 2) * Real.log 2 + 1) ((h * sc.T) ^ 3)
    (sc.T ^ 2) (sc.T ^ 2)⁻¹ ((e 0 : ℝ) - 1) (Θ + 2) (Θ ^ 3 * Real.sqrt (Fintype.card (Λ × Fin (m + 1)) : ℝ) / 4) (o + sc.T⁻¹ / 4)
    (Θ ^ (-c₁) / 4)) ∧
    (SubfieldIdentityLogCeilData matrixInProof_11 w sc h η m f lo U zc ((Θ + 2) * Real.log 2 + 1) ((h * sc.T) ^ 3) (sc.T ^ 2)
    (sc.T ^ 2)⁻¹ ((e 0 : ℝ) - 1) (Θ + 2) (Θ ^ 3 * Real.sqrt (Fintype.card (Λ × Fin (m + 1)) : ℝ) / 4)) :=
  ⟨algebraMapMinSqrt_3 algebraMapInProof matrixInProof_11 cS c₁ hc₁ c hc hm H F, matrixLog_12 algebraMapInProof matrixInProof_11 cS c₁ hc₁ c hc hm H F⟩

end ArtinLSeries.FilterExpCondition.NSideTheory_2
