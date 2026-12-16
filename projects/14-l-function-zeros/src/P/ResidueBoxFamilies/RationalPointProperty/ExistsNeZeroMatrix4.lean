module
public import P.ResidueBoxFamilies.RationalPointProperty.Matrix2
public import P.ResidueBoxFamilies.RationalPointProperty.ExistsNeZeroLog3
public import P.ResidueBoxFamilies.RationalPointProperty.ZModGtRestrict
public import P.ResidueBoxFamilies.OrderReduction.ElimBoundHRData
public import P.ResidueBoxFamilies.RationalPointProperty.LogBound

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace ArtinLSeries.Base.MPosBaseTheory

open ArtinLSeries.Base ZeroFreeHalfPlane ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction ArtinLSeries.FamilyOperations ArtinLSeries.Filter ArtinLSeries.CoefficientNets

namespace MPosCoeOfNatTheory

theorem oneLeLamIdentity {Θ κ m lamIdentity CsImpl : ℝ} (hΘ : 100 ≤ Θ) (hOneStrictBound_3 : 1 ≤ κ) (hLe_51 : κ ≤ Θ) (hm1 : 1 ≤ m)
    (hMBound_6 : m ≤ Θ) (hLamIdentityNonneg : 0 ≤ lamIdentity) (hGLeLamIdentity : lamIdentity ≤ Θ) (hValueNonneg_74 : 0 ≤ CsImpl) (hAddBound_35 : CsImpl + 2 ≤ Θ) :
    ∃ σ : ℝ, 1 ≤ σ ∧ σ ≤ Θ ^ 3 ∧
      κ * (m + 1) * (lamIdentity + (CsImpl + 2) * m + (CsImpl + 2) * Real.log (κ * m)) ≤ σ ^ 2 := by
  have hOneStrictBound_2 : (1 : ℝ) ≤ Θ := by linarith
  have hPowEqOneLePow_40 : (1 : ℝ) ≤ κ * m := one_le_mul_of_one_le_of_one_le hOneStrictBound_3 hm1
  have hLogEqLogNonneg_87 : 0 ≤ Real.log (κ * m) := Real.log_nonneg hPowEqOneLePow_40
  have hLogEqBy_123 : Real.log (κ * m) ≤ Θ ^ 2 := by
    have h1 := Real.log_le_sub_one_of_pos (by linarith : (0 : ℝ) < κ * m)
    have h2 : κ * m ≤ Θ * Θ := mul_le_mul hLe_51 hMBound_6 (by linarith) (by linarith)
    nlinarith
  have hLogEqAddNonneg : 0 ≤ lamIdentity + (CsImpl + 2) * m + (CsImpl + 2) * Real.log (κ * m) := by positivity
  have hinImpl : lamIdentity + (CsImpl + 2) * m + (CsImpl + 2) * Real.log (κ * m) ≤ 3 * Θ ^ 3 := by
    have h1 : (CsImpl + 2) * m ≤ Θ * Θ := mul_le_mul hAddBound_35 hMBound_6 (by linarith) (by linarith)
    have h2 : (CsImpl + 2) * Real.log (κ * m) ≤ Θ * Θ ^ 2 := mul_le_mul hAddBound_35 hLogEqBy_123 hLogEqLogNonneg_87 (by linarith)
    have h3 : Θ ≤ Θ ^ 3 := le_self_pow₀ hOneStrictBound_2 (by norm_num)
    have h4 : Θ ^ 2 ≤ Θ ^ 3 := pow_le_pow_right₀ hOneStrictBound_2 (by norm_num)
    have e1 : Θ * Θ = Θ ^ 2 := by ring
    have e2 : Θ * Θ ^ 2 = Θ ^ 3 := by ring
    linarith
  have hQ : κ * (m + 1) * (lamIdentity + (CsImpl + 2) * m + (CsImpl + 2) * Real.log (κ * m)) + 1 ≤ (Θ ^ 3) ^ 2 := by
    have h1 : κ * (m + 1) ≤ Θ * (2 * Θ) := mul_le_mul hLe_51 (by linarith) (by linarith) (by linarith)
    have h2 : κ * (m + 1) * (lamIdentity + (CsImpl + 2) * m + (CsImpl + 2) * Real.log (κ * m)) ≤
        Θ * (2 * Θ) * (3 * Θ ^ 3) := mul_le_mul h1 hinImpl hLogEqAddNonneg (by positivity)
    have h5 : (1 : ℝ) ≤ Θ ^ 5 := one_le_pow₀ hOneStrictBound_2
    have h6Impl := mul_le_mul_of_nonneg_right hΘ (by positivity : (0 : ℝ) ≤ Θ ^ 5)
    have e1 : Θ * (2 * Θ) * (3 * Θ ^ 3) = 6 * Θ ^ 5 := by ring
    have e2 : Θ * Θ ^ 5 = (Θ ^ 3) ^ 2 := by ring
    linarith
  have hAevalGtElim : 0 ≤ κ * (m + 1) * (lamIdentity + (CsImpl + 2) * m + (CsImpl + 2) * Real.log (κ * m)) := by positivity
  refine ⟨Real.sqrt (κ * (m + 1) * (lamIdentity + (CsImpl + 2) * m + (CsImpl + 2) * Real.log (κ * m)) + 1), ?_, ?_, ?_⟩
  · simpa using Real.sqrt_le_sqrt (by linarith : (1 : ℝ) ≤
      κ * (m + 1) * (lamIdentity + (CsImpl + 2) * m + (CsImpl + 2) * Real.log (κ * m)) + 1)
  · calc _ ≤ Real.sqrt ((Θ ^ 3) ^ 2) := Real.sqrt_le_sqrt hQ
      _ = Θ ^ 3 := Real.sqrt_sq (by positivity)
  · rw [Real.sq_sqrt (by linarith)]; linarith

theorem addBound_468 {m Λ e E : ℝ} (hm1 : 1 ≤ m) (hValueNonneg_23 : 0 ≤ Λ) (he : 0 ≤ e) (hE : 0 ≤ E) :
    (5 * m)⁻¹ * (Λ + 2 * (5 * m)) ≤ Λ + 2 ∧ (5 * m)⁻¹ * e ≤ e + E := by
  have hc1 : (5 * m)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
  have hcmImpl : (5 * m)⁻¹ * (5 * m) = 1 := inv_mul_cancel₀ (by positivity)
  have h1 := mul_le_mul_of_nonneg_right hc1 hValueNonneg_23
  have h2 := mul_le_mul_of_nonneg_right hc1 he
  have e1 : (5 * m)⁻¹ * (Λ + 2 * (5 * m)) = (5 * m)⁻¹ * Λ + 2 * ((5 * m)⁻¹ * (5 * m)) := by ring
  refine ⟨?_, ?_⟩
  · rw [e1, hcmImpl]; linarith
  · linarith

set_option maxHeartbeats 800000 in
theorem powLeLog_38 {T h Θ m σ R' D o : ℝ} (ω : TotalDegreeRegularCondition) (hT : 100 ≤ T) (hΘ : 100 ≤ Θ)
    (hPowLeT : Θ ^ 1300 ≤ T) (hPowLeH_3 : T ^ 1300 ≤ h) (logInProof_166 : Real.log (h * T) ≤ Θ)
    (hw : (h * T) ^ 1300 ≤ ω.Λ) (hm1 : 1 ≤ m) (hMBound_6 : m ≤ Θ) (hσ1 : 1 ≤ σ) (hPowBound_104 : σ ≤ Θ ^ 3)
    (hR1 : 1 ≤ R') (hRT : R' ≤ T ^ (1 / 2 : ℝ)) (hD0 : 0 ≤ D) (isHomogeneousTotalDegree_4 : D ≤ h * T) (ho : 0 ≤ o) :
    ElimBoundHRData ((h * T) ^ 9) (T ^ 2) T⁻¹ ∧ (5 * m)⁻¹ ≤ T ^ 2 ∧ 5 * m ≤ T ^ 2 ∧ R' ≤ T ^ 2 ∧ σ ≤ T ^ 2 ∧
    D ≤ (h * T) ^ 9 / 10 ^ 9 ∧
    R' + 20 * (5 * m) * σ * (1 + Real.log (σ / T⁻¹)) + 1 ≤ T ^ 2 ∧
    D + (T ^ 2) ^ 6 * Real.log ((h * T) ^ 9) ≤ (h * T) ^ 9 / 10 ^ 9 ∧
    R' + 20 * (5 * m) * σ * (1 + Real.log (σ / T⁻¹)) + 1 + T⁻¹ ≤ T ^ 2 ∧
    D + (T ^ 2) ^ 6 * Real.log ((h * T) ^ 9) + (T ^ 2) ^ 6 * Real.log ((h * T) ^ 9) ≤
      (h * T) ^ 9 / 10 ^ 9 ∧
    (5 * m)⁻¹ * (R' + 20 * (5 * m) * σ * (1 + Real.log (σ / T⁻¹)) + 1 + T⁻¹) + T⁻¹ ≤ R' + Θ ^ 5 ∧
    (5 * m)⁻¹ * (D + (T ^ 2) ^ 6 * Real.log ((h * T) ^ 9) + (T ^ 2) ^ 6 * Real.log ((h * T) ^ 9)) +
      (T ^ 2) ^ 6 * Real.log ((h * T) ^ 9) ≤ (5 * m)⁻¹ * D + T ^ 1300 ∧
    (5 * m)⁻¹ * (o + (2 * (5 * m) + 1) * T⁻¹ + 2 * T⁻¹) + T⁻¹ ≤ o + T ^ (-(49 / 50 : ℝ)) := by
  have coefficientNormInProof : (1 : ℝ) ≤ T := by linarith
  have hT0Impl : (0 : ℝ) < T := by linarith
  have hOneStrictBound_2 : (1 : ℝ) ≤ Θ := by linarith
  have hPowNonnegIdentity : ∀ k : ℕ, k ≤ 1300 → Θ ^ k ≤ T := fun k hk => (pow_le_pow_right₀ hOneStrictBound_2 hk).trans hPowLeT
  have hPowEqLeSelfPow_56 : T ≤ T ^ 1300 := le_self_pow₀ coefficientNormInProof (by norm_num)
  have intermediateFieldInProof_131 : T ≤ h := hPowEqLeSelfPow_56.trans hPowLeH_3
  have hh1Impl : (1 : ℝ) ≤ h := by linarith
  have listHeightLog : (0 : ℝ) < h := by linarith
  have hMulEqOneLeMulOfOneLeOfOneLe : (1 : ℝ) ≤ h * T := one_le_mul_of_one_le_of_one_le hh1Impl coefficientNormInProof
  have hMulEqLeMulOfOneLeLeft_6 : T ≤ h * T := le_mul_of_one_le_left hT0Impl.le hh1Impl
  have hLogBound_42 : Real.log T ≤ Θ := (Real.log_le_log hT0Impl hMulEqLeMulOfOneLeLeft_6).trans logInProof_166
  have hPowBound_3 : Θ ≤ T := by simpa using hPowNonnegIdentity 1 (by norm_num)
  have hPowEqLeTrans : Θ ^ 3 ≤ T := hPowNonnegIdentity 3 (by norm_num)
  have hPowEqPowLePowRight_13 : Θ ^ 6 ≤ T := hPowNonnegIdentity 6 (by norm_num)
  have hExpBound_10 : (10 : ℝ) ^ 10 ≤ T := by
    have : (100 : ℝ) ^ 5 ≤ Θ ^ 5 := pow_le_pow_left₀ (by norm_num) hΘ 5
    have h5 : Θ ^ 5 ≤ T := hPowNonnegIdentity 5 (by norm_num)
    norm_num at this ⊢; linarith
  have hTT : 100 * T ≤ T ^ 2 := by
    calc 100 * T ≤ T * T := mul_le_mul_of_nonneg_right hT hT0Impl.le
      _ = T ^ 2 := by ring
  have hInvPosIdentity : 0 < T⁻¹ := inv_pos.mpr hT0Impl
  have hMulInvCancelIdentity : T⁻¹ ≤ 1 := inv_le_one_of_one_le₀ coefficientNormInProof
  have cardInProof_130 : σ ≤ T := hPowBound_104.trans hPowEqLeTrans
  have hByIdentity_426 : R' ≤ T := by
    have := Real.rpow_le_rpow_of_exponent_le coefficientNormInProof (show (1 / 2 : ℝ) ≤ 1 by norm_num)
    rw [Real.rpow_one] at this; linarith
  have hAddLeFoldl : ElimBoundHRData ((h * T) ^ 9) (T ^ 2) T⁻¹ := by
    have h9Impl : h * T ≤ (h * T) ^ 9 := le_self_pow₀ hMulEqOneLeMulOfOneLeOfOneLe (by norm_num)
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · linarith
    · have := pow_le_pow_left₀ (by norm_num) hExpBound_10 2
      norm_num at this ⊢; linarith
    · have h1 : T ^ 2 ≤ (h * T) ^ 2 := pow_le_pow_left₀ hT0Impl.le hMulEqLeMulOfOneLeLeft_6 2
      have h2 : (h * T) ^ 2 ≤ (h * T) ^ 9 := pow_le_pow_right₀ hMulEqOneLeMulOfOneLeOfOneLe (by norm_num)
      linarith
    · have h1 : (T ^ 2) ^ 8 ≤ (T * T) ^ 9 := by
        have e1 : (T ^ 2) ^ 8 = T ^ 16 := by ring
        have e2 : (T * T) ^ 9 = T ^ 18 := by ring
        rw [e1, e2]; exact pow_le_pow_right₀ coefficientNormInProof (by norm_num)
      have h2 : (T * T) ^ 9 ≤ (h * T) ^ 9 :=
        pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_right intermediateFieldInProof_131 hT0Impl.le) 9
      linarith
    · rw [one_div]; exact inv_anti₀ hT0Impl (by linarith only [hTT, hT])
    · exact hMulInvCancelIdentity
    · refine ⟨ω, ?_⟩
      rw [← pow_mul]
      exact (pow_le_pow_right₀ hMulEqOneLeMulOfOneLeOfOneLe (by norm_num)).trans hw
  have hLogEqBy_144 : 0 ≤ Real.log (σ / T⁻¹) := by
    rw [div_inv_eq_mul]; exact Real.log_nonneg (one_le_mul_of_one_le_of_one_le hσ1 coefficientNormInProof)
  have hLogEqBy_157 : Real.log (σ / T⁻¹) ≤ 2 * Θ := by
    rw [div_inv_eq_mul]
    have h1 : Real.log (σ * T) ≤ Real.log (T * T) :=
      Real.log_le_log (by positivity) (mul_le_mul_of_nonneg_right cardInProof_130 hT0Impl.le)
    have h2 : Real.log (T * T) = 2 * Real.log T := by
      rw [Real.log_mul (by positivity) (by positivity)]; ring
    linarith only [h1, h2, hLogBound_42]
  have hP0 : 0 ≤ σ * (1 + Real.log (σ / T⁻¹)) := by positivity
  have hP : σ * (1 + Real.log (σ / T⁻¹)) ≤ Θ ^ 3 * (3 * Θ) :=
    mul_le_mul hPowBound_104 (by linarith) (by linarith) (by positivity)
  have hMStrictBound_2 : 5 * m * (σ * (1 + Real.log (σ / T⁻¹))) ≤ 5 * Θ * (Θ ^ 3 * (3 * Θ)) :=
    mul_le_mul (by linarith) hP hP0 (by positivity)
  have hPowEqBy_795 : 100 * Θ ^ 5 ≤ Θ ^ 6 := by
    have := mul_le_mul_of_nonneg_right hΘ (by positivity : (0 : ℝ) ≤ Θ ^ 5)
    have e : Θ * Θ ^ 5 = Θ ^ 6 := by ring
    linarith
  have hPowEqBy_671 : 100 * Θ ^ 4 ≤ Θ ^ 5 := by
    have := mul_le_mul_of_nonneg_right hΘ (by positivity : (0 : ℝ) ≤ Θ ^ 4)
    have e : Θ * Θ ^ 4 = Θ ^ 5 := by ring
    linarith
  have ePImpl : 5 * Θ * (Θ ^ 3 * (3 * Θ)) = 15 * Θ ^ 5 := by ring
  have hElimIdentity_11 : Θ ^ 3 * (3 * Θ) = 3 * Θ ^ 4 := by ring
  have eRImpl : R' + 20 * (5 * m) * σ * (1 + Real.log (σ / T⁻¹)) + 1 =
      R' + 20 * (5 * m * (σ * (1 + Real.log (σ / T⁻¹)))) + 1 := by ring
  have hr2Impl : R' + 20 * (5 * m) * σ * (1 + Real.log (σ / T⁻¹)) + 1 ≤ 5 * T := by
    rw [eRImpl]; linarith only [hByIdentity_426, hMStrictBound_2, ePImpl, hPowEqBy_795, hPowEqPowLePowRight_13, coefficientNormInProof]
  have hLogBound_44 : Real.log ((h * T) ^ 9) = 9 * Real.log (h * T) := by
    rw [Real.log_pow]; push_cast; ring
  have hLogEqLogNonneg_27 : 0 ≤ Real.log (h * T) := Real.log_nonneg hMulEqOneLeMulOfOneLeOfOneLe
  have hLogEqMulNonneg_3 : 0 ≤ (T ^ 2) ^ 6 * Real.log ((h * T) ^ 9) := by rw [hLogBound_44]; positivity
  have hPowBound_77 : (T ^ 2) ^ 6 * Real.log ((h * T) ^ 9) ≤ T ^ 13 := by
    rw [hLogBound_44]
    have e : (T ^ 2) ^ 6 = T ^ 12 := by ring
    rw [e]
    have hMulEqMulLeMulOfNonnegRight_23 : 9 * Θ ≤ Θ * Θ := mul_le_mul_of_nonneg_right (by linarith) (by linarith)
    have hTBound_3 : Θ ^ 2 ≤ T := hPowNonnegIdentity 2 (by norm_num)
    have intermediateFieldIndepConditionMap : Θ * Θ = Θ ^ 2 := by ring
    have h9Impl : 9 * Real.log (h * T) ≤ T := by linarith only [hMulEqMulLeMulOfNonnegRight_23, hTBound_3, intermediateFieldIndepConditionMap, logInProof_166]
    calc T ^ 12 * (9 * Real.log (h * T)) ≤ T ^ 12 * T := mul_le_mul_of_nonneg_left h9Impl (by positivity)
      _ = T ^ 13 := by ring
  have hPowEqBy_96 : h * T ^ 17 ≤ (h * T) ^ 9 := by
    have h8Impl : T ^ 8 ≤ h ^ 8 := pow_le_pow_left₀ hT0Impl.le intermediateFieldInProof_131 8
    have e1 : (h * T) ^ 9 = h * h ^ 8 * T ^ 9 := by ring
    have e2 : h * T ^ 17 = h * T ^ 8 * T ^ 9 := by ring
    rw [e1, e2]; gcongr
  have hPowEqPowBound_21 : 10 * (h * T ^ 16) ≤ (h * T) ^ 9 / 10 ^ 9 := by
    rw [le_div_iff₀ (by norm_num)]
    have e : h * T ^ 17 = (h * T ^ 16) * T := by ring
    have h0 : 0 ≤ h * T ^ 16 := by positivity
    nlinarith only [mul_le_mul_of_nonneg_left hExpBound_10 h0, hPowEqBy_96, e]
  have hPowEqPolynomial : ∀ k : ℕ, k ≤ 16 → T ^ k ≤ h * T ^ 16 := fun k hk =>
    (pow_le_pow_right₀ coefficientNormInProof hk).trans (le_mul_of_one_le_left (by positivity) hh1Impl)
  have hPowEqBy_526 : h * T ≤ h * T ^ 16 := by
    have h2 : T ≤ T ^ 16 := le_self_pow₀ coefficientNormInProof (by norm_num)
    exact mul_le_mul_of_nonneg_left h2 listHeightLog.le
  have hPowEqBy_139 : T ^ 13 ≤ h * T ^ 16 := hPowEqPolynomial 13 (by norm_num)
  have hPowEqBy_607 : 3 * T ^ 13 ≤ T ^ 1300 := by
    have h1 : 3 * T ^ 13 ≤ T ^ 14 := by
      have h3 := mul_le_mul_of_nonneg_left (by linarith : (3 : ℝ) ≤ T) (pow_pos hT0Impl 13).le
      have e : T ^ 14 = T ^ 13 * T := by ring
      linarith only [h3, e]
    exact h1.trans (pow_le_pow_right₀ coefficientNormInProof (by norm_num))
  have hPowIdentity_418 : (6 : ℝ) ^ 50 ≤ T :=
    (pow_le_pow_left₀ (by norm_num) (by linarith : (6 : ℝ) ≤ Θ) 50).trans (hPowNonnegIdentity 50 (by norm_num))
  have h6Impl : (6 : ℝ) ≤ T ^ (1 / 50 : ℝ) := by
    have e6 : ((6 : ℝ) ^ 50) ^ (1 / 50 : ℝ) = 6 := by
      rw [show (1 / 50 : ℝ) = ((50 : ℕ) : ℝ)⁻¹ by norm_num]
      exact Real.pow_rpow_inv_natCast (by norm_num) (by norm_num)
    rw [← e6]
    exact Real.rpow_le_rpow (by positivity) hPowIdentity_418 (by norm_num)
  have hTe : T ^ (-(49 / 50 : ℝ)) = T ^ (1 / 50 : ℝ) * T⁻¹ := by
    rw [← Real.rpow_neg_one, ← Real.rpow_add hT0Impl]; norm_num
  have hPowEqBy_222 : 6 * T⁻¹ ≤ T ^ (-(49 / 50 : ℝ)) := by
    rw [hTe]; exact mul_le_mul_of_nonneg_right h6Impl hInvPosIdentity.le
  have hc0 : (0 : ℝ) ≤ (5 * m)⁻¹ := by positivity
  have hc1 : (5 * m)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
  have hcmImpl : (5 * m)⁻¹ * (5 * m) = 1 := inv_mul_cancel₀ (by positivity)
  have hPowIdentity_779 : 0 ≤ h * T ^ 16 := by positivity
  have hPowEqPowPos_2 : (1 : ℝ) ≤ Θ ^ 4 := one_le_pow₀ hOneStrictBound_2
  refine ⟨hAddLeFoldl, hc1.trans (one_le_pow₀ coefficientNormInProof), by linarith only [hMBound_6, hPowBound_3, hTT, hT],
    by linarith only [hByIdentity_426, hTT, hT], by linarith only [cardInProof_130, hTT, hT],
    by linarith only [isHomogeneousTotalDegree_4, hPowEqBy_526, hPowEqPowBound_21, hPowIdentity_779], by linarith only [hr2Impl, hTT, hT],
    by linarith only [isHomogeneousTotalDegree_4, hPowEqBy_526, hPowBound_77, hPowEqBy_139, hPowEqPowBound_21, hPowIdentity_779], by linarith only [hr2Impl, hMulInvCancelIdentity, hTT, hT],
    by linarith only [isHomogeneousTotalDegree_4, hPowEqBy_526, hPowBound_77, hPowEqBy_139, hPowEqPowBound_21, hPowIdentity_779], ?_, ?_, ?_⟩
  · have h1 := mul_le_mul_of_nonneg_right hc1 (by linarith : (0 : ℝ) ≤ R')
    have h2 := mul_le_mul_of_nonneg_right hc1 (by positivity : (0 : ℝ) ≤ 1 + T⁻¹)
    have h4 : (5 * m)⁻¹ * (R' + 20 * (5 * m) * σ * (1 + Real.log (σ / T⁻¹)) + 1 + T⁻¹) =
        (5 * m)⁻¹ * R' + 20 * ((5 * m)⁻¹ * (5 * m) * (σ * (1 + Real.log (σ / T⁻¹)))) +
          (5 * m)⁻¹ * (1 + T⁻¹) := by ring
    rw [h4, hcmImpl, one_mul]
    linarith only [h1, h2, hP, hElimIdentity_11, hMulInvCancelIdentity, hPowEqBy_671, hPowEqPowPos_2]
  · have h1 := mul_le_mul_of_nonneg_right hc1 (add_nonneg hLogEqMulNonneg_3 hLogEqMulNonneg_3)
    have h4 : (5 * m)⁻¹ * (D + (T ^ 2) ^ 6 * Real.log ((h * T) ^ 9) + (T ^ 2) ^ 6 * Real.log ((h * T) ^ 9)) =
        (5 * m)⁻¹ * D + (5 * m)⁻¹ * ((T ^ 2) ^ 6 * Real.log ((h * T) ^ 9) +
          (T ^ 2) ^ 6 * Real.log ((h * T) ^ 9)) := by ring
    rw [h4]
    linarith only [h1, hPowBound_77, hPowEqBy_607]
  · have h1 := mul_le_mul_of_nonneg_right hc1 ho
    have h2 := mul_le_mul_of_nonneg_right hc1 hInvPosIdentity.le
    have h4 : (5 * m)⁻¹ * (o + (2 * (5 * m) + 1) * T⁻¹ + 2 * T⁻¹) =
        (5 * m)⁻¹ * o + 2 * ((5 * m)⁻¹ * (5 * m)) * T⁻¹ + 3 * ((5 * m)⁻¹ * T⁻¹) := by ring
    rw [h4, hcmImpl]
    linarith only [h1, h2, hPowEqBy_222]

end MPosCoeOfNatTheory

theorem existsNeZeroMatrix_8 (hH : ZeroFreeHalfPlane.NeZeroMeasurableConditionCondition) : ∃ naturalInProof_34 : ℕ, ∀ ce : ℕ, naturalInProof_34 ≤ ce → ∀ CsImpl cs : ℕ, ∃ C c : ℕ, ∀ (B x : ℝ) (w : ZeroFreeHalfPlane.PairMemDomUpperData) (sc : UltrafilterTendstoAtTopRepData)
    (h η ε Θ : ℝ) (m κ kl hMap N R : ℕ) [NeZero N], ∀ hS : InjectiveMulVecCondition ce C c B x sc h η ε Θ m κ kl hMap N R,
    ∀ 𝓔 : Finset (matrixInProof_2 κ m → ℤ), InjectiveMatrixCondition CsImpl 𝓔 N →
    ∀ (U δ e₁ S Λ e R' D o : ℝ),
      (N : ℝ) * (CsImpl : ℝ) ^ m * ((κ : ℝ) * m) ^ CsImpl * (h * sc.T) ^ c ≤ Real.exp (3 * sc.n * Real.log sc.Y) → sc.T ^ (1 / 1000 : ℝ) / 10 ≤ U → U ≤ 9 / 20 * sc.T ^ (1 / 1000 : ℝ) →
      S ≤ sc.T ^ (1 / 1000 : ℝ) → Real.log 𝓔.card + Fintype.card (matrixInProof_2 κ m) * Real.log N ≤ S →
      0 ≤ Λ → Λ ≤ sc.T ^ (1 / 100 : ℝ) → 0 ≤ D → D ≤ h * sc.T → 1 ≤ R' → R' ≤ sc.T ^ (1 / 2 : ℝ) →
      0 ≤ δ → 0 ≤ e₁ → 0 ≤ e → 0 ≤ o →
      (∀ (Q : ℕ) [NeZero Q], (∃ k : ℕ, Q = 2 ^ k) → (N : ℝ) * (CsImpl : ℝ) ^ m * ((κ : ℝ) * m) ^ CsImpl * (h * sc.T) ^ c ≤ Q → (3 * sc.n * Real.log sc.Y) ≤ Real.log Q → Real.log Q ≤ U →
        ∀ J : ∀ α : matrixInProof_2 κ m, w.AtTopMeasureCondition sc Q ((matrixInProof_128 η m α.2).of_applyInProof h η),
          Le (matrixZMod_14 𝓔 N Q) (FamImpl.smul (m : ℝ≥0) (FamImpl.productSubmodules fun α => (J α).toNeZeroSubmoduleZModDigitsData.toFamImpl)) (mulNotMemNonunits (w := w) 𝓔 N (toNNRealInProof_12 h) R)
            (δ * Real.sqrt (Fintype.card (matrixInProof_2 κ m)))) →
      (∀ (N₁ : ℕ) [NeZero N₁], (N₁ : ℝ) * (CsImpl : ℝ) ^ m * ((κ : ℝ) * m) ^ CsImpl * sc.T ^ cs ≤ N →
          ((CsImpl : ℝ) / ε) ^ m * sc.T ^ cs ≤ N₁ →
          ∀ ζ : ∀ α : matrixInProof_2 κ m, NeZeroFamZModCellData w sc N₁ (icoIndicator_3 hS.normLePow kl kl hMap α), (∀ α, ResidueFamilyEstimates.NeZeroSubmoduleZModData (ζ α)) →
          Le (zMod_15 (𝓔 := 𝓔) (N₁ := N₁)) (mulNotMemNonunits (w := w) 𝓔 N (toNNRealInProof_12 h) R) (FamImpl.smul (5 * m : ℝ≥0) (FamImpl.productSubmodules fun α => (ζ α).toFamImpl)) e₁) →
      distLeAdd (mulNotMemNonunits (w := w) 𝓔 N (toNNRealInProof_12 h) R) S Λ e → RationalPointInProof (mulNotMemNonunits (w := w) 𝓔 N (toNNRealInProof_12 h) R) R' D o →
      distLeAdd (famMatrix (w := w) 𝓔 N (toNNRealInProof_12 h) R) S (Λ + 2) (e + ResidueFamilyEstimates.oneInProof sc 9) ∧
        RationalPointInProof (famMatrix (w := w) 𝓔 N (toNNRealInProof_12 h) R) (R' + Θ ^ C) ((5 * m : ℝ)⁻¹ * D + sc.T ^ c) (o + sc.T ^ (-(49 / 50 : ℝ))) := by
  refine ⟨0, fun ce _ CsImpl cs => ⟨CsImpl + 20, 1300, ?_⟩⟩
  intro B x w sc h η ε Θ m κ kl hMap N R _ hS 𝓔 toNatInProof_18 U δ e₁ S Λ e R' D o _ _ _ _ hSc hValueNonneg_23 _ hD0 isHomogeneousTotalDegree_4 hR1 hRT _ _ he ho _ _
    hMod toSInProof
  have hC : ((CsImpl + 20 : ℕ) : ℝ) = (CsImpl : ℝ) + 20 := by push_cast; ring
  have realInProof_72 := hS.realInProof_20
  rw [hC] at realInProof_72
  have hOneStrictBound_2 : (1 : ℝ) ≤ Θ := by linarith [hS.leTransLe]
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hS.m_pos
  have hByIdentity_301 : 1 ≤ κ := by
    have hε := hS.ε_pos
    have hOneDivIdentity_3 : 1 ≤ ε⁻¹ := by rw [← one_div, le_div_iff₀ hε]; linarith [hS.cardDepLe]
    have h1 : (1 : ℝ) ≤ ε⁻¹ ^ 2 := one_le_pow₀ hOneDivIdentity_3
    have h2 : (1 : ℝ) ≤ κ := by rw [hS.hPowIdentity]; exact h1.trans (Nat.le_ceil _)
    exact_mod_cast h2
  have hOneStrictBound_3 : (1 : ℝ) ≤ κ := by exact_mod_cast hByIdentity_301
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne N)
  have hLamIdentityNonneg : 0 ≤ Real.log N := Real.log_nonneg hN1
  obtain ⟨σ, hσ1, hPowBound_104, algebraMapInProof_167⟩ := MPosCoeOfNatTheory.oneLeLamIdentity hS.leTransLe hOneStrictBound_3 hS.realInProof_13 hm1 hS.realInProof_9 hLamIdentityNonneg hS.expBound_3
    (Nat.cast_nonneg CsImpl) (by linarith)
  have hcard : Real.log (Fintype.card (CoeffEvalCondition 𝓔 N)) ≤ σ ^ 2 :=
    (FloorNonnegCardPiFinsetTheory.logBound_35 CsImpl 𝓔 N hS.m_pos hByIdentity_301 toNatInProof_18).trans algebraMapInProof_167
  obtain ⟨hAddLeFoldl, hc1, algebraMapInProof_148, hR2Impl, hPowEqLeSelfPow_27, hd1Impl, hr2Impl, hd2Impl, hr3Impl, hD3EqAdd, hCardLeR, hDD, hCoeOfNat⟩ :=
    MPosCoeOfNatTheory.powLeLog_38 sc.ω sc.tEqLeSelfPowLe hS.leTransLe hS.hPowBound_11 hS.isDedekindDomainNeIsIntegral.hPowLeH hS.hLogBound_11 hS.isDedekindDomainNeIsIntegral.hPowBound hm1 hS.realInProof_9 hσ1 hPowBound_104
      hR1 hRT hD0 isHomogeneousTotalDegree_4 ho
  have hPowEqPowLePowRight_142 : Θ ^ 5 ≤ Θ ^ (CsImpl + 20) := pow_le_pow_right₀ hOneStrictBound_2 (by omega)
  have hCardEqFinrank : Real.log (Fintype.card ↥𝓔) ≤ S := by
    rw [Fintype.card_coe]
    have : 0 ≤ (Fintype.card (matrixInProof_2 κ m) : ℝ) * Real.log N := mul_nonneg (Nat.cast_nonneg _) hLamIdentityNonneg
    linarith
  haveI : Nonempty ↥𝓔 := toNatInProof_18.1.to_subtype
  have hErrBound : 0 ≤ ResidueFamilyEstimates.oneInProof sc 9 := by unfold ResidueFamilyEstimates.oneInProof; exact Real.rpow_nonneg (by linarith [sc.tEqLeSelfPowLe]) _
  have hmodImpl := MPosCoeOfNatTheory.addBound_468 hm1 hValueNonneg_23 he hErrBound
  refine ⟨?_, ?_⟩
  ·
    unfold famMatrix
    refine hXValueNonneg (smulInProof ((5 * m : ℝ≥0)⁻¹) (pushInProof_5 (comapSubmodule_4 (FamilyOperations.uniqueApplySymmApply _)
      (hXDist (5 * m : ℝ≥0) Prod.fst hCardEqFinrank hMod)))) ?_ ?_
    · simpa only [NNReal.coe_inv, NNReal.coe_mul, NNReal.coe_natCast, NNReal.coe_ofNat] using hmodImpl.1
    · simpa only [NNReal.coe_inv, NNReal.coe_mul, NNReal.coe_natCast, NNReal.coe_ofNat] using hmodImpl.2
  ·
    unfold famMatrix
    refine rationalPoint (rationalPointSmul hAddLeFoldl ((5 * m : ℝ≥0)⁻¹) ?c1 ?addBound hD3EqAdd
      (rationalPointPush hAddLeFoldl ?r2 hd2Impl (rationalPointComapSubmodule (FamilyOperations.uniqueApplySymmApply _)
        (rationalPointLog hAddLeFoldl (5 * m : ℝ≥0) ?realInProof_37 Prod.fst hσ1 hPowEqLeSelfPow_27 ?hH hR2Impl hd1Impl toSInProof)))) ?R ?D ?O
    case hH =>
      intro X hX
      open ArithmeticProofFramework.ResidueGeometry.ExportDependsOnTheory in
      exact (logIdentityCardBoundLe hX.1 fun ω ω' h => by simp only [h]).trans ((IsUniformLocal.H hX).le.trans hcard)
    case c1 => simpa only [NNReal.coe_inv, NNReal.coe_mul, NNReal.coe_natCast, NNReal.coe_ofNat] using hc1
    case realInProof_37 => simpa only [NNReal.coe_mul, NNReal.coe_natCast, NNReal.coe_ofNat] using algebraMapInProof_148
    case r2 => simpa only [NNReal.coe_mul, NNReal.coe_natCast, NNReal.coe_ofNat] using hr2Impl
    case addBound => simpa only [NNReal.coe_mul, NNReal.coe_natCast, NNReal.coe_ofNat] using hr3Impl
    case R =>
      simp only [NNReal.coe_inv, NNReal.coe_mul, NNReal.coe_natCast, NNReal.coe_ofNat]
      exact hCardLeR.trans (add_le_add (le_refl R') hPowEqPowLePowRight_142)
    case D => simpa only [NNReal.coe_inv, NNReal.coe_mul, NNReal.coe_natCast, NNReal.coe_ofNat] using hDD
    case O => simpa only [NNReal.coe_inv, NNReal.coe_mul, NNReal.coe_natCast, NNReal.coe_ofNat] using hCoeOfNat

end ArtinLSeries.Base.MPosBaseTheory
