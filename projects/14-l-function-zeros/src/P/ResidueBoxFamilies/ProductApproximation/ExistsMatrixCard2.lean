module

public import P.ResidueBoxFamilies.ProductApproximation.PowBound
public import P.ResidueBoxFamilies.ProductApproximation.ULeLog
public import P.ResidueBoxFamilies.ProductApproximation.ExistsMatrixNeZero
public import P.ResidueBoxFamilies.ProductApproximation.LogLeM
public import P.ResidueBoxFamilies.ProductApproximation.HUSqrtNonneg

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace ArtinLSeries.CutOutInWeightImpl.SubringCondition_2

open ZeroFreeHalfPlane ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction ArtinLSeries.FamilyOperations ArtinLSeries.BoxShearEstimates

set_option maxHeartbeats 800000 in
theorem existsMatrixCard_4 (hH : NeZeroMeasurableConditionCondition) : ∃ naturalInProof_34 C₀ : ℕ, ∃ C : ℝ, 1 ≤ C ∧ ∀ ce : ℕ, naturalInProof_34 ≤ ce → ∃ c : ℕ, ∀ {B x carrierInProof_13 Θ : ℝ} {w : ZeroFreeHalfPlane.PairMemDomUpperData} {sc : UltrafilterTendstoAtTopRepData} {h η : ℝ}
    {σ : Type} [Fintype σ] [DecidableEq σ] [Nonempty σ]
    {P : σ → MatrixInProof} {m : ℕ} {f : σ → ℕ} {D R o ε : ℝ} (N : ℕ),
    1 ≤ x → MetricSpaceCountablePolynomialDep ce c C₀ B x carrierInProof_13 Θ sc h η (Fintype.card σ) →
    0 ≤ R → R ≤ Θ → 0 ≤ D → D ≤ h * Θ → 0 ≤ o → o ≤ sc.T ^ (-(1 / 2 : ℝ)) → m ≤ sc.n →
    (∀ α, (f α : ℝ) * Real.log 2 ≤ carrierInProof_13) → 0 ≤ ε → ε ≤ 1 → (∀ α, (P α).SubringLamCondition m 0 (FilterExpCondition.logInProof_3 η)) →
    (∀ α, 5 * sc.n ≤ f α) → Θ ^ 2 ≤ N → (N : ℝ) ≤ sc.T ^ (1 / 2000 : ℝ) → (100 * Real.log sc.T) ^ 2 ≤ sc.n →
    mvPolynomialInProof_2 w sc h η P (fun α => 2 ^ f α) D R o ε →
    Nonempty (mvPolynomialInProof_2 w sc h η (fun p : Fin N × σ => P p.2) (fun p : Fin N × σ => 2 ^ f p.2) (N * D + h)
      (sc.n * Real.sqrt (N * Fintype.card σ)) (Real.sqrt N * o + sc.T ^ (-(9 / 10 : ℝ))) (ε + η)) := by
  obtain ⟨cm, MvPolynomialIsHomogeneousCondition⟩ := BoxShearEstimates.existsMatrixNeZero
  obtain ⟨hScIdentity_24, C₁, addSubgroupLam, -, Hn⟩ := mvPolynomialNonneg_2 hH
  obtain ⟨hPowBound_159, C₂, HsImpl⟩ := uLeLog hH
  obtain ⟨hArtinLSeriesLog, rangeInProof_4⟩ := powBoundInProof_55 (cm + 200)
  refine ⟨max hScIdentity_24 (max hPowBound_159 hArtinLSeriesLog), max C₁ (max C₂ (cm + 200)), 1, le_rfl, fun ce hce => ?_⟩
  obtain ⟨c₁, realInProof_146⟩ := Hn ce (le_trans (le_max_left _ _) hce)
  obtain ⟨c₂, hLeTransLeMaxLeft⟩ := HsImpl ce (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hce)
  obtain ⟨c₃, hRangeLeTrans⟩ := rangeInProof_4 ce (le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hce)
  refine ⟨max (max c₁ c₂) (max c₃ (cm + 201)), ?_⟩
  intro B x carrierInProof_13 Θ w sc h η σ _ _ _ P m f D R o ε N hx hS hR0Impl hRBound_2 hD0 isHomogeneousTotalDegree_4 hONonneg_2 hOLePow hmn hf hε0 hSubMemPow hP hfnImpl hSqrtEqBy cardInProof_125
    hOneLeLog_2 s
  have hc1 : c₁ ≤ max (max c₁ c₂) (max c₃ (cm + 201)) := (le_max_left c₁ c₂).trans (le_max_left _ _)
  have hc2Impl : c₂ ≤ max (max c₁ c₂) (max c₃ (cm + 201)) := (le_max_right c₁ c₂).trans (le_max_left _ _)
  have hc3 : c₃ ≤ max (max c₁ c₂) (max c₃ (cm + 201)) := (le_max_left c₃ _).trans (le_max_right _ _)
  have hc4Impl : cm + 201 ≤ max (max c₁ c₂) (max c₃ (cm + 201)) := (le_max_right c₃ _).trans (le_max_right _ _)
  have hcomapImpl : C₁ ≤ max C₁ (max C₂ (cm + 200)) := le_max_left _ _
  have submoduleMatrix_8 : C₂ ≤ max C₁ (max C₂ (cm + 200)) := (le_max_left _ _).trans (le_max_right _ _)
  have hC3 : cm + 200 ≤ max C₁ (max C₂ (cm + 200)) := (le_max_right _ _).trans (le_max_right _ _)
  have hSn := MetricSpaceCountablePolynomialDep.mono hx hc1 hcomapImpl le_rfl hS
  have hSMembership_2 := MetricSpaceCountablePolynomialDep.mono hx hc2Impl submoduleMatrix_8 le_rfl hS
  have hSfLeMul := MetricSpaceCountablePolynomialDep.mono hx hc3 hC3 le_rfl hS
  obtain ⟨subfieldIdentity_2, he, -, -, -, env, rat, hErrBound, hPowBound_3, intermediateFieldInProof_131⟩ := hRangeLeTrans hx hSfLeMul
  have coefficientNormInProof : (1 : ℝ) ≤ sc.T := le_trans (by norm_num) sc.tEqLeSelfPowLe
  have hT0Impl : (0 : ℝ) < sc.T := by linarith
  have hL0Impl : 0 ≤ Real.log sc.T := Real.log_nonneg coefficientNormInProof
  have hLogEqEnv : Real.log sc.T ≤ carrierInProof_13 := env.logBound_22
  have hLe_50 : (100 : ℝ) ≤ Θ := hS.step.ge
  have hSqrt_7 : (100 : ℝ) ≤ carrierInProof_13 := hS.hLe_20
  have hEInProof_7 : carrierInProof_13 ≤ Θ := hS.hLe_14
  have hMBound_10 : (Fintype.card σ : ℝ) ≤ Θ := hS.step.names
  have hn2 : 2 ≤ sc.n := hS.step.hNBound
  have hOneStrictBound_2 : (1 : ℝ) ≤ Θ := by linarith
  have hPowEqPowLePowRight_4 : sc.T ^ (1 / 1000 : ℝ) ≤ sc.T := by
    simpa using Real.rpow_le_rpow_of_exponent_le coefficientNormInProof (show (1 / 1000 : ℝ) ≤ 1 by norm_num)
  have hPowEqRpowNonneg_4 : sc.T ^ (1 / 2000 : ℝ) ≤ sc.T := by
    simpa using Real.rpow_le_rpow_of_exponent_le coefficientNormInProof (show (1 / 2000 : ℝ) ≤ 1 by norm_num)
  have hV : Θ ^ (cm + 200) ≤ sc.T ^ (1 / 1000 : ℝ) :=
    hPowBound_3.trans (Real.rpow_le_rpow_of_exponent_le coefficientNormInProof (by norm_num))
  have hNormLeT_2 : Θ ^ (cm + 200) ≤ sc.T := hV.trans hPowEqPowLePowRight_4
  have hPowEqPowLePowRight_13 : Θ ^ 6 ≤ Θ ^ (cm + 200) := pow_le_pow_right₀ hOneStrictBound_2 (by omega)
  have hTBound_3 : Θ ^ 2 ≤ Θ ^ (cm + 200) := pow_le_pow_right₀ hOneStrictBound_2 (by omega)
  have hStarEqBy : 2 * Θ ≤ Θ ^ 2 := by
    have := mul_le_mul_of_nonneg_right (by linarith : (2 : ℝ) ≤ Θ) (by linarith : (0 : ℝ) ≤ Θ)
    linarith
  have h10Impl : (10 : ℝ) ^ 10 * Θ ≤ Θ ^ 6 := by
    have h5 : (100 : ℝ) ^ 5 ≤ Θ ^ 5 := pow_le_pow_left₀ (by norm_num) hLe_50 5
    have h6Impl := mul_le_mul_of_nonneg_right h5 (by linarith : (0 : ℝ) ≤ Θ)
    linarith
  have hbig : ((cm : ℝ) + 130) * Θ ≤ Θ ^ (cm + 200) := by
    have h1 : ((cm + 130 : ℕ) : ℝ) < (2 : ℝ) ^ (cm + 130) := by exact_mod_cast Nat.lt_two_pow_self
    have h2 : (2 : ℝ) ^ (cm + 130) ≤ Θ ^ (cm + 130) := pow_le_pow_left₀ (by norm_num) (by linarith) _
    have h3 : Θ ^ (cm + 130) * Θ ≤ Θ ^ (cm + 200) := by
      rw [← pow_succ]
      exact pow_le_pow_right₀ hOneStrictBound_2 (by omega)
    push_cast at h1
    have h4 := mul_le_mul_of_nonneg_right (h1.le.trans h2) (by linarith : (0 : ℝ) ≤ Θ)
    linarith
  have hV4 : 4 * Θ ^ (cm + 200) ≤ sc.T := by
    have h1 : Θ ^ (cm + 200 + 1) ≤ Θ ^ (max (max c₁ c₂) (max c₃ (cm + 201))) := pow_le_pow_right₀ hOneStrictBound_2 hc4Impl
    have h2 := hS.step.pow_le
    rw [pow_succ] at h1
    have h3 := mul_le_mul_of_nonneg_left (by linarith : (4 : ℝ) ≤ Θ) (by positivity : (0 : ℝ) ≤ Θ ^ (cm + 200))
    linarith
  have extInProof : ((cm : ℝ) + 100) * carrierInProof_13 + 30 * Real.log sc.T ≤ Θ ^ (cm + 200) := by
    have := mul_le_mul_of_nonneg_left hEInProof_7 (by positivity : (0 : ℝ) ≤ (cm : ℝ) + 130)
    linarith
  obtain ⟨sup, hzcImpl⟩ := hLeTransLeMaxLeft (w := w) (U := ((cm : ℝ) + 100) * carrierInProof_13 + 30 * Real.log sc.T) hx hSMembership_2 hmn (by linarith)
  have hlq : ∀ α, Real.log ((2 ^ f α : ℕ) : ℝ) = f α * Real.log 2 := fun α => by
    rw [Nat.cast_pow, Nat.cast_ofNat, Real.log_pow]
  have hZcLeLog_2 : ∀ α, 5 * (sc.n : ℝ) * Real.log 2 ≤ Real.log ((2 ^ f α : ℕ) : ℝ) := fun α => by
    rw [hlq]
    have : (5 * sc.n : ℝ) ≤ f α := by exact_mod_cast hfnImpl α
    exact mul_le_mul_of_nonneg_right this (Real.log_nonneg (by norm_num))
  have hqz : ∀ α, Real.log ((2 ^ f α : ℕ) : ℝ) ≤ carrierInProof_13 := fun α => by rw [hlq]; exact hf α
  have hPowEqInvAnti_3 : ∀ α, Real.log ((2 ^ f α : ℕ) : ℝ) ≤ Θ := fun α => (hqz α).trans hEInProof_7
  have hPowBound_104 : (Fintype.card σ : ℝ) * carrierInProof_13 ≤ Θ ^ 2 := by
    have := mul_le_mul hMBound_10 hEInProof_7 (by linarith) (by linarith)
    linarith
  have hAlgebraMapIdentity_11 : (Fintype.card σ : ℝ) * carrierInProof_13 ≤ sc.T ^ (1 / 1000 : ℝ) := hPowBound_104.trans (hTBound_3.trans hV)
  have hTT : sc.T ≤ sc.T ^ 2 := by
    have := mul_le_mul_of_nonneg_left coefficientNormInProof hT0Impl.le
    linarith
  have hk0Impl : (10 : ℝ) ^ 10 * Θ ≤ sc.T := h10Impl.trans (hPowEqPowLePowRight_13.trans hNormLeT_2)
  have listHeightLog : 0 < h := lt_of_lt_of_le (pow_pos hT0Impl _) intermediateFieldInProof_131
  have hDS : D ≤ h * sc.T ^ 2 / 10 ^ 10 := by
    rw [le_div_iff₀ (by positivity)]
    have := mul_le_mul_of_nonneg_left (hk0Impl.trans hTT) listHeightLog.le
    have := mul_le_mul_of_nonneg_right isHomogeneousTotalDegree_4 (by norm_num : (0 : ℝ) ≤ 10 ^ 10)
    linarith
  have hLogBound : (N : ℝ) ≤ sc.T := cardInProof_125.trans hPowEqRpowNonneg_4
  have hPowEqBy_270 : N * D ≤ h * sc.T ^ 2 / 10 ^ 10 := by
    rw [le_div_iff₀ (by positivity)]
    have h1 := mul_le_mul hLogBound isHomogeneousTotalDegree_4 hD0 hT0Impl.le
    have h2 := mul_le_mul_of_nonneg_left hk0Impl (mul_nonneg hT0Impl.le listHeightLog.le)
    have h3 := mul_le_mul_of_nonneg_right h1 (by norm_num : (0 : ℝ) ≤ 10 ^ 10)
    linarith
  have hN1 : (1 : ℝ) ≤ N := by linarith
  have hcmImpl : 0 ≤ (cm : ℝ) * carrierInProof_13 := by positivity
  have hMulLeMulOfNonnegLeftIdentity_40 := mul_le_mul_of_nonneg_left hLogEqEnv (Nat.cast_nonneg cm : (0 : ℝ) ≤ cm)
  have logInProof_151 : (sc.n : ℝ) * Real.log sc.Y ≤ carrierInProof_13 := hS.oneLeMulOfOneLeOfOneLe
  have hPowEqPowLePowLeft_30 : R ^ 2 ≤ N := (pow_le_pow_left₀ hR0Impl hRBound_2 2).trans hSqrtEqBy
  have hσ1 : (1 : ℝ) ≤ Fintype.card σ := by exact_mod_cast Fintype.card_pos
  have hb1 : 1 ≤ Real.sqrt (Fintype.card σ) := Real.one_le_sqrt.mpr hσ1
  have onePoint_30 : 1 ≤ (Real.sqrt sc.n + ε + 1) * Real.sqrt (Fintype.card σ) + o := by
    have := one_le_mul_of_one_le_of_one_le (by linarith [Real.sqrt_nonneg (sc.n : ℝ)] :
      (1 : ℝ) ≤ Real.sqrt sc.n + ε + 1) hb1
    linarith
  have sqrtLog_7 := realInProof_146 (q := fun α => 2 ^ f α) hx hSn hmn hP hPowEqInvAnti_3 hONonneg_2 hOLePow hε0 s
  have heImpl : sc.e ≤ (sc.T ^ cm)⁻¹ := he.trans (inv_anti₀ (by positivity) (pow_le_pow_right₀ coefficientNormInProof (by omega)))
  obtain ⟨s', -, -⟩ := MvPolynomialIsHomogeneousCondition (w := w) (sc := sc) (h := h) (η := η) (m := m) (k₀ := 0) (k₁ := FilterExpCondition.logInProof_3 η)
    (lo := 3 * sc.n * Real.log sc.Y) (U := ((cm : ℝ) + 100) * carrierInProof_13) (zc := 5 * sc.n * Real.log 2) (z := carrierInProof_13)
    (σ := σ) (P := P) (q := fun α => 2 ^ f α) (D := D) (R := R) (o := o) (ε := ε) (S := h * sc.T ^ 2)
    (S₁ := sc.T) (realInProof_39 := sc.T⁻¹) N (ν := (Real.sqrt sc.n + ε + 1) * Real.sqrt (Fintype.card σ)) subfieldIdentity_2 heImpl sup hP hZcLeLog_2
    hqz (by linarith) hAlgebraMapIdentity_11 rat (by linarith) (hAlgebraMapIdentity_11.trans hPowEqPowLePowRight_4) hDS
    (fun α => by have := hqz α; linarith) (by linarith) hzcImpl (by linarith) (by exact_mod_cast hN1) hLogBound
    hPowEqBy_270 hPowEqPowLePowLeft_30 onePoint_30 (by exact_mod_cast hσ1) s sqrtLog_7
  have hLogBound_40 : Real.log (h * sc.T ^ 2) ≤ 2 * Θ := by
    rw [show h * sc.T ^ 2 = (h * sc.T) * sc.T by ring, Real.log_mul (by positivity) hT0Impl.ne']
    linarith [hS.hT]
  have hD' : N * D + sc.T ^ 5 * Real.log (h * sc.T ^ 2) ≤ N * D + h := by
    have h6Impl : sc.T ^ 6 ≤ sc.T ^ (cm + 200) := pow_le_pow_right₀ coefficientNormInProof (by omega)
    have h7 : sc.T ^ 5 * Real.log (h * sc.T ^ 2) ≤ sc.T ^ 5 * sc.T :=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    have h8Impl : sc.T ^ 5 * sc.T = sc.T ^ 6 := by ring
    linarith
  have hRpowLeOneOfOneLeOfNonposIdentity_3 : o ≤ 1 := hOLePow.trans (Real.rpow_le_one_of_one_le_of_nonpos coefficientNormInProof (by norm_num))
  have hR' : 10 * Real.sqrt N * ((Real.sqrt sc.n + ε + 1) * Real.sqrt (Fintype.card σ) + o + 1) *
      Real.log sc.T ≤ sc.n * Real.sqrt (N * Fintype.card σ) := by
    rw [Real.sqrt_mul (Nat.cast_nonneg N)]
    have hSqrt_18 : (2 : ℝ) ≤ sc.n := by exact_mod_cast hn2
    have ha2Impl : Real.sqrt sc.n ^ 2 = sc.n := Real.sq_sqrt (by positivity)
    have ha0 : 0 ≤ Real.sqrt sc.n := Real.sqrt_nonneg _
    have ha1Impl : 1 ≤ Real.sqrt sc.n := Real.one_le_sqrt.mpr (by linarith)
    have hALeL : 100 * Real.log sc.T ≤ Real.sqrt sc.n := (le_abs_self _).trans (Real.abs_le_sqrt hOneLeLog_2)
    have hb0Impl : 0 ≤ Real.sqrt (Fintype.card σ) := Real.sqrt_nonneg _
    have inlInr : 0 ≤ Real.sqrt N := Real.sqrt_nonneg _
    have hExpEqBy_3 := mul_le_mul_of_nonneg_right hSubMemPow hb0Impl
    have zMod_272 : (Real.sqrt sc.n + ε + 1) * Real.sqrt (Fintype.card σ) + o + 1 ≤
        (Real.sqrt sc.n + 4) * Real.sqrt (Fintype.card σ) := by linarith
    have hk1Impl := mul_le_mul_of_nonneg_left hALeL ha0
    have hk2Impl := mul_le_mul_of_nonneg_left ha1Impl ha0
    have hkeyImpl : 10 * (Real.sqrt sc.n + 4) * Real.log sc.T ≤ sc.n := by linarith
    have h1 := mul_le_mul_of_nonneg_right zMod_272 hL0Impl
    have h2 := mul_le_mul_of_nonneg_left hkeyImpl hb0Impl
    have h3 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h1 (by norm_num : (0 : ℝ) ≤ 10)) inlInr
    have h4 := mul_le_mul_of_nonneg_left h2 inlInr
    linarith
  have ho' : Real.sqrt N * o + 1 / sc.T ≤ Real.sqrt N * o + sc.T ^ (-(9 / 10 : ℝ)) := by
    have : 1 / sc.T ≤ sc.T ^ (-(9 / 10 : ℝ)) := by
      rw [one_div, ← Real.rpow_neg_one]
      exact Real.rpow_le_rpow_of_exponent_le coefficientNormInProof (by norm_num)
    linarith
  have hε' : ε + BoxShearEstimates.o₁ sc ≤ ε + η := by
    have hMulLeMulOfNonnegLeftIdentity_5 : ResidueFamilyEstimates.oneInProof sc 5 ≤ ResidueFamilyEstimates.oneInProof sc 9 := by
      unfold ResidueFamilyEstimates.oneInProof
      exact Real.rpow_le_rpow_of_exponent_le coefficientNormInProof (by norm_num)
    have h0 : 0 ≤ ResidueFamilyEstimates.oneInProof sc 9 := by unfold ResidueFamilyEstimates.oneInProof; positivity
    have h1 : (1 : ℝ) ≤ Θ ^ (cm + 200) := one_le_pow₀ hOneStrictBound_2
    have h2 := mul_le_mul_of_nonneg_right h1 h0
    unfold BoxShearEstimates.o₁
    linarith
  obtain ⟨s'', -⟩ := mvPolynomialInProof_2.mono hD' hR' ho' hε' s'
  exact ⟨s''⟩

end ArtinLSeries.CutOutInWeightImpl.SubringCondition_2
