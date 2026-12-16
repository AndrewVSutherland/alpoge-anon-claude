module

public import P.ResidueBoxFamilies.RampProfiles.NeZeroMatrixSubringBoxData
public import P.ResidueBoxFamilies.RampProfiles.ThinNEq
public import P.ResidueBoxFamilies.RampProfiles.AddBoundThinThinData
public import P.ResidueBoxFamilies.RampProfiles.Quantitative
public import P.ResidueBoxFamilies.RampProfiles.ArtinLSeriesCondition
public import P.ResidueBoxFamilies.RampProfiles.ArtinLSeriesCondition2
public import P.ResidueBoxFamilies.RampProfiles.PowBound
public import P.ResidueBoxFamilies.RampProfiles.LogLeSqrt2
public import P.ResidueBoxFamilies.RampProfiles.LogLeOfApply
public import P.ResidueBoxFamilies.ResidueFamilyEstimates.ExistsOneDivInvAnti
public import P.ResidueBoxFamilies.ResidueFamilyEstimates.CoefficientNormLeTrans
public import P.RationalPointApproximation.FamilyOperations.PointsHy
public import P.ResidueBoxFamilies.FamilyClosenessBounds.ProductSubmodules
public import P.ResidueBoxProfiles.RationalPointProperty.Chart
public import P.ResidueBoxFamilies.FamilyClosenessBounds.UnivCard
public import P.GaloisPrimeEstimates.WitnessContexts.LogBound
public import P.ResidueBoxFamilies.RampProfiles.ExpBound

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace ArtinLSeries.RampProfiles.PowLeRpowNegOneTheory

open ZeroFreeHalfPlane ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction ArtinLSeries.FamilyOperations ArtinLSeries.BoxShearEstimates ArtinLSeries.FilterExpCondition ArtinLSeries.CoefficientNets.YTsubAddCancelOfLeTheory

open Classical

set_option maxHeartbeats 800000 in
theorem logLePow_78 (hH : NeZeroMeasurableConditionCondition) (hT : ArtinLSeries.CoefficientNets.ArtinLSeriesCondition) : ∃ naturalInProof_34 : ℕ, ∀ ce : ℕ, naturalInProof_34 ≤ ce → ∃ C₀ : ℝ, ∀ C : ℝ, C₀ ≤ C →
    ∀ A : ℝ, ∃ c₀ : ℕ, ∀ c : ℕ, c₀ ≤ c →
    ∀ (Θ B x : ℝ) (w : PairMemDomUpperData) (sc : UltrafilterTendstoAtTopRepData) (h η : ℝ) (m r : ℕ) (σ₀ : Type) [Fintype σ₀] [DecidableEq σ₀]
      (g : σ₀ → ℤ → ℕ) (q q' : ℕ) [NeZero q] [NeZero q'] (unpairPair : ℕ) (D R o ε U δ : ℝ),
    RpowLeRpowOfExponentLeRpowOneTheory.AddBoundThinThinData ce c B x sc h → PowLeNamesEtaBoxData c Θ sc h η (Fintype.card (σ₀ × Fin (r + 1))) → 1 ≤ r → r ≤ m →
    (m : ℝ) ≤ sc.n → ExpCondition_2 η m g → 0 < η → η ≤ 1 / 10000 → (q' : ℝ) * 3 ^ r * (r + 1) * sc.T ^ 10 ≤ q → Real.log q ≤ Θ →
    sc.Y ^ (3 * sc.n) * (h * sc.T) ^ c ≤ q' →
    C * r ^ 2 * (R + Real.sqrt (Fintype.card (σ₀ × Fin (r + 1)) * Real.log q) * Real.log sc.T) * (2 / 5 * h) ≤ unpairPair →
    (unpairPair : ℝ) ≤ 2 / 5 * h * Θ ^ C →
    0 ≤ ε → ε ≤ 1 → 0 ≤ D → D ≤ h * sc.T → 1 ≤ R → Nonempty σ₀ → 0 ≤ o → o ≤ sc.T ^ (-(6 / 10 : ℝ)) → 0 ≤ δ → sc.T ^ (1 / 1000 : ℝ) / 10 ≤ U → U ≤ sc.T ^ (1 / 1000 : ℝ) / 2 →
    ∀ S : NeZeroMvPolynomialMatrixBoxData w sc h η σ₀ g q D R o ε (3 * sc.n * Real.log sc.Y) U δ,
      ∃ ζ : ∀ α : σ₀ × Fin (r + 1), NeZeroFamZModCellData w sc q' ((matrixInProof_103 r (g α.1) α.2).of_applyInProof h η),
        (∀ α, ResidueFamilyEstimates.NeZeroSubmoduleZModData (ζ α)) ∧
        CondSuccCondition (famBox_10 r S.st.y q' (Real.toNNReal (2 / 5 * h)) unpairPair) (FamImpl.productSubmodules fun α => (ζ α).toFamImpl)
          ((C * ε + C * r ^ 2 * o + Θ ^ (-A)) * Real.sqrt (Fintype.card (σ₀ × Fin (r + 1)))) := by
  obtain ⟨hPowBound_171, hI⟩ := PowLeHqTheory.powBoundInProof_374 hH hT
  obtain ⟨hSubringConditionPowBound, hF⟩ := PowLeNamesTheory.CeilNonnegThinTheory.logLeOfApply hH
  obtain ⟨C₄, hValueNonneg_45, hK⟩ := PowLeRpowNatCastTheory.logLeSqrt_2
  refine ⟨max (max hPowBound_171 hSubringConditionPowBound) 20, fun ce hce => ?_⟩
  have hLeTransIdentity_26 : 20 ≤ ce := by omega
  obtain ⟨cF, hF⟩ := hF ce (by omega)
  refine ⟨2 * C₄, fun C hC A => ?_⟩
  obtain ⟨spanBoundSubmodule, hI⟩ := hI ce (by omega) (A + 1)
  obtain ⟨toXInProof, hK⟩ := hK C (by linarith) ce
  refine ⟨max (max spanBoundSubmodule cF) (max toXInProof (⌈C⌉₊ + ⌈2 * |A|⌉₊ + 6000)), fun c hc => ?_⟩
  have hCIdentity_3 : spanBoundSubmodule ≤ c := by omega
  have hcF : cF ≤ c := by omega
  have hcKImpl : toXInProof ≤ c := by omega
  have hCBound_2 : ⌈C⌉₊ + ⌈2 * |A|⌉₊ + 6000 ≤ c := by omega
  intro Θ B x w sc h η m r σ₀ _ _ g q q' _ _ unpairPair D R o ε U δ hS hSt hr1 hrm hmn integralNormalizationInProof hValueNonneg_21 hOneBound_22 hqqImpl hlq hq'
    sqrtInProof_23 unpairPair_7 hε0 hSubMemPow hD0 hD1 hR1 hNeInProof hONonneg_2 hPrimrecSuccIdentity hδ extInProof hU2Impl S
  have hCc : C ≤ c := by
    have h1 : C ≤ ⌈C⌉₊ := Nat.le_ceil C
    have h2 : ((⌈C⌉₊ : ℕ) : ℝ) ≤ c := by exact_mod_cast (show ⌈C⌉₊ ≤ c by omega)
    linarith
  have hasCompactSupportInProof_5 : 2 * A + 2 ≤ c := by
    have h1 : 2 * |A| ≤ ⌈2 * |A|⌉₊ := Nat.le_ceil _
    have h2 : ((⌈2 * |A|⌉₊ : ℕ) : ℝ) + 6000 ≤ c := by
      exact_mod_cast (show ⌈2 * |A|⌉₊ + 6000 ≤ c by omega)
    have h3 : A ≤ |A| := le_abs_self A
    linarith
  have hTBound_2 : (100 : ℝ) ≤ sc.T := sc.tEqLeSelfPowLe
  have hT0Impl : 0 < sc.T := by linarith
  have coefficientNormInProof : 1 ≤ sc.T := by linarith
  have hLe_50 : (100 : ℝ) ≤ Θ := hSt.ge
  have hFrameIdentity_4 : 0 < Θ := by linarith
  have hOneStrictBound_2 : 1 ≤ Θ := by linarith
  have hPowBound_3 : ∀ y : ℝ, y ≤ c → Θ ^ y ≤ sc.T := fun y hy =>
    (Real.rpow_le_rpow_of_exponent_le hOneStrictBound_2 hy).trans (by rw [Real.rpow_natCast]; exact hSt.pow_le)
  have hS2 : Θ ^ (3 : ℕ) ≤ sc.T ^ (1 / 2000 : ℝ) := by
    have h1 : Θ ^ ((c : ℝ) * (1 / 2000)) ≤ sc.T ^ (1 / 2000 : ℝ) := by
      rw [Real.rpow_mul hFrameIdentity_4.le, Real.rpow_natCast]
      exact Real.rpow_le_rpow (by positivity) hSt.pow_le (by norm_num)
    have h2 : (6000 : ℝ) ≤ c := by exact_mod_cast (show 6000 ≤ c by omega)
    calc Θ ^ (3 : ℕ) = Θ ^ (3 : ℝ) := by rw [← Real.rpow_natCast]; norm_num
      _ ≤ Θ ^ ((c : ℝ) * (1 / 2000)) := Real.rpow_le_rpow_of_exponent_le hOneStrictBound_2 (by linarith)
      _ ≤ _ := h1
  have hL : sc.T ^ (1 / 1000 : ℝ) = (sc.T ^ (1 / 2000 : ℝ)) ^ 2 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hT0Impl.le]
    norm_num
  generalize frameInProof_107 : sc.T ^ (1 / 2000 : ℝ) = S2Impl at hS2 hL
  have hPowEqLeTrans : (10 : ℝ) ^ 6 ≤ Θ ^ 3 := by
    calc (10 : ℝ) ^ 6 = 100 ^ 3 := by norm_num
      _ ≤ Θ ^ 3 := pow_le_pow_left₀ (by norm_num) hLe_50 3
  have hPowIdentity_456 : (10 : ℝ) ^ 6 ≤ S2Impl := hPowEqLeTrans.trans hS2
  have hLeSelfPowIdentity_18 : Θ ≤ S2Impl := (le_self_pow₀ hOneStrictBound_2 (by norm_num)).trans hS2
  have hPowEqBy_242 : (10 : ℝ) ^ 6 * S2Impl ≤ S2Impl ^ 2 := by
    rw [sq]
    exact mul_le_mul_of_nonneg_right hPowIdentity_456 (by linarith)
  have rootsInProof_5 : 2 * Θ ≤ sc.T ^ (1 / 1000 : ℝ) := by
    rw [hL]
    linarith
  have hLogBound_47 : sc.T ^ (1 / 1000 : ℝ) ≤ sc.T := by
    calc sc.T ^ (1 / 1000 : ℝ) ≤ sc.T ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le coefficientNormInProof (by norm_num)
      _ = sc.T := Real.rpow_one _
  have hSingleIdentity_4 : Θ ≤ sc.T ^ (1 / 1000 : ℝ) := by linarith
  have hByIdentity : ResidueFamilyEstimates.TendstoNhdsCondition sc := by
    refine ⟨?_, ?_, ?_⟩
    · calc (10 : ℝ) ^ 5000 = 100 ^ 2500 := by rw [show (100 : ℝ) = 10 ^ 2 by norm_num, ← pow_mul]
        _ ≤ 100 ^ c := pow_le_pow_right₀ (by norm_num) (by omega)
        _ ≤ Θ ^ c := pow_le_pow_left₀ (by norm_num) hLe_50 c
        _ ≤ sc.T := hSt.pow_le
    · linarith [hSt.oneLeMulOfOneLeOfOneLe]
    · rw [hS.fderivEqElim, Real.rpow_neg hT0Impl.le, show (20 : ℝ) = ((20 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
      exact inv_anti₀ (by positivity) (pow_le_pow_right₀ coefficientNormInProof hLeTransIdentity_26)

  have hPowEqPowLePowRight_61 : sc.T ^ 2 ≤ sc.T ^ c := pow_le_pow_right₀ coefficientNormInProof (by omega)
  have listHeightLog : 0 < h := lt_of_lt_of_le (by positivity) (hPowEqPowLePowRight_61.trans hS.hPowLeH)
  have hT2Impl : 100 * sc.T ≤ sc.T ^ 2 := by rw [sq]; exact mul_le_mul_of_nonneg_right hTBound_2 hT0Impl.le
  have intermediateFieldInProof_131 : 100 * sc.T ≤ h := by linarith [hS.hPowLeH]
  have hϖ : ((Real.toNNReal (2 / 5 * h) : ℝ≥0) : ℝ) = 2 / 5 * h := Real.coe_toNNReal _ (by positivity)
  have hNNRealIdentity_2 : 0 < Real.toNNReal (2 / 5 * h) := Real.toNNReal_pos.mpr (by positivity)
  have hMulEqOneLeMulOfOneLeOfOneLe : 1 ≤ h * sc.T := one_le_mul_of_one_le_of_one_le (by linarith) coefficientNormInProof
  have hOneLeLo : 1 ≤ sc.lo := le_trans (one_le_pow₀ hMulEqOneLeMulOfOneLeOfOneLe) hS.mulBoundInProof_2
  have hHahnSeriesIdentity : 1 ≤ sc.Y := hOneLeLo.trans sc.logLe_2
  have hOneLeIffNeZeroIdentity_2 : sc.Y ^ sc.n * (h * sc.T) ^ c ≤ q' :=
    le_trans (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hHahnSeriesIdentity (by omega)) (by positivity)) hq'
  have hPosOfNeZeroIdentity_2 : (1 : ℝ) ≤ q' := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne q')
  have hCastPosIdentity : (1 : ℝ) ≤ q := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne q)
  have realInProof_54 : (q' : ℝ) ≤ q := by
    have h1 : (1 : ℝ) ≤ 3 ^ r * (r + 1) * sc.T ^ 10 := by
      have h3 : (1 : ℝ) ≤ 3 ^ r := one_le_pow₀ (by norm_num)
      have h4 : (1 : ℝ) ≤ (r : ℝ) + 1 := by linarith [(Nat.cast_nonneg r : (0 : ℝ) ≤ r)]
      exact one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le h3 h4) (one_le_pow₀ coefficientNormInProof)
    calc (q' : ℝ) = q' * 1 := by ring
      _ ≤ q' * (3 ^ r * (r + 1) * sc.T ^ 10) := mul_le_mul_of_nonneg_left h1 (by linarith)
      _ = q' * 3 ^ r * (r + 1) * sc.T ^ 10 := by ring
      _ ≤ q := hqqImpl
  have hLogEqLogLeLog_54 : Real.log q' ≤ Real.log q := Real.log_le_log (by linarith) realInProof_54
  have hLogIdentity_272 : Real.log q ≤ sc.T ^ (1 / 1000 : ℝ) := hlq.trans hSingleIdentity_4
  have hLogIdentity_333 : Real.log q' ≤ sc.T ^ (1 / 1000 : ℝ) := hLogEqLogLeLog_54.trans hLogIdentity_272
  have hLogIdentity_213 : Real.log q + Real.log q' ≤ sc.T ^ (1 / 1000 : ℝ) := by linarith
  have hLogEqBy_112 : Real.log q ≤ sc.T := hLogIdentity_272.trans hLogBound_47
  have hLogIdentity_186 : Real.log q' ≤ sc.T := hLogIdentity_333.trans hLogBound_47
  obtain ⟨Q, hQEqAdd⟩ : ∃ Q : ℕ, Q = q * ⌈sc.T⌉₊ ^ 10 := ⟨_, rfl⟩
  have hCeilPosIdentity_2 : 0 < ⌈sc.T⌉₊ := Nat.ceil_pos.mpr hT0Impl
  haveI : NeZero Q := ⟨by rw [hQEqAdd]; exact mul_ne_zero (NeZero.ne q) (pow_ne_zero _ hCeilPosIdentity_2.ne')⟩
  have hc0 : (0 : ℝ) < ⌈sc.T⌉₊ := by exact_mod_cast hCeilPosIdentity_2
  have hPowIdentity_643 : (Q : ℝ) = q * (⌈sc.T⌉₊ : ℝ) ^ 10 := by rw [hQEqAdd]; push_cast; ring
  have hLeCeilIdentity_7 : sc.T ≤ (⌈sc.T⌉₊ : ℝ) := Nat.le_ceil _
  have hGamIdentity_7 : (⌈sc.T⌉₊ : ℝ) ≤ 2 * sc.T := by
    have := Nat.ceil_lt_add_one hT0Impl.le
    linarith
  have hQ : (q : ℝ) * sc.T ^ 10 ≤ Q := by
    rw [hPowIdentity_643]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hT0Impl.le hLeCeilIdentity_7 10) (by linarith)
  have realInProof_98 : (q' : ℝ) ≤ Q := by
    have : (q : ℝ) ≤ q * sc.T ^ 10 := le_mul_of_one_le_right (by linarith) (one_le_pow₀ coefficientNormInProof)
    linarith
  have hPowEqLeTrans_25 : 2 * sc.T ≤ sc.T ^ 2 := by linarith
  have hLogCard : Real.log (⌈sc.T⌉₊ : ℝ) ≤ 4000 * S2Impl := by
    have h1 := Real.log_le_rpow_div hc0.le (by norm_num : (0 : ℝ) < 1 / 4000)
    have h2 : (⌈sc.T⌉₊ : ℝ) ^ (1 / 4000 : ℝ) ≤ (sc.T ^ 2) ^ (1 / 4000 : ℝ) :=
      Real.rpow_le_rpow hc0.le (by linarith) (by norm_num)
    have h3 : (sc.T ^ 2) ^ (1 / 4000 : ℝ) = S2Impl := by
      rw [← frameInProof_107, ← Real.rpow_natCast, ← Real.rpow_mul hT0Impl.le]
      norm_num
    rw [h3] at h2
    have h4 : (⌈sc.T⌉₊ : ℝ) ^ (1 / 4000 : ℝ) / (1 / 4000) = 4000 * (⌈sc.T⌉₊ : ℝ) ^ (1 / 4000 : ℝ) := by ring
    linarith
  have hLogLePow_12 : Real.log Q ≤ sc.T ^ (1 / 1000 : ℝ) := by
    rw [hPowIdentity_643, Real.log_mul (by positivity) (by positivity), Real.log_pow, hL]
    push_cast
    linarith [hPowEqBy_242, hlq, hLeSelfPowIdentity_18, hLogCard, hPowIdentity_456]
  have hLogIdentity_193 : Real.log Q ≤ sc.T := hLogLePow_12.trans hLogBound_47
  have hG1Impl : 100 ≤ sc.G := by linarith [sc.maxBound]
  have hFInProof_3 : h ≤ sc.G := by
    have h1 : h ≤ h * sc.T := le_mul_of_one_le_right listHeightLog.le coefficientNormInProof
    have h2 : h * sc.T ≤ (h * sc.T) ^ c := le_self_pow₀ hMulEqOneLeMulOfOneLeOfOneLe (by omega)
    linarith [hS.hPowBound_5]
  obtain ⟨R₀, hMatrixIdentity_8⟩ : ∃ R₀ : ℕ, R₀ = ⌈2 / 5 * h * sc.G ^ 2⌉₊ := ⟨_, rfl⟩
  have hOneBound_53 : 2 / 5 * h * sc.G ^ 2 ≤ R₀ := by rw [hMatrixIdentity_8]; exact Nat.le_ceil _
  have hAddEqBy_16 : (R₀ : ℝ) ≤ sc.G ^ 4 := by
    have h1 : (R₀ : ℝ) < 2 / 5 * h * sc.G ^ 2 + 1 := by
      rw [hMatrixIdentity_8]
      exact Nat.ceil_lt_add_one (by positivity)
    have h2 : h * sc.G ^ 2 ≤ sc.G ^ 3 := by
      calc h * sc.G ^ 2 ≤ sc.G * sc.G ^ 2 := mul_le_mul_of_nonneg_right hFInProof_3 (sq_nonneg _)
        _ = sc.G ^ 3 := by ring
    have h3 : (1 : ℝ) ≤ sc.G ^ 3 := one_le_pow₀ (by linarith)
    have h4 : 2 * sc.G ^ 3 ≤ sc.G ^ 4 := by
      calc 2 * sc.G ^ 3 ≤ sc.G * sc.G ^ 3 := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
        _ = sc.G ^ 4 := by ring
    linarith
  have hcard1 : 1 ≤ Fintype.card σ₀ := Fintype.card_pos_iff.mpr hNeInProof
  have hCardLeR : unpairPair ≤ Fintype.card σ₀ * R₀ := by
    have h1 : Θ ^ C ≤ sc.G ^ 2 := by
      have h4 := hPowBound_3 C hCc
      have h5 : sc.G ≤ sc.G ^ 2 := le_self_pow₀ (by linarith) (by norm_num)
      linarith [sc.maxBound]
    have h2 : (unpairPair : ℝ) ≤ R₀ := by
      calc (unpairPair : ℝ) ≤ 2 / 5 * h * Θ ^ C := unpairPair_7
        _ ≤ 2 / 5 * h * sc.G ^ 2 := mul_le_mul_of_nonneg_left h1 (by positivity)
        _ ≤ R₀ := hOneBound_53
    have h3 : unpairPair ≤ R₀ := by exact_mod_cast h2
    exact h3.trans (Nat.le_mul_of_pos_left R₀ hcard1)
  have hMatrixIdentity_160 : ∀ a, (MatrixInProof.matrixInProof_42 (g a)).SubringLamCondition m 0 (logInProof_3 η) := fun a =>
    HjjMulNegOfNegOfPosTheory.matrixLog_3 hValueNonneg_21 (fun k => integralNormalizationInProof.1 a k) (fun k => integralNormalizationInProof.2 a k)
  have hLocalResolutionDataIdentity_2 : ∀ α : σ₀ × Fin (r + 1), (matrixInProof_103 r (g α.1) α.2).SubringLamCondition m 0 (logInProof_3 η) := fun α =>
    HjjMulNegOfNegOfPosTheory.logInProof_37 hValueNonneg_21 hr1 (fun k => integralNormalizationInProof.1 α.1 k) (fun k => integralNormalizationInProof.2 α.1 k) α.2
  have hFc := hF c hcF Θ B x w sc h η (Fintype.card (σ₀ × Fin (r + 1))) m q' hS hSt hmn hOneLeIffNeZeroIdentity_2
  have J : ∀ a, w.AtTopMeasureCondition sc q ((MatrixInProof.matrixInProof_42 (g a)).of_applyInProof h η) := fun a =>
    Classical.choice ((hFc _ (hMatrixIdentity_160 a)).2 q realInProof_54 hLogEqBy_112)
  have hjj_2 : ∀ a, w.AtTopMeasureCondition sc Q ((MatrixInProof.matrixInProof_42 (g a)).of_applyInProof h η) := fun a =>
    Classical.choice ((hFc _ (hMatrixIdentity_160 a)).2 Q realInProof_98 hLogIdentity_193)
  have J₀ : ∀ α : σ₀ × Fin (r + 1), w.AtTopMeasureCondition sc q' ((matrixInProof_103 r (g α.1) α.2).of_applyInProof h η) := fun α =>
    Classical.choice ((hFc _ (hLocalResolutionDataIdentity_2 α)).2 q' le_rfl hLogIdentity_186)
  have hidImpl := HjjMulNegOfNegOfPosTheory.famGtSqrt_3 S.st hByIdentity hLogIdentity_272 hQ hLogLePow_12 hjj_2 J
  obtain ⟨equivRefl, heI⟩ : ∃ e : ℝ, e = ε * Real.sqrt (Fintype.card σ₀) + 2 / sc.T * Real.sqrt (Fintype.card σ₀) :=
    ⟨_, rfl⟩
  rw [← heI] at hidImpl
  have hEquivReflEqBy_2 : 0 ≤ equivRefl := by
    rw [heI]
    exact add_nonneg (mul_nonneg hε0 (Real.sqrt_nonneg _))
      (mul_nonneg (div_nonneg (by norm_num) hT0Impl.le) (Real.sqrt_nonneg _))
  have hrows := HjjMulNegOfNegOfPosTheory.sqrtInProof_14 r hEquivReflEqBy_2 hidImpl
  have algebraMapInProof_149 : ∀ v : Option ℤ, ((ArtinLSeries.Filter.padicIntDistinct v : ℝ≥0) : ℝ) ≤ 4 := by
    intro v
    rcases v with _ | u <;> simp [ArtinLSeries.Filter.padicIntDistinct] <;> norm_num
  have hRangeDistinct_2 : 0 ≤ (r : ℝ) * Real.sqrt (r + 1) * equivRefl :=
    mul_nonneg (mul_nonneg (Nat.cast_nonneg r) (Real.sqrt_nonneg _)) hEquivReflEqBy_2
  have hlab : ∀ i : Fin 3, CondSuccCondition (FamImpl.smul (ArtinLSeries.Filter.padicIntDistinct (ArtinLSeries.Filter.artinLSeriesFilter_2 i))
        (ShiftedCoefficientFamilies.evalIdentity_2 (fun _ : σ₀ × Fin (r + 1) => q') (ArtinLSeries.Filter.artinLSeriesFilter_2 i) 0 (famBox_5 r S.st.y)))
      (FamImpl.smul (ArtinLSeries.Filter.padicIntDistinct (ArtinLSeries.Filter.artinLSeriesFilter_2 i))
        (ShiftedCoefficientFamilies.evalIdentity_2 (fun _ : σ₀ × Fin (r + 1) => q') (ArtinLSeries.Filter.artinLSeriesFilter_2 i) 0
          (famBox_5 r (FamImpl.productSubmodules fun a => (J a).toNeZeroSubmoduleZModDigitsData.toFamImpl))))
      (4 * (r * Real.sqrt (r + 1) * equivRefl)) := fun i =>
    existsEqAddOfLeIterateAddApplySubset (CondSuccCondition.smul _ (ShiftedCoefficientFamilies.evalIdentity_33 (q' := fun _ : σ₀ × Fin (r + 1) => q') _ 0 hrows))
      (mul_le_mul_of_nonneg_right (algebraMapInProof_149 _) hRangeDistinct_2)
  have hptImpl : GcdCondition (![0, 1, 2] : Fin 3 → ℤ) (1, 0) := ⟨by norm_num, fun v => by simp⟩
  have presheafInProof_2 : U ≤ sc.T ^ (1 / 1000 : ℝ) := by
    have := Real.rpow_nonneg hT0Impl.le (1 / 1000 : ℝ)
    linarith
  have hCoeffConditionFam := fun v => hK c hcKImpl Θ B x w sc h η m r σ₀ g q q' unpairPair D R o ε U δ hS hSt hr1 hrm hmn integralNormalizationInProof hqqImpl hlq
    sqrtInProof_23 unpairPair_7 hD0 hD1 hR1 hNeInProof hONonneg_2 hPrimrecSuccIdentity hδ presheafInProof_2 S v
  have h1 : CondSuccCondition (ArtinLSeries.Filter.famInProof_3 (Real.toNNReal (2 / 5 * h)) unpairPair fun v =>
        ShiftedCoefficientFamilies.evalIdentity_2 (fun _ : σ₀ × Fin (r + 1) => q') v 0 (famBox_5 r S.st.y))
      (ArtinLSeries.Filter.famInProof_3 (Real.toNNReal (2 / 5 * h)) (Fintype.card σ₀ * R₀) fun v =>
        ShiftedCoefficientFamilies.evalIdentity_2 (fun _ : σ₀ × Fin (r + 1) => q') v 0 (famBox_5 r S.st.y))
      (3 * (4 * (C₄ * r ^ 2 * o + sc.T ^ (-(9 / 10 : ℝ))) + 4 / (2 / 5 * h))) := by
    have h0 := CondSuccCondition.smul 3 (pointsInProof_2 ArtinLSeries.Filter.injectiveInProof_2 hptImpl (by norm_num) hNNRealIdentity_2 hCardLeR
      (fun i => FamImpl.smul (ArtinLSeries.Filter.padicIntDistinct (ArtinLSeries.Filter.artinLSeriesFilter_2 i))
        (ShiftedCoefficientFamilies.evalIdentity_2 (fun _ : σ₀ × Fin (r + 1) => q') (ArtinLSeries.Filter.artinLSeriesFilter_2 i) 0 (famBox_5 r S.st.y)))
      (fun i => by rw [hϖ]; exact hCoeffConditionFam (ArtinLSeries.Filter.artinLSeriesFilter_2 i)))
    refine existsEqAddOfLeIterateAddApplySubset h0 (le_of_eq ?_)
    rw [hϖ]
    norm_num
  have h2 : CondSuccCondition (ArtinLSeries.Filter.famInProof_3 (Real.toNNReal (2 / 5 * h)) (Fintype.card σ₀ * R₀) fun v =>
        ShiftedCoefficientFamilies.evalIdentity_2 (fun _ : σ₀ × Fin (r + 1) => q') v 0 (famBox_5 r S.st.y))
      (ArtinLSeries.Filter.famInProof_3 (Real.toNNReal (2 / 5 * h)) (Fintype.card σ₀ * R₀) fun v =>
        ShiftedCoefficientFamilies.evalIdentity_2 (fun _ : σ₀ × Fin (r + 1) => q') v 0 (famBox_5 r (FamImpl.productSubmodules fun a => (J a).toNeZeroSubmoduleZModDigitsData.toFamImpl)))
      (3 * (4 * (r * Real.sqrt (r + 1) * equivRefl) + 2 / (2 / 5 * h))) := by
    have h0 := CondSuccCondition.smul 3 (CondSuccCondition.aevalEqAlgebraMap ArtinLSeries.Filter.injectiveInProof_2 hptImpl (by norm_num) hNNRealIdentity_2 (Fintype.card σ₀ * R₀) hlab)
    refine existsEqAddOfLeIterateAddApplySubset h0 (le_of_eq ?_)
    rw [hϖ]
    norm_num
  have h3 := hI c hCIdentity_3 Θ B x w sc h η m r σ₀ g hS hSt hr1 hrm hmn integralNormalizationInProof hByIdentity hNeInProof q q' hqqImpl hLogIdentity_213 hq' J J₀ R₀
    hOneBound_53 hAddEqBy_16
  have hch := valuationStrictBound_3 h1 (valuationStrictBound_3 h2 h3)
  have hr0 : (10 * (r : ℝ≥0)) ≠ 0 := by
    have : (0 : ℝ≥0) < r := by exact_mod_cast hr1
    positivity
  have hsmImpl := CondSuccCondition.smul (10 * r : ℝ≥0)⁻¹ hch
  rw [HjjMulNegOfNegOfPosTheory.famIdentity_18, inv_mul_cancel₀ hr0, HjjMulNegOfNegOfPosTheory.famEqY] at hsmImpl
  have hζ : ∀ α : σ₀ × Fin (r + 1), ∃ ζ : NeZeroFamZModCellData w sc q' ((matrixInProof_103 r (g α.1) α.2).of_applyInProof h η),
      ζ.toFamImpl = (J₀ α).toNeZeroSubmoduleZModDigitsData.toFamImpl ∧ ResidueFamilyEstimates.NeZeroSubmoduleZModData ζ := fun α => ResidueFamilyEstimates.existsOneDivInvAnti hByIdentity hLogIdentity_333 (J₀ α)
  choose ζ hPowEqYIdentity hCardIdentity_49 using hζ
  refine ⟨ζ, hCardIdentity_49, ?_⟩
  have hpi : (FamImpl.productSubmodules fun α => (ζ α).toFamImpl) = FamImpl.productSubmodules fun α => (J₀ α).toNeZeroSubmoduleZModDigitsData.toFamImpl := by
    congr 1
    funext α
    exact hPowEqYIdentity α
  rw [hpi]
  refine existsEqAddOfLeIterateAddApplySubset hsmImpl ?_
  have hM : Real.sqrt (Fintype.card (σ₀ × Fin (r + 1)) : ℝ) =
      Real.sqrt (Fintype.card σ₀) * Real.sqrt ((r : ℝ) + 1) := by
    rw [Fintype.card_prod, Fintype.card_fin]
    push_cast
    exact Real.sqrt_mul (Nat.cast_nonneg _) _
  have hs1 : 1 ≤ Real.sqrt (Fintype.card σ₀ : ℝ) := Real.one_le_sqrt.mpr (by exact_mod_cast hcard1)
  have ht1Impl : 1 ≤ Real.sqrt ((r : ℝ) + 1) := Real.one_le_sqrt.mpr (by linarith [(Nat.cast_nonneg r : (0 : ℝ) ≤ r)])
  have hFinrankIdentity_2 : (1 : ℝ) ≤ r := by exact_mod_cast hr1
  have hu : sc.T ^ (-(9 / 10 : ℝ)) ≤ sc.T ^ (-(1 / 2 : ℝ)) := Real.rpow_le_rpow_of_exponent_le coefficientNormInProof (by norm_num)
  have hLe_103 : 1 / sc.T ≤ sc.T ^ (-(1 / 2 : ℝ)) := by
    rw [one_div, ← Real.rpow_neg_one]
    exact Real.rpow_le_rpow_of_exponent_le coefficientNormInProof (by norm_num)
  have hLe_125 : 1 / h ≤ sc.T ^ (-(1 / 2 : ℝ)) :=
    le_trans (one_div_le_one_div_of_le hT0Impl (by linarith)) hLe_103
  have hPowEqRpowNonneg_10 : 0 < Θ ^ A := Real.rpow_pos_of_pos hFrameIdentity_4 A
  have hA2 : Θ ^ (A + 1) ≤ sc.T ^ (1 / 2 : ℝ) := by
    have h5 := Real.rpow_le_rpow (by positivity) (hPowBound_3 _ hasCompactSupportInProof_5) (by norm_num : (0 : ℝ) ≤ 1 / 2)
    rwa [← Real.rpow_mul hFrameIdentity_4.le, show (2 * A + 2) * (1 / 2 : ℝ) = A + 1 by ring] at h5
  have hA3 : Θ ^ (A + 1) = Θ ^ A * Θ := by rw [Real.rpow_add hFrameIdentity_4, Real.rpow_one]
  have frameInProof_4 : 100 * Θ ^ A ≤ sc.T ^ (1 / 2 : ℝ) := by
    have h5 : 100 * Θ ^ A ≤ Θ ^ A * Θ := by
      rw [mul_comm]
      exact mul_le_mul_of_nonneg_left hLe_50 hPowEqRpowNonneg_10.le
    linarith
  have hτ : 100 * sc.T ^ (-(1 / 2 : ℝ)) ≤ Θ ^ (-A) := by
    rw [Real.rpow_neg hT0Impl.le, Real.rpow_neg hFrameIdentity_4.le]
    have coefficientNormInProof_3 : 0 < sc.T ^ (1 / 2 : ℝ) := Real.rpow_pos_of_pos hT0Impl _
    calc 100 * (sc.T ^ (1 / 2 : ℝ))⁻¹ = 100 / sc.T ^ (1 / 2 : ℝ) := by ring
      _ ≤ 100 / (100 * Θ ^ A) := div_le_div_of_nonneg_left (by norm_num) (by positivity) frameInProof_4
      _ = (Θ ^ A)⁻¹ := by field_simp
  have hv₁ : 100 * Θ ^ (-(A + 1)) ≤ Θ ^ (-A) := by
    rw [show -(A + 1) = -A + (-1) by ring, Real.rpow_add hFrameIdentity_4, Real.rpow_neg_one]
    have h5 : Θ⁻¹ ≤ (100 : ℝ)⁻¹ := inv_anti₀ (by norm_num) hLe_50
    have h6Impl : 0 < Θ ^ (-A) := Real.rpow_pos_of_pos hFrameIdentity_4 _
    have h7 : Θ ^ (-A) * Θ⁻¹ ≤ Θ ^ (-A) * (100 : ℝ)⁻¹ := mul_le_mul_of_nonneg_left h5 h6Impl.le
    linarith
  have hValueNonneg_103 : 0 ≤ Θ ^ (-(A + 1)) := (Real.rpow_pos_of_pos hFrameIdentity_4 _).le
  have key := HjjMulNegOfNegOfPosTheory.expBound_8 (r := (r : ℝ)) (C := C) (C₄ := C₄) (ε := ε) (o := o) (h := h) (T := sc.T)
    (s := Real.sqrt (Fintype.card σ₀)) (t := Real.sqrt ((r : ℝ) + 1)) (u := sc.T ^ (-(9 / 10 : ℝ)))
    (v := Θ ^ (-A)) (v₁ := Θ ^ (-(A + 1))) (τ := sc.T ^ (-(1 / 2 : ℝ))) hFinrankIdentity_2 hValueNonneg_45 (by linarith) hε0 hONonneg_2 hs1 ht1Impl
    hT0Impl listHeightLog hu hLe_103 hLe_125 hτ hv₁ hValueNonneg_103
  have hcoe : (((10 * (r : ℝ≥0))⁻¹ : ℝ≥0) : ℝ) = (10 * (r : ℝ))⁻¹ := by push_cast; ring
  rw [hcoe, hM, heI]
  refine le_trans (le_of_eq ?_) key
  ring

end ArtinLSeries.RampProfiles.PowLeRpowNegOneTheory
