module

public import P.ResidueBoxFamilies.RampProfiles.PowLeThin
public import P.BoxTileEstimates.ModulusFrames.Frame
public import P.ResidueBoxFamilies.UniformVariables.AlgebraMapCondition
public import P.ResidueBoxFamilies.OrderReduction.BoxValCastOfLt
public import P.ResidueBoxFamilies.OrderReduction.BoxNatCastZmodVal
public import P.ResidueBoxFamilies.ProductApproximation.ExistsMatrixNeZero
public import P.ResidueBoxFamilies.ProductApproximation.ULeLog2
public import P.ResidueBoxFamilies.ProductApproximation.HUSqrtNonneg
public import P.ResidueBoxFamilies.RationalPointProperty.SubmoduleLeAdd
public import P.GaloisPrimeEstimates.WitnessContexts.LogBound

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace ArtinLSeries.RampProfiles.SqrtRpowLeRpowOfExponentLeTheory.HsSTheory

open ZeroFreeHalfPlane ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction ArtinLSeries.FamilyOperations ArtinLSeries.BoxShearEstimates ArtinLSeries.FilterExpCondition ArtinLSeries.RampProfiles

set_option maxHeartbeats 800000 in
theorem uLeMvPolynomial (hH : NeZeroMeasurableConditionCondition) : ∃ naturalInProof_34 : ℕ, ∀ ce : ℕ, naturalInProof_34 ≤ ce → ∃ c₁ : ℕ, ∀ c : ℕ, c₁ ≤ c →
    ∀ (Θ B x : ℝ) (w : PairMemDomUpperData) (sc : UltrafilterTendstoAtTopRepData) (h η : ℝ) (n m : ℕ) (τ : Type) [Fintype τ] [DecidableEq τ]
      [Nonempty τ] (M N e : ℕ) (P : τ → MatrixInProof) (U : ℝ),
    NEqSqrtTheory.MatrixNEqStepPowLeData ce c Θ B x sc h η n m τ M N e P (fun _ => e) U →
    ∀ {D R o ε δ : ℝ}, 0 ≤ D → N * D ≤ h * sc.T → 0 ≤ R → R ≤ Θ ^ 2 → 0 ≤ o → o ≤ sc.T ^ (-(1 / 2 : ℝ)) →
      0 ≤ ε → ε ≤ 1 → 0 ≤ δ → U ≤ sc.T ^ (1 / 1000 : ℝ) / 2 →
    ∀ s : mvPolynomialInProof_2 w sc h η P (fun _ => 2 ^ e) D R o ε,
      ResidueFamilyEstimates.AlgebraMapCondition_2 sc (fun α => (P α).of_applyInProof h η) s.y (3 * sc.n * Real.log sc.Y) (U - 10 * Real.log sc.T) δ →
    ∃ s' : mvPolynomialInProof_2 w sc h η (fun p : Fin N × τ => P p.2) (fun _ => 2 ^ e) (N * D + h) (Θ ^ 5 * Real.sqrt N)
        (Real.sqrt N * o + 1 / sc.T) (ε + o₁ sc),
      s'.y = famBox_9 N s.y ∧
      ResidueFamilyEstimates.AlgebraMapCondition_2 sc (fun p : Fin N × τ => (P p.2).of_applyInProof h η) s'.y (3 * sc.n * Real.log sc.Y)
        (U - 20 * Real.log sc.T) (δ + o₁ sc) := by
  obtain ⟨cm, MvPolynomialIsHomogeneousCondition⟩ := BoxShearEstimates.existsMatrixNeZero
  obtain ⟨hSide_6, RelativeInequalityAtEquivCondition⟩ := NEqSqrtTheory.artinLSeriesGtOfApply 0
  obtain ⟨hHjj_5, submoduleInProof_11⟩ := BoxShearEstimates.uLeLog_2 hH
  refine ⟨max (max hSide_6 hHjj_5) cm, fun ce hce => ?_⟩
  obtain ⟨matrixInProof_11, hMatrixLeMaxLeft⟩ := RelativeInequalityAtEquivCondition ce ((le_max_left _ _).trans ((le_max_left _ _).trans hce))
  obtain ⟨cS, hSubmoduleLeMaxRight⟩ := submoduleInProof_11 ce ((le_max_right _ _).trans ((le_max_left _ _).trans hce))
  have hCardDistinct_2 : cm ≤ ce := (le_max_right _ _).trans hce
  refine ⟨max (max matrixInProof_11 cS) (1000 * (cm + 200)), fun c hc => ?_⟩
  have hcR : matrixInProof_11 ≤ c := (le_max_left _ _).trans ((le_max_left _ _).trans hc)
  have hcSImpl : cS ≤ c := (le_max_right _ _).trans ((le_max_left _ _).trans hc)
  have hcKImpl : 1000 * (cm + 200) ≤ c := (le_max_right _ _).trans hc
  intro Θ B x w sc h η n m τ _ _ _ M N e P U hN D R o ε δ hD0 transcendentalZMod hR0Impl hRBound_2 hONonneg_2 hOLePow hε0 hSubMemPow hValueNonneg hU s hMatrixGtOfApply
  have hst := hN.step
  have constantZeroNumberField := hN.isDedekindDomainNeIsIntegral
  have hLe_50 : (100 : ℝ) ≤ Θ := hst.ge
  have hOneStrictBound_2 : (1 : ℝ) ≤ Θ := by linarith
  have hFrameIdentity_4 : (0 : ℝ) ≤ Θ := by linarith
  have hTBound_2 : (100 : ℝ) ≤ sc.T := sc.tEqLeSelfPowLe
  have coefficientNormInProof : (1 : ℝ) ≤ sc.T := by linarith
  have hT0Impl : (0 : ℝ) < sc.T := by linarith
  have hPowEqInjective : 0 < η := hst.subringMembershipIdentity
  have hLe_71 : η ≤ 1 / 10000 := hst.arithmeticPos
  have hLe_56 : sc.T ^ 7 ≤ sc.T ^ c := pow_le_pow_right₀ coefficientNormInProof (by omega)
  have hh : sc.T ^ c ≤ h := constantZeroNumberField.hPowLeH
  have hPowEqPowLePowLeft_7 : sc.T ≤ sc.T ^ 7 := by
    calc sc.T = sc.T ^ 1 := (pow_one _).symm
      _ ≤ sc.T ^ 7 := pow_le_pow_right₀ coefficientNormInProof (by norm_num)
  have hh1Impl : 1 ≤ h := by linarith
  have listHeightLog : 0 < h := by linarith
  have hMulEqLeMulOfOneLeLeft_6 : sc.T ≤ h * sc.T := by nlinarith
  have hMulIdentity_431 : h ≤ h * sc.T := by nlinarith
  have hMulEqOneLeMulOfOneLeOfOneLe : 1 ≤ h * sc.T := by linarith
  have hSubalgebraEqLeTrans_5 : 0 < h * sc.T := by linarith
  have hL0Impl : 0 ≤ Real.log sc.T := Real.log_nonneg coefficientNormInProof
  have hLogEqLogLeLog_43 : Real.log sc.T ≤ Real.log (h * sc.T) := Real.log_le_log hT0Impl hMulEqLeMulOfOneLeLeft_6
  have hLogIdentity_402 : Real.log (h * sc.T) ≤ Θ := hst.hT
  have hLBound_3 : Real.log sc.T ≤ Θ := hLogEqLogLeLog_43.trans hLogIdentity_402
  have hLogEqLeMulOfOneLeLeft : h * sc.T ≤ (h * sc.T) ^ c := by
    calc h * sc.T = (h * sc.T) ^ 1 := (pow_one _).symm
      _ ≤ (h * sc.T) ^ c := pow_le_pow_right₀ hMulEqOneLeMulOfOneLeOfOneLe (by omega)
  have hTY : sc.T ≤ sc.Y := by
    have h1 := constantZeroNumberField.mulBoundInProof_2
    have h2 := UltrafilterTendstoAtTopRepData.logLe_2 sc
    linarith
  have hY0Impl : 0 < sc.Y := by linarith
  have hLogEqBy_98 : 2 ≤ Real.log sc.T := by
    have he : Real.exp 2 ≤ sc.T := by
      have e2 : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
      have h1 := Real.exp_one_lt_d9
      have h0 := Real.exp_pos 1
      rw [e2]
      nlinarith
    calc (2 : ℝ) = Real.log (Real.exp 2) := (Real.log_exp 2).symm
      _ ≤ Real.log sc.T := Real.log_le_log (Real.exp_pos 2) he
  have hLogEqLogLeLog_25 : 2 ≤ Real.log sc.Y := hLogEqBy_98.trans (Real.log_le_log hT0Impl hTY)
  have hnn : sc.n = n := hN.n_eq
  have hn2 : (2 : ℝ) ≤ sc.n := by exact_mod_cast hst.hNBound
  have hn0Impl : (0 : ℝ) ≤ sc.n := by linarith
  have hm : m ≤ sc.n := by
    have h1 : (m : ℝ) ≤ n := hN.natAbsLeSubgroup
    rw [hnn]; exact_mod_cast h1
  have hm' : (m : ℝ) ≤ sc.n := by exact_mod_cast hm
  have logInProof_162 : (c : ℝ) * Real.log (h * sc.T) ≤ sc.n := by rw [hnn]; exact hN.hLogLeN
  have hLeTransIdentity_17 : (cS : ℝ) ≤ c := by exact_mod_cast hcSImpl
  have hLogIdentity_86 : (cS : ℝ) * Real.log sc.T ≤ c * Real.log (h * sc.T) :=
    mul_le_mul hLeTransIdentity_17 hLogEqLogLeLog_43 hL0Impl (Nat.cast_nonneg c)
  have logInProof_151 : (sc.n : ℝ) * Real.log sc.Y ≤ Θ := hst.oneLeMulOfOneLeOfOneLe
  have hLogEqMulLeMulOfNonnegLeft_14 : (sc.n : ℝ) * 2 ≤ sc.n * Real.log sc.Y := mul_le_mul_of_nonneg_left hLogEqLogLeLog_25 hn0Impl
  have hV : Θ ^ (cm + 200) ≤ sc.T ^ (1 / 1000 : ℝ) := by
    have h1 : (Θ ^ (cm + 200)) ^ (1000 : ℕ) ≤ sc.T := by
      rw [← pow_mul, mul_comm]
      exact (pow_le_pow_right₀ hOneStrictBound_2 hcKImpl).trans hst.pow_le
    have h2 := Real.rpow_le_rpow (pow_nonneg (pow_nonneg hFrameIdentity_4 _) _) h1
      (by positivity : (0 : ℝ) ≤ ((1000 : ℕ) : ℝ)⁻¹)
    rw [Real.pow_rpow_inv_natCast (pow_nonneg hFrameIdentity_4 _) (by norm_num)] at h2
    have e : ((1000 : ℕ) : ℝ)⁻¹ = (1 / 1000 : ℝ) := by norm_num
    rwa [e] at h2
  have hsq : Real.sqrt sc.T * Real.sqrt sc.T = sc.T := Real.mul_self_sqrt hT0Impl.le
  have hValueNeZero_23 : (10 : ℝ) ≤ Real.sqrt sc.T := by nlinarith [Real.sqrt_nonneg sc.T]
  have hTs : sc.T ^ (1 / 1000 : ℝ) ≤ Real.sqrt sc.T := by
    rw [Real.sqrt_eq_rpow]; exact Real.rpow_le_rpow_of_exponent_le coefficientNormInProof (by norm_num)
  have hPowEqLeTrans_14 : sc.T ^ (1 / 1000 : ℝ) ≤ sc.T / 4 := by
    have h4 := mul_le_mul_of_nonneg_left hValueNeZero_23 (Real.sqrt_nonneg sc.T)
    linarith
  have hTBound_3 : (10000 : ℝ) ≤ Θ ^ 2 := by nlinarith
  have hPowEqLeTrans : 10000 * Θ ≤ Θ ^ 3 := by
    have := mul_le_mul_of_nonneg_left hTBound_3 hFrameIdentity_4
    linarith
  have hPowEqPowLePowRight_79 : Θ ^ 2 ≤ Θ ^ 3 := pow_le_pow_right₀ hOneStrictBound_2 (by norm_num)
  have subgroupInProof_124 : Θ ^ 3 ≤ Θ ^ (cm + 200) := pow_le_pow_right₀ hOneStrictBound_2 (by omega)
  have hbig : 10 * ((cm : ℝ) + 130) * Θ ≤ Θ ^ (cm + 200) := by
    have h1 : ((cm + 130 : ℕ) : ℝ) < (2 : ℝ) ^ (cm + 130) := by exact_mod_cast Nat.lt_two_pow_self
    have h2 : (2 : ℝ) ^ (cm + 130) ≤ Θ ^ (cm + 130) := pow_le_pow_left₀ (by norm_num) (by linarith) _
    have h3 : Θ ^ (cm + 130) * Θ ^ 2 ≤ Θ ^ (cm + 200) := by
      rw [← pow_add]; exact pow_le_pow_right₀ hOneStrictBound_2 (by omega)
    push_cast at h1
    have h4 : 10 * Θ ≤ Θ ^ 2 := by nlinarith
    have h5 := mul_le_mul (h1.le.trans h2) h4 (by linarith) (pow_nonneg hFrameIdentity_4 _)
    linarith
  have hMulEqMulNonneg_77 : 0 ≤ (cm : ℝ) * Θ := mul_nonneg (Nat.cast_nonneg _) hFrameIdentity_4
  have hCardEqCastLe : (Fintype.card τ : ℝ) ≤ 2 * Θ := hN.card_le
  have hAlgebraMapIdentity_11 : (Fintype.card τ : ℝ) * Θ ≤ sc.T ^ (1 / 1000 : ℝ) := by
    have h1 := mul_le_mul_of_nonneg_right hCardEqCastLe hFrameIdentity_4
    have h2 := mul_le_mul_of_nonneg_left hLe_50 (sq_nonneg Θ)
    nlinarith [sq_nonneg Θ]
  have cardInProof_130 : (Fintype.card τ : ℝ) * Θ ≤ sc.T := by linarith
  have hRT : R ≤ sc.T / 2 := by linarith
  have hPowIdentity_271 : Θ ^ 25 ≤ (N : ℝ) := hN.posCardLe
  have hPowEqOneLePow_82 : (1 : ℝ) ≤ Θ ^ 25 := one_le_pow₀ hOneStrictBound_2
  have hN1 : (1 : ℝ) ≤ N := hPowEqOneLePow_82.trans hPowIdentity_271
  have hLogEqDivLeSelf : 1 ≤ N := by exact_mod_cast hN1
  have cardInProof_125 : (N : ℝ) ≤ sc.T := hN.expBound_3.trans (by
    simpa using Real.rpow_le_rpow_of_exponent_le coefficientNormInProof (show (1 / 2000 : ℝ) ≤ 1 by norm_num))
  have hPowEqPowLePowLeft_30 : R ^ 2 ≤ N := by
    have h1 : R ^ 2 ≤ (Θ ^ 2) ^ 2 := pow_le_pow_left₀ hR0Impl hRBound_2 2
    have h2 : (Θ ^ 2) ^ 2 ≤ Θ ^ 25 := by rw [← pow_mul]; exact pow_le_pow_right₀ hOneStrictBound_2 (by norm_num)
    linarith
  have coefficientNormInProof_3 : (10 : ℝ) ^ 10 ≤ sc.T ^ 5 := by
    calc (10 : ℝ) ^ 10 = 100 ^ 5 := by norm_num
      _ ≤ sc.T ^ 5 := pow_le_pow_left₀ (by norm_num) hTBound_2 5
  have hPowEqPowLePowRight_126 : sc.T ^ 5 ≤ sc.T ^ c := pow_le_pow_right₀ coefficientNormInProof (by omega)
  have hPowIdentity_431 : (10 : ℝ) ^ 10 ≤ h * sc.T := by linarith
  have hPowEqBy_270 : N * D ≤ (h * sc.T) ^ 2 / 10 ^ 10 := by
    rw [le_div_iff₀ (by norm_num)]
    have h1 := mul_le_mul_of_nonneg_left hPowIdentity_431 hSubalgebraEqLeTrans_5.le
    nlinarith
  have hDS : D ≤ (h * sc.T) ^ 2 / 10 ^ 10 := (le_mul_of_one_le_left hD0 hN1).trans hPowEqBy_270
  have hLe_80 : η⁻¹ ≤ Θ := hst.eta
  have hexpImpl : Real.exp η ≤ 101 / 100 := by
    have h1 := Real.add_one_le_exp (-η)
    have h2 : Real.exp η * Real.exp (-η) = 1 := by rw [← Real.exp_add]; simp
    have h3 := Real.exp_pos η
    have h4 : Real.exp η * (-η + 1) ≤ Real.exp η * Real.exp (-η) :=
      mul_le_mul_of_nonneg_left h1 h3.le
    linarith [mul_le_mul_of_nonneg_right hLe_71 h3.le]
  have hLogEqLogLtLog : 0 < Real.log 1.8 := Real.log_pos (by norm_num)
  have hLogEqLogNonneg_24 : Real.log 1.8 ≤ 1.8 - 1 := Real.log_le_sub_one_of_pos (by norm_num)
  have hk1Impl : ((FilterExpCondition.logInProof_3 η : ℤ) : ℝ) < Real.log 1.8 / η + 1 := by
    rw [FilterExpCondition.logInProof_3]; exact Int.ceil_lt_add_one _
  have hk1' : Real.log 1.8 / η ≤ ((FilterExpCondition.logInProof_3 η : ℤ) : ℝ) := by rw [FilterExpCondition.logInProof_3]; exact Int.le_ceil _
  have hMulEqMulNegOfNegOfPos : ((FilterExpCondition.logInProof_3 η : ℤ) : ℝ) * η ≤ Real.log 1.8 + η := by
    have h1 := mul_lt_mul_of_pos_right hk1Impl hPowEqInjective
    have e : (Real.log 1.8 / η + 1) * η = Real.log 1.8 + η := by field_simp
    linarith
  have hkInProof : (0 : ℝ) < ((FilterExpCondition.logInProof_3 η : ℤ) : ℝ) := lt_of_lt_of_le (div_pos hLogEqLogLtLog hPowEqInjective) hk1'
  have hLogEqBy_27 : (0 : ℤ) ≤ FilterExpCondition.logInProof_3 η := by
    have : (0 : ℤ) < FilterExpCondition.logInProof_3 η := by exact_mod_cast hkInProof
    omega
  have hExpEqBy_13 : Real.exp (((FilterExpCondition.logInProof_3 η : ℤ) : ℝ) * η) ≤ 1.8 * (101 / 100) := by
    calc Real.exp (((FilterExpCondition.logInProof_3 η : ℤ) : ℝ) * η) ≤ Real.exp (Real.log 1.8 + η) :=
          Real.exp_le_exp.mpr hMulEqMulNegOfNegOfPos
      _ = 1.8 * Real.exp η := by rw [Real.exp_add, Real.exp_log (by norm_num)]
      _ ≤ 1.8 * (101 / 100) := by linarith
  have hAddLeLog : ((FilterExpCondition.logInProof_3 η : ℤ) : ℝ) ≤ Θ + 1 := by
    have : Real.log 1.8 / η ≤ η⁻¹ := by
      rw [div_eq_mul_inv]
      exact mul_le_of_le_one_left (inv_nonneg.mpr hPowEqInjective.le) (by linarith)
    linarith
  obtain ⟨subfieldIdentity_2, -, -, rat⟩ := hMatrixLeMaxLeft c hcR Θ B x w sc h η n m τ M N e P (fun _ => e) U listHeightLog hPowEqInjective (by linarith) hN
  have hLBound : Real.log 5 ≤ 4 := by
    have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 5); linarith
  have hLogEqLogNonneg_46 : 0 ≤ Real.log 5 := Real.log_nonneg (by norm_num)
  have hlo : ((sc.n : ℝ) + 2) * Real.log sc.Y + cS * Real.log sc.T ≤ 3 * sc.n * Real.log sc.Y := by
    have h1 := mul_le_mul_of_nonneg_right hn2 (by linarith : (0 : ℝ) ≤ Real.log sc.Y)
    linarith
  have hLogIdentity_149 : U - 10 * Real.log sc.T + 30 * Real.log sc.T ≤ sc.T ^ (1 / 1000 : ℝ) := by linarith
  have naturalInProof_47 : U - 10 * Real.log sc.T + 30 * Real.log sc.T ≤ sc.T / 4 := hLogIdentity_149.trans hPowEqLeTrans_14
  have sup := hSubmoduleLeMaxRight c hcSImpl B x w sc h η m 0 (FilterExpCondition.logInProof_3 η) (3 * sc.n * Real.log sc.Y)
    (U - 10 * Real.log sc.T + 30 * Real.log sc.T) constantZeroNumberField subfieldIdentity_2 hPowEqInjective (by linarith) hLogEqBy_27
    (by simp only [Int.cast_zero, sub_zero]; linarith)
    (by simp only [Int.cast_zero, zero_mul, neg_zero, Real.exp_zero]; linarith)
    (by simp only [Int.cast_zero, zero_mul, Real.exp_zero, mul_one]; exact constantZeroNumberField.hLe_13)
    (hExpEqBy_13.trans (by linarith))
    (by simp only [sub_zero]; linarith)
    hm hlo naturalInProof_47
  obtain ⟨α₀⟩ := hN.nonempty
  have hE : sc.Y ^ (3 * sc.n) * (h * sc.T) ^ c ≤ (2 : ℝ) ^ e := hN.hPowBound_44 α₀
  have hLogIdentity_20 : 3 * (sc.n : ℝ) * Real.log sc.Y + c * Real.log (h * sc.T) ≤ e * Real.log 2 := by
    have h1 := Real.log_le_log (mul_pos (pow_pos hY0Impl _) (pow_pos hSubalgebraEqLeTrans_5 _)) hE
    rw [Real.log_mul (pow_pos hY0Impl _).ne' (pow_pos hSubalgebraEqLeTrans_5 _).ne'] at h1
    simp only [Real.log_pow] at h1
    push_cast at h1
    linarith
  have hDvdIdentity : (m : ℝ) * Real.log 5 ≤ sc.n * 4 :=
    (mul_le_mul_of_nonneg_right hm' hLogEqLogNonneg_46).trans (mul_le_mul_of_nonneg_left hLBound hn0Impl)
  have hLogBound_56 : (m : ℝ) * Real.log 5 + cS * Real.log sc.T ≤ 3 * sc.n * Real.log sc.Y := by linarith
  have hlq : Real.log (((2 ^ e : ℕ)) : ℝ) = e * Real.log 2 := by
    rw [Nat.cast_pow, Nat.cast_ofNat, Real.log_pow]
  have hle : (e : ℝ) * Real.log 2 ≤ Θ := hN.hLogBound_30
  have hHQQ : sc.T ^ (1 / 1000 : ℝ) / 10 ≤ U := hN.arithmeticAllDegreesFormLe
  have heImpl : sc.e ≤ (sc.T ^ cm)⁻¹ := by
    rw [constantZeroNumberField.fderivEqElim]; exact inv_anti₀ (pow_pos hT0Impl _) (pow_le_pow_right₀ coefficientNormInProof hCardDistinct_2)
  have sqrtLog_7 : submoduleInProof_46 s.y ≤ R + o + 1 := (DiteEqRightIffIsRatTheory.submoduleLeAdd_2 hR0Impl hONonneg_2 s.rat).trans (by linarith)
  have hσ1 : 1 ≤ Fintype.card τ := Fintype.card_pos
  have hLogEqBy_15 : 3 * sc.n * Real.log sc.Y + ((cm : ℝ) + 30) * Real.log sc.T ≤ U - 10 * Real.log sc.T := by
    have h1 := mul_le_mul_of_nonneg_left hLBound_3 (by positivity : (0 : ℝ) ≤ (cm : ℝ) + 40)
    linarith
  obtain ⟨s', hIsLocalizationIdentity_4, hab⟩ := MvPolynomialIsHomogeneousCondition (w := w) (sc := sc) (h := h) (η := η) (m := m) (k₀ := 0)
    (k₁ := FilterExpCondition.logInProof_3 η) (lo := 3 * sc.n * Real.log sc.Y) (U := U - 10 * Real.log sc.T)
    (zc := (m : ℝ) * Real.log 5 + cS * Real.log sc.T) (z := Θ) (σ := τ) (P := P) (q := fun _ => 2 ^ e)
    (D := D) (R := R) (o := o) (ε := ε) (S := (h * sc.T) ^ 2) (S₁ := sc.T) (realInProof_39 := 1 / sc.T) N
    (ν := R + o + 1) subfieldIdentity_2 heImpl sup hN.logInProof_80
    (fun _ => by show _ ≤ Real.log (((2 ^ e : ℕ)) : ℝ); rw [hlq]; linarith)
    (fun _ => by show Real.log (((2 ^ e : ℕ)) : ℝ) ≤ Θ; rw [hlq]; exact hle) hOneStrictBound_2 hAlgebraMapIdentity_11 rat hRT cardInProof_130 hDS
    (fun _ => by show Real.log (((2 ^ e : ℕ)) : ℝ) + _ ≤ _; rw [hlq]; linarith)
    hLogEqBy_15 (by linarith) hLogIdentity_149 hLogEqDivLeSelf cardInProof_125 hPowEqBy_270 hPowEqPowLePowLeft_30 (by linarith) hσ1 s sqrtLog_7
  have hD' : (N : ℝ) * D + sc.T ^ 5 * Real.log ((h * sc.T) ^ 2) ≤ N * D + h := by
    have h1 : Real.log ((h * sc.T) ^ 2) ≤ 2 * sc.T := by
      rw [Real.log_pow]; push_cast; linarith
    have h2 := mul_le_mul_of_nonneg_left h1 (pow_nonneg hT0Impl.le 5)
    have h3 : sc.T ^ 5 * (2 * sc.T) ≤ sc.T ^ 7 := by
      have := mul_le_mul_of_nonneg_left (show (2 : ℝ) ≤ sc.T by linarith) (pow_nonneg hT0Impl.le 6)
      linarith
    linarith
  have hPrimrecSuccIdentity : o ≤ 1 := hOLePow.trans (Real.rpow_le_one_of_one_le_of_nonpos coefficientNormInProof (by norm_num))
  have hk : 10 * (R + o + 1 + o + 1) * Real.log sc.T ≤ Θ ^ 5 := by
    have h1 : R + o + 1 + o + 1 ≤ Θ ^ 2 + 4 := by linarith
    have h2 := mul_le_mul h1 hLBound_3 hL0Impl (by positivity)
    have h6Impl := mul_le_mul_of_nonneg_left hTBound_3 (pow_nonneg hFrameIdentity_4 3)
    linarith
  have hR' : 10 * Real.sqrt N * (R + o + 1 + o + 1) * Real.log sc.T ≤ Θ ^ 5 * Real.sqrt N := by
    have := mul_le_mul_of_nonneg_left hk (Real.sqrt_nonneg (N : ℝ))
    linarith
  obtain ⟨s'', hs''⟩ := BoxShearEstimates.mvPolynomialInProof_2.mono hD' hR' le_rfl le_rfl s'
  have hab' := hab δ hMatrixGtOfApply
  have toFunFinsupp : U - 10 * Real.log sc.T - 10 * Real.log sc.T = U - 20 * Real.log sc.T := by ring
  rw [toFunFinsupp] at hab'
  refine ⟨s'', by rw [hs'', hIsLocalizationIdentity_4], ?_⟩
  rw [hs'']
  exact hab'

end ArtinLSeries.RampProfiles.SqrtRpowLeRpowOfExponentLeTheory.HsSTheory
