module
public import P.ResidueBoxFamilies.ProductApproximation.PowLeNames
public import P.ResidueBoxFamilies.OrderReduction.PadicAlgCl
public import P.ResidueBoxFamilies.OrderReduction.ElimBoundHRData
public import P.GaloisPrimeEstimates.WitnessContexts.LogBound

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace ArtinLSeries.CutOutInWeightImpl.SubringCondition_2

open ZeroFreeHalfPlane ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction ArtinLSeries.FamilyOperations ArtinLSeries.BoxShearEstimates

namespace ThinPowRpowInvNatCastTheory

theorem aLePow_8 {a b : ℝ} {k : ℕ} (ha : 0 ≤ a) (hk : k ≠ 0) (h : a ^ k ≤ b) :
    a ≤ b ^ ((k : ℝ)⁻¹) := by
  calc a = (a ^ k) ^ ((k : ℝ)⁻¹) := (Real.pow_rpow_inv_natCast ha hk).symm
    _ ≤ b ^ ((k : ℝ)⁻¹) := Real.rpow_le_rpow (pow_nonneg ha k) h (by positivity)

end ThinPowRpowInvNatCastTheory

theorem powBoundInProof_55 : ∀ c' : ℕ, ∃ naturalInProof_34 : ℕ, ∀ ce : ℕ, naturalInProof_34 ≤ ce → ∃ c : ℕ, ∀ {B x carrierInProof_13 Θ : ℝ} {sc : UltrafilterTendstoAtTopRepData} {h η : ℝ}
    {M : ℕ}, 1 ≤ x → MetricSpaceCountablePolynomialDep ce c c' B x carrierInProof_13 Θ sc h η M →
    ResidueFamilyEstimates.TendstoNhdsCondition sc ∧ sc.e ≤ (sc.T ^ c')⁻¹ ∧ sc.T ≤ h * sc.T ∧ h * sc.T ≤ sc.lo ∧ sc.lo ≤ sc.Y ∧
      BoxShearEstimates.padicAlgCl c' carrierInProof_13 sc h η M ∧ FamilyOperations.ElimBoundHRData (h * sc.T ^ 2) sc.T sc.T⁻¹ ∧
      Θ ^ c' * ResidueFamilyEstimates.oneInProof sc 9 ≤ η ∧ Θ ^ c' ≤ sc.T ^ (1 / 10 ^ 5 : ℝ) ∧ sc.T ^ c' ≤ h := by
  intro c'
  refine ⟨c' + 20, fun ce hce => ⟨1000000 * (c' + 1), ?_⟩⟩
  intro B x carrierInProof_13 Θ sc h η M _hx s
  have hAddIdentity_126 : c' ≤ 1000000 * (c' + 1) := by omega
  have hTBound_2 : (100 : ℝ) ≤ sc.T := sc.tEqLeSelfPowLe
  have coefficientNormInProof : (1 : ℝ) ≤ sc.T := by linarith
  have hT0Impl : (0 : ℝ) < sc.T := by linarith
  have hΘ : (100 : ℝ) ≤ Θ := s.step.ge
  have hOneStrictBound_2 : (1 : ℝ) ≤ Θ := by linarith
  have hFrameIdentity_4 : (0 : ℝ) < Θ := by linarith
  have cardInProof_129 : (100 : ℝ) ≤ carrierInProof_13 := s.hLe_20
  have intermediateFieldInProof_131 : sc.T ^ (1000000 * (c' + 1)) ≤ h := s.isDedekindDomainNeIsIntegral.hPowLeH
  have hh1Impl : (1 : ℝ) ≤ h := (one_le_pow₀ coefficientNormInProof).trans intermediateFieldInProof_131
  have hMulEqOneLeMulOfOneLeOfOneLe : (1 : ℝ) ≤ h * sc.T := by nlinarith
  have hTleImpl : sc.T ≤ h * sc.T := by nlinarith
  have hpowImpl : ∀ m : ℕ, m ≤ 1000000 * (c' + 1) → Θ ^ m ≤ sc.T := fun m hm =>
    (pow_le_pow_right₀ hOneStrictBound_2 hm).trans s.step.pow_le
  have oneLeExpExp : ∀ k : ℕ, k ≠ 0 → k ≤ 1000000 * (c' + 1) → Θ ≤ sc.T ^ ((k : ℝ)⁻¹) := fun k hk hDetNeZero =>
    ThinPowRpowInvNatCastTheory.aLePow_8 hFrameIdentity_4.le hk (hpowImpl k hDetNeZero)
  have rowInProof_10 : Θ ≤ sc.T ^ (1 / 1000 : ℝ) := by
    rw [show (1 / 1000 : ℝ) = ((1000 : ℕ) : ℝ)⁻¹ by norm_num]
    exact oneLeExpExp 1000 (by norm_num) (by omega)
  have hValueNonneg_21 : 0 < η := s.hValuePos_2
  have hLe_80 : Θ⁻¹ ≤ η := by
    rw [inv_le_comm₀ hFrameIdentity_4 hValueNonneg_21]
    exact s.step.eta
  have hPowEqBy : (10 : ℝ) ^ 5000 ≤ sc.T := by
    calc (10 : ℝ) ^ 5000 = ((10 : ℝ) ^ 2) ^ 2500 := by rw [← pow_mul]
      _ = (100 : ℝ) ^ 2500 := by rw [show (10 : ℝ) ^ 2 = 100 by norm_num]
      _ ≤ Θ ^ 2500 := pow_le_pow_left₀ (by norm_num) hΘ 2500
      _ ≤ sc.T := hpowImpl 2500 (by omega)
  have he : ∀ k : ℕ, k ≤ ce → sc.e ≤ (sc.T ^ k)⁻¹ := fun k hk => by
    rw [s.isDedekindDomainNeIsIntegral.fderivEqElim]
    exact inv_anti₀ (pow_pos hT0Impl k) (pow_le_pow_right₀ coefficientNormInProof hk)
  have hByIdentity : ResidueFamilyEstimates.TendstoNhdsCondition sc := by
    refine ⟨hPowEqBy, ?_, ?_⟩
    · calc (sc.n : ℝ) * Real.log sc.Y ≤ carrierInProof_13 := s.oneLeMulOfOneLeOfOneLe
        _ ≤ Θ := s.hLe_14
        _ ≤ _ := rowInProof_10
    · rw [show (-20 : ℝ) = -((20 : ℕ) : ℝ) by norm_num, Real.rpow_neg hT0Impl.le, Real.rpow_natCast]
      exact he 20 (by omega)
  have hMulEqLeSelfPow_2 : h * sc.T ≤ sc.lo :=
    (le_self_pow₀ hMulEqOneLeMulOfOneLeOfOneLe (by omega : 1000000 * (c' + 1) ≠ 0)).trans s.isDedekindDomainNeIsIntegral.mulBoundInProof_2
  have hLogEqLeMulOfOneLeLeft : (h * sc.T) ^ c' ≤ (h * sc.T) ^ (1000000 * (c' + 1)) := pow_le_pow_right₀ hMulEqOneLeMulOfOneLeOfOneLe hAddIdentity_126
  have powLePowIffRightOfLtOne : (sc.T ^ (1000000 * (c' + 1)))⁻¹ ≤ (sc.T ^ c')⁻¹ :=
    inv_anti₀ (pow_pos hT0Impl c') (pow_le_pow_right₀ coefficientNormInProof hAddIdentity_126)
  have hn1 : (1 : ℝ) ≤ sc.n := by exact_mod_cast sc.nBound
  have hMaxEqBy_2 : BoxShearEstimates.padicAlgCl c' carrierInProof_13 sc h η M :=
    { subfieldIdentity_2 := hByIdentity
      addLeLog := he c' (by omega)
      hLe_13 := s.isDedekindDomainNeIsIntegral.hLe_13
      mulBoundInProof_2 := hLogEqLeMulOfOneLeLeft.trans s.isDedekindDomainNeIsIntegral.mulBoundInProof_2
      hPowBound := hLogEqLeMulOfOneLeLeft.trans s.isDedekindDomainNeIsIntegral.hPowBound
      realInProof_7 := s.isDedekindDomainNeIsIntegral.realInProof_7
      thin := fun P hP => by
        obtain ⟨h1, h2⟩ := s.isDedekindDomainNeIsIntegral.thin P hP
        refine ⟨h1, h2.trans ?_⟩
        exact mul_le_mul_of_nonneg_left (by linarith [powLePowIffRightOfLtOne]) (Nat.cast_nonneg _)
      powBoundInProof_17 := s.isDedekindDomainNeIsIntegral.powBoundInProof_17
      hPowBound_5 := hLogEqLeMulOfOneLeLeft.trans s.isDedekindDomainNeIsIntegral.hPowBound_5
      hPowBound_10 := (pow_le_pow_left₀ (by linarith) s.hLe_14 c').trans (hpowImpl c' hAddIdentity_126)
      maxBound := (pow_le_pow_right₀ coefficientNormInProof hAddIdentity_126).trans intermediateFieldInProof_131
      hCardLePow := s.step.names.trans rowInProof_10
      hValuePos_2 := hValueNonneg_21
      hLe_3 := s.hLe_3
      logBound_22 := (Real.log_le_log hT0Impl hTleImpl).trans s.hT
      hLogBound_13 := (le_mul_of_one_le_left (by linarith [sc.oneLeLog_8]) hn1).trans s.oneLeMulOfOneLeOfOneLe
      hLogBound_7 := s.oneLeMulOfOneLeOfOneLe
      hPowBound_8 := by
        rw [Real.rpow_neg hT0Impl.le]
        have h2 : Θ ≤ sc.T ^ (1 / 2 : ℝ) := by
          rw [show (1 / 2 : ℝ) = ((2 : ℕ) : ℝ)⁻¹ by norm_num]
          exact oneLeExpExp 2 (by norm_num) (by omega)
        exact (inv_anti₀ hFrameIdentity_4 h2).trans hLe_80
      hPowBound_16 := (pow_le_pow_right₀ (coefficientNormInProof.trans sc.maxBound) hAddIdentity_126).trans s.isDedekindDomainNeIsIntegral.hPowBound_15 }
  have hT2Impl : sc.T ≤ sc.T ^ 2 := le_self_pow₀ coefficientNormInProof (by norm_num)
  have hS1 : sc.T ≤ h * sc.T ^ 2 := hT2Impl.trans (le_mul_of_one_le_left (by positivity) hh1Impl)
  have subgroupInProof_18 : sc.T ^ 6 ≤ h := (pow_le_pow_right₀ coefficientNormInProof (by omega)).trans intermediateFieldInProof_131
  have invLeInv : FamilyOperations.ElimBoundHRData (h * sc.T ^ 2) sc.T sc.T⁻¹ :=
    { hPowLeS := hTBound_2.trans hS1
      hPowBound_6 := (pow_le_pow_right₀ (by norm_num) (by norm_num)).trans hPowEqBy
      hSBound := hS1
      hPowLeS_2 := by
        calc sc.T ^ 8 = sc.T ^ 6 * sc.T ^ 2 := by ring
          _ ≤ h * sc.T ^ 2 := mul_le_mul_of_nonneg_right subgroupInProof_18 (by positivity)
      hLe_9 := (one_div sc.T).le
      hOneBound := inv_le_one_of_one_le₀ coefficientNormInProof
      elimBound := ⟨sc.ω, by
        calc (h * sc.T ^ 2) ^ 140 ≤ (h ^ 2 * sc.T ^ 2) ^ 140 :=
              pow_le_pow_left₀ (mul_pos (by linarith) (pow_pos hT0Impl 2)).le
                (mul_le_mul_of_nonneg_right (le_self_pow₀ hh1Impl (by norm_num)) (by positivity)) 140
          _ = (h * sc.T) ^ 280 := by ring
          _ ≤ (h * sc.T) ^ (1000000 * (c' + 1)) := pow_le_pow_right₀ hMulEqOneLeMulOfOneLeOfOneLe (by omega)
          _ ≤ sc.ω.Λ := s.isDedekindDomainNeIsIntegral.hPowBound⟩ }
  have hA : Θ ^ (c' + 1) ≤ sc.T ^ (((19683 : ℕ) : ℝ)⁻¹) :=
    ThinPowRpowInvNatCastTheory.aLePow_8 (pow_nonneg hFrameIdentity_4.le _) (by norm_num)
      (by rw [← pow_mul]; exact hpowImpl _ (by omega))
  have realInProof_64 : Θ ^ c' * ResidueFamilyEstimates.oneInProof sc 9 ≤ η := by
    calc Θ ^ c' * ResidueFamilyEstimates.oneInProof sc 9 = Θ ^ c' * (sc.T ^ (((19683 : ℕ) : ℝ)⁻¹))⁻¹ := by
          rw [ResidueFamilyEstimates.oneInProof, Real.rpow_neg hT0Impl.le, show ((1 / 3 : ℝ) ^ 9) = ((19683 : ℕ) : ℝ)⁻¹ by norm_num]
      _ ≤ Θ ^ c' * (Θ ^ (c' + 1))⁻¹ :=
          mul_le_mul_of_nonneg_left (inv_anti₀ (pow_pos hFrameIdentity_4 _) hA) (pow_nonneg hFrameIdentity_4.le _)
      _ = Θ⁻¹ := by
          rw [pow_succ, mul_inv, ← mul_assoc, mul_inv_cancel₀ (pow_pos hFrameIdentity_4 c').ne', one_mul]
      _ ≤ η := hLe_80
  have hSqrtBound_4 : Θ ^ c' ≤ sc.T ^ (1 / 10 ^ 5 : ℝ) := by
    rw [show (1 / 10 ^ 5 : ℝ) = ((100000 : ℕ) : ℝ)⁻¹ by norm_num]
    exact ThinPowRpowInvNatCastTheory.aLePow_8 (pow_nonneg hFrameIdentity_4.le _) (by norm_num)
      (by rw [← pow_mul]; exact hpowImpl _ (by omega))
  exact ⟨hByIdentity, he c' (by omega), hTleImpl, hMulEqLeSelfPow_2, sc.logLe_2, hMaxEqBy_2, invLeInv, realInProof_64, hSqrtBound_4,
    (pow_le_pow_right₀ coefficientNormInProof hAddIdentity_126).trans intermediateFieldInProof_131⟩

end ArtinLSeries.CutOutInWeightImpl.SubringCondition_2
