module

public import P.ResidueBoxFamilies.RampProfiles.PowLeThin
public import P.ResidueBoxFamilies.ResidueFamilyEstimates.EtaleCoordinatesCondition
public import P.ResidueBoxFamilies.ProductApproximation.ULeLog2

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace ArtinLSeries.RampProfiles.NEqSqrtTheory

open ZeroFreeHalfPlane ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction ArtinLSeries.FamilyOperations ArtinLSeries.BoxShearEstimates ArtinLSeries.FilterExpCondition ArtinLSeries.RampProfiles

open Classical

set_option maxHeartbeats 800000 in
theorem qLePow (hH : NeZeroMeasurableConditionCondition) : ∀ c₀ : ℕ, ∃ naturalInProof_34 : ℕ, ∀ ce : ℕ, naturalInProof_34 ≤ ce → ∃ c₁ : ℕ, ∀ c : ℕ, c₁ ≤ c →
    ∀ (Θ B x : ℝ) (w : PairMemDomUpperData) (sc : UltrafilterTendstoAtTopRepData) (h η : ℝ) (n m : ℕ) (τ : Type) [Fintype τ] (M N e : ℕ) (P : τ → MatrixInProof)
      (E : τ → ℕ) (U : ℝ),
    MatrixNEqStepPowLeData ce c Θ B x sc h η n m τ M N e P E U →
    (∀ α, Nonempty (w.AtTopMeasureCondition sc (2 ^ E α) ((P α).of_applyInProof h η))) ∧
      (∀ α, ((2 ^ E α : ℕ) : ℝ) * (h * sc.T) ^ c₀ ≤ ((2 ^ (E α + 2 * sc.n) : ℕ) : ℝ)) ∧
      (∀ α, Real.log ((2 ^ (E α + 2 * sc.n) : ℕ) : ℝ) + e * Real.log 2 ≤ sc.T / 2) ∧
      (∀ α (Q : ℕ) [NeZero Q], 2 ^ (E α + 2 * sc.n) ≤ Q → Q ≤ 2 ^ (E α + 2 * sc.n) * 2 ^ E α →
        Nonempty (w.AtTopMeasureCondition sc Q ((P α).of_applyInProof h η))) ∧
      (∀ α, ((2 ^ E α : ℕ) : ℝ) * sc.T ^ 10 ≤ ((2 ^ (E α + 2 * sc.n) : ℕ) : ℝ) ∧
        3 * sc.n * Real.log sc.Y ≤ Real.log ((2 ^ (E α + 2 * sc.n) : ℕ) : ℝ) ∧
        Real.log ((2 ^ (E α + 2 * sc.n) : ℕ) : ℝ) ≤ U - 10 * Real.log sc.T ∧
        Real.log ((2 ^ (E α + 2 * sc.n) : ℕ) : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ)) ∧
      (∀ α, Real.log ((2 ^ E α : ℕ) : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ)) ∧
      (5 : ℝ) ^ sc.n * sc.T ^ c₀ ≤ 2 ^ (5 * sc.n) ∧
      (∀ α, (2 : ℝ) ^ (5 * sc.n) * (h * sc.T) ^ (2 * c₀) ≤ 2 ^ E α) ∧
      ∀ α, ∃ ζ' : NeZeroFamZModCellData w sc (2 ^ (5 * sc.n)) ((P α).of_applyInProof h η), ResidueFamilyEstimates.NeZeroSubmoduleZModData ζ' := by
  intro c₀
  obtain ⟨hSide_6, hR⟩ := artinLSeriesGtOfApply c₀
  obtain ⟨hScIdentity_24, hL⟩ := ArtinLSeries.BoxShearEstimates.uLeLog_2 hH
  refine ⟨max hSide_6 hScIdentity_24, fun ce hce => ?_⟩
  obtain ⟨matrixInProof_11, hcR⟩ := hR ce (le_of_max_le_left hce)
  obtain ⟨cS, hcSImpl⟩ := hL ce (le_of_max_le_right hce)
  refine ⟨max (max matrixInProof_11 cS) (2 * c₀ + 3000), ?_⟩
  intro c hc Θ B x w sc h η n m τ _ M N e P E U hN
  have hMatrixEqLeTrans_3 : matrixInProof_11 ≤ c := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hc
  have hLeTransIdentity_17 : cS ≤ c := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hc
  have hc0 : 2 * c₀ + 3000 ≤ c := le_trans (le_max_right _ _) hc
  have hPowEqInjective : 0 < η := hN.step.subringMembershipIdentity
  have hLe_71 : η ≤ 1 / 10000 := hN.step.arithmeticPos
  have hTBound_2 : (100 : ℝ) ≤ sc.T := sc.tEqLeSelfPowLe
  have hT0Impl : (0 : ℝ) < sc.T := by linarith
  have hh1Impl : (1 : ℝ) ≤ h := (one_le_pow₀ (by linarith : (1 : ℝ) ≤ sc.T)).trans hN.isDedekindDomainNeIsIntegral.hPowLeH
  have listHeightLog : 0 < h := by linarith
  have hByIdentity : ResidueFamilyEstimates.TendstoNhdsCondition sc :=
    (hcR c hMatrixEqLeTrans_3 Θ B x w sc h η n m τ M N e P E U listHeightLog hPowEqInjective (by linarith) hN).1
  have hn := hN.n_eq
  subst hn
  have hc1 : 1 ≤ c := by omega
  have hLe_50 : (100 : ℝ) ≤ Θ := hN.step.ge
  have hOneStrictBound_2 : (1 : ℝ) ≤ Θ := by linarith
  have hPowLeT : Θ ^ 3000 ≤ sc.T := (pow_le_pow_right₀ hOneStrictBound_2 (by omega)).trans hN.step.pow_le
  have hTBound_3 : Θ ^ 2 ≤ sc.T := (pow_le_pow_right₀ hOneStrictBound_2 (by norm_num)).trans hPowLeT
  have hPowBound_3 : 100 * Θ ≤ sc.T := by nlinarith
  have hSBound_6 : Θ ^ 3 ≤ sc.T ^ (1 / 1000 : ℝ) := by
    calc Θ ^ 3 = ((Θ ^ 3) ^ 1000) ^ (((1000 : ℕ) : ℝ)⁻¹) :=
          (Real.pow_rpow_inv_natCast (by positivity) (by norm_num)).symm
      _ ≤ sc.T ^ (((1000 : ℕ) : ℝ)⁻¹) :=
          Real.rpow_le_rpow (by positivity) (by rw [← pow_mul]; exact hPowLeT) (by positivity)
      _ = sc.T ^ (1 / 1000 : ℝ) := by norm_num
  have hPowIdentity_556 : 10000 * Θ ≤ sc.T ^ (1 / 1000 : ℝ) := by nlinarith
  have hLtOfMulLtMulLeft : sc.lo ≤ sc.Y := by
    obtain ⟨p0, hp0⟩ : sc.ω.S.Nonempty := by
      by_contra hNeInProof
      rw [Finset.not_nonempty_iff_eq_empty] at hNeInProof
      have h1 := sc.ω.expLeAdd
      rw [hNeInProof, Finset.sum_empty] at h1
      norm_num at h1
    exact (sc.existsComputableEffectiveCase p0 hp0).1.trans (sc.existsComputableEffectiveCase p0 hp0).2
  have hMulEqOneLeMulOfOneLeOfOneLe : sc.T ≤ h * sc.T := by nlinarith
  have hLogEqLeMulOfOneLeLeft : h * sc.T ≤ (h * sc.T) ^ c := le_self_pow₀ (by linarith) (by omega)
  have hTY : sc.T ≤ sc.Y := hMulEqOneLeMulOfOneLeOfOneLe.trans (hLogEqLeMulOfOneLeLeft.trans (hN.isDedekindDomainNeIsIntegral.mulBoundInProof_2.trans hLtOfMulLtMulLeft))
  have hY0Impl : 0 < sc.Y := by linarith
  have hSubalgebraEqLeTrans_5 : 0 < h * sc.T := by linarith
  have hl2Impl := Real.log_two_gt_d9
  have hLogEqLogNonneg := Real.log_two_lt_d9
  have hLogEqLogNonneg_62 : 0 ≤ Real.log sc.T := Real.log_nonneg (by linarith)
  have hLogEqLogLeLog_37 : Real.log sc.T ≤ Real.log (h * sc.T) := Real.log_le_log hT0Impl hMulEqOneLeMulOfOneLeOfOneLe
  have logDiscr_22 := hN.step.hT
  have hLogBound_48 : 2 * Real.log 2 ≤ Real.log sc.Y := by
    have e4 : Real.log 4 = 2 * Real.log 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; norm_num
    rw [← e4]
    exact Real.log_le_log (by norm_num) (by linarith)
  have hn0Impl : (0 : ℝ) ≤ sc.n := Nat.cast_nonneg _
  have logInProof_151 := hN.step.oneLeMulOfOneLeOfOneLe
  have hLogEqMulLeMulOfNonnegLeft_8 : (sc.n : ℝ) * (2 * Real.log 2) ≤ sc.n * Real.log sc.Y := mul_le_mul_of_nonneg_left hLogBound_48 hn0Impl
  have hAddBound_43 : (sc.n : ℝ) ≤ 2 * (sc.n * Real.log 2) := by nlinarith
  have hLogIdentity_340 : (c : ℝ) * Real.log (h * sc.T) ≤ sc.n := hN.hLogLeN
  have hCoeffEqPosOfNeZero : ((2 * c₀ + 3000 : ℕ) : ℝ) ≤ c := by exact_mod_cast hc0
  push_cast at hCoeffEqPosOfNeZero
  have hLogIdentity_287 : (2 * c₀ + 3000 : ℝ) * Real.log (h * sc.T) ≤ c * Real.log (h * sc.T) :=
    mul_le_mul_of_nonneg_right hCoeffEqPosOfNeZero (hLogEqLogNonneg_62.trans hLogEqLogLeLog_37)
  have hLeMaxOfLeLeft : (cS : ℝ) ≤ c := by exact_mod_cast hLeTransIdentity_17
  have hLogIdentity_258 : (cS : ℝ) * Real.log sc.T ≤ c * Real.log (h * sc.T) :=
    (mul_le_mul_of_nonneg_right hLeMaxOfLeLeft hLogEqLogNonneg_62).trans (mul_le_mul_of_nonneg_left hLogEqLogLeLog_37 (by positivity))
  have hLogIdentity_401 : (c₀ : ℝ) * Real.log sc.T ≤ c₀ * Real.log (h * sc.T) :=
    mul_le_mul_of_nonneg_left hLogEqLogLeLog_37 (by positivity)
  have differentiableOnEqExp : ∀ k : ℕ, Real.log (((2 ^ k : ℕ) : ℝ)) = k * Real.log 2 := by
    intro k
    push_cast
    rw [Real.log_pow]
  have hLogEqBy_72 : ∀ α, 3 * sc.n * Real.log sc.Y + c * Real.log (h * sc.T) ≤ E α * Real.log 2 := by
    intro α
    have h1 := Real.log_le_log (by positivity) (hN.hPowBound_44 α)
    rw [Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow, Real.log_pow] at h1
    push_cast at h1
    linarith
  have hEle : ∀ α, (E α : ℝ) * Real.log 2 ≤ Θ := by
    intro α
    have h1 : (E α : ℝ) ≤ e := by exact_mod_cast hN.ackBound_10 α
    nlinarith [hN.hLogBound_30]
  have hU := hN.arithmeticAllDegreesFormLe
  have hexpImpl : Real.exp η ≤ 101 / 100 := by
    have h1 := Real.add_one_le_exp (-η)
    have h2 : Real.exp η * Real.exp (-η) = 1 := by rw [← Real.exp_add]; simp
    have h3 := Real.exp_pos η
    have h4 : Real.exp η * (-η + 1) ≤ Real.exp η * Real.exp (-η) :=
      mul_le_mul_of_nonneg_left h1 h3.le
    linarith [mul_le_mul_of_nonneg_right hLe_71 h3.le]
  have hLogEqLogLtLog : 0 < Real.log 1.8 := Real.log_pos (by norm_num)
  have hLogEqLogNonneg_24 : Real.log 1.8 ≤ 1.8 - 1 := Real.log_le_sub_one_of_pos (by norm_num)
  have hk1Impl : ((logInProof_3 η : ℤ) : ℝ) < Real.log 1.8 / η + 1 := by
    rw [logInProof_3]; exact Int.ceil_lt_add_one _
  have hk1' : Real.log 1.8 / η ≤ ((logInProof_3 η : ℤ) : ℝ) := by rw [logInProof_3]; exact Int.le_ceil _
  have hMulEqMulNegOfNegOfPos : ((logInProof_3 η : ℤ) : ℝ) * η ≤ Real.log 1.8 + η := by
    have h1 := mul_lt_mul_of_pos_right hk1Impl hPowEqInjective
    have e1 : (Real.log 1.8 / η + 1) * η = Real.log 1.8 + η := by field_simp
    linarith
  have hkInProof : (0 : ℝ) < ((logInProof_3 η : ℤ) : ℝ) := lt_of_lt_of_le (div_pos hLogEqLogLtLog hPowEqInjective) hk1'
  have hLogEqBy_27 : (0 : ℤ) ≤ logInProof_3 η := by
    have : (0 : ℤ) < logInProof_3 η := by exact_mod_cast hkInProof
    omega
  have hExpEqBy_13 : Real.exp (((logInProof_3 η : ℤ) : ℝ) * η) ≤ 1.8 * (101 / 100) := by
    calc Real.exp (((logInProof_3 η : ℤ) : ℝ) * η) ≤ Real.exp (Real.log 1.8 + η) := Real.exp_le_exp.mpr hMulEqMulNegOfNegOfPos
      _ = 1.8 * Real.exp η := by rw [Real.exp_add, Real.exp_log (by norm_num)]
      _ ≤ 1.8 * (101 / 100) := by linarith
  have hAddLeLog : ((logInProof_3 η : ℤ) : ℝ) ≤ Θ + 1 := by
    have h1 : Real.log 1.8 / η ≤ η⁻¹ := by
      rw [div_eq_mul_inv]
      exact mul_le_of_le_one_left (inv_nonneg.mpr hPowEqInjective.le) (by linarith)
    linarith [hN.step.eta]
  have hm : m ≤ sc.n := by exact_mod_cast hN.natAbsLeSubgroup
  have hsup := hcSImpl c hLeTransIdentity_17 B x w sc h η m 0 (logInProof_3 η)
    (((sc.n : ℝ) + 2) * Real.log sc.Y + cS * Real.log sc.T) (sc.T / 4) hN.isDedekindDomainNeIsIntegral hByIdentity hPowEqInjective (by linarith) hLogEqBy_27
    (by simp only [Int.cast_zero, sub_zero]; linarith)
    (by simp only [Int.cast_zero, zero_mul, neg_zero, Real.exp_zero]; linarith)
    (by simp only [Int.cast_zero, zero_mul, Real.exp_zero, mul_one]; exact hN.isDedekindDomainNeIsIntegral.hLe_13)
    (hExpEqBy_13.trans (by linarith))
    (by simp only [sub_zero]; linarith)
    hm le_rfl le_rfl
  have hlo : ∀ α, ((sc.n : ℝ) + 2) * Real.log sc.Y + cS * Real.log sc.T ≤ E α * Real.log 2 := by
    intro α
    have h1 := hLogEqBy_72 α
    have hn2 : (2 : ℝ) ≤ sc.n := by exact_mod_cast hN.step.hNBound
    have h2 : ((sc.n : ℝ) + 2) * Real.log sc.Y ≤ 3 * sc.n * Real.log sc.Y :=
      mul_le_mul_of_nonneg_right (by linarith) (by linarith)
    linarith
  have hLBound : Real.log 5 ≤ 3 * Real.log 2 := by
    have e8 : Real.log 8 = 3 * Real.log 2 := by
      rw [show (8 : ℝ) = 2 ^ 3 by norm_num, Real.log_pow]; norm_num
    rw [← e8]
    exact Real.log_le_log (by norm_num) (by norm_num)
  have hLogEqLogNonneg_46 : 0 ≤ Real.log 5 := Real.log_nonneg (by norm_num)
  have hm' : (m : ℝ) ≤ sc.n := hN.natAbsLeSubgroup
  have hLogIdentity_339 : (m : ℝ) * Real.log 5 ≤ sc.n * (3 * Real.log 2) :=
    mul_le_mul hm' hLBound hLogEqLogNonneg_46 hn0Impl
  have hLogIdentity_394 : 0 ≤ Real.log (h * sc.T) := hLogEqLogNonneg_62.trans hLogEqLogLeLog_37
  have hLogEqMulNonneg_36 : 0 ≤ (c₀ : ℝ) * Real.log (h * sc.T) := mul_nonneg (by positivity) hLogIdentity_394
  have hLogEqMulNonneg_24 : 0 ≤ (sc.n : ℝ) * Real.log 2 := mul_nonneg hn0Impl (by linarith)
  have hLogIdentity_362 : 2 * ((sc.n : ℝ) * Real.log 2) ≤ Θ := by linarith
  have hLogEqMulLeMulOfNonnegLeft_10 : (sc.n : ℝ) * Real.log 5 ≤ sc.n * (3 * Real.log 2) := mul_le_mul_of_nonneg_left hLBound hn0Impl
  have h2n : (h * sc.T) ^ c₀ ≤ (2 : ℝ) ^ (2 * sc.n) := by
    rw [← Real.log_le_log_iff (pow_pos hSubalgebraEqLeTrans_5 _) (by positivity), Real.log_pow, Real.log_pow]
    push_cast
    linarith
  have hPowEqBy_794 : sc.T ^ 10 ≤ (2 : ℝ) ^ (2 * sc.n) := by
    rw [← Real.log_le_log_iff (pow_pos hT0Impl _) (by positivity), Real.log_pow, Real.log_pow]
    push_cast
    linarith
  have hz1Impl : (m : ℝ) * Real.log 5 + cS * Real.log sc.T ≤ Real.log (((2 ^ (5 * sc.n) : ℕ) : ℝ)) := by
    rw [differentiableOnEqExp, Nat.cast_mul, Nat.cast_ofNat]
    linarith only [hLogIdentity_339, hLogIdentity_258, hLogIdentity_340, hAddBound_43]
  have hz2 : Real.log (((2 ^ (5 * sc.n) : ℕ) : ℝ)) ≤ sc.T / 4 := by
    rw [differentiableOnEqExp, Nat.cast_mul, Nat.cast_ofNat]
    linarith only [hLogIdentity_362, hPowBound_3, hLe_50]
  refine ⟨fun α => ?_, fun α => ?_, fun α => ?_, fun α Q _ hQ1Impl hQ2Impl => ?_, fun α => ⟨?_, ?_, ?_, ?_⟩,
    fun α => ?_, ?_, fun α => ?_, fun α => ?_⟩
  ·
    refine (hsup (P α) (hN.logInProof_80 α)).1 (2 ^ E α) ?_ ?_
    · rw [differentiableOnEqExp]; exact hlo α
    · rw [differentiableOnEqExp]; linarith [hEle α]
  · push_cast
    rw [pow_add]
    exact mul_le_mul_of_nonneg_left h2n (by positivity)
  · rw [differentiableOnEqExp]
    push_cast
    linarith [hEle α, hN.hLogBound_30]
  · have hQPos : (0 : ℝ) < Q := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne Q)
    have hScIdentity_5 : Real.log ((2 ^ (E α + 2 * sc.n) : ℕ) : ℝ) ≤ Real.log Q :=
      Real.log_le_log (by positivity) (by exact_mod_cast hQ1Impl)
    have hhi : Real.log Q ≤ Real.log  ((2 ^ (E α + 2 * sc.n + E α) : ℕ) : ℝ) :=
      Real.log_le_log hQPos (by rw [pow_add]; exact_mod_cast hQ2Impl)
    rw [differentiableOnEqExp] at hScIdentity_5 hhi
    push_cast at hScIdentity_5 hhi
    refine (hsup (P α) (hN.logInProof_80 α)).1 Q ?_ ?_
    · linarith [hlo α]
    · linarith [hEle α]
  · push_cast
    rw [pow_add]
    exact mul_le_mul_of_nonneg_left hPowEqBy_794 (by positivity)
  · rw [differentiableOnEqExp]; push_cast; linarith [hLogEqBy_72 α]
  · rw [differentiableOnEqExp]; push_cast; linarith [hEle α]
  · rw [differentiableOnEqExp]; push_cast; linarith [hEle α]
  · rw [differentiableOnEqExp]; linarith [hEle α]
  · rw [← Real.log_le_log_iff (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
      Real.log_pow, Real.log_pow, Real.log_pow]
    push_cast
    linarith only [hLogEqMulLeMulOfNonnegLeft_10, hLogIdentity_401, hLogIdentity_287, hLogIdentity_340, hAddBound_43, hLogEqMulNonneg_36, hLogIdentity_394]
  · rw [← Real.log_le_log_iff (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
      Real.log_pow, Real.log_pow, Real.log_pow]
    push_cast
    linarith only [hLogEqBy_72 α, hLogEqMulLeMulOfNonnegLeft_8, hLogIdentity_287, hLogEqMulNonneg_36, hLogIdentity_394, hLogEqMulNonneg_24]
  · exact (hsup (P α) (hN.logInProof_80 α)).2 (2 ^ (5 * sc.n)) hz1Impl hz2

end ArtinLSeries.RampProfiles.NEqSqrtTheory
