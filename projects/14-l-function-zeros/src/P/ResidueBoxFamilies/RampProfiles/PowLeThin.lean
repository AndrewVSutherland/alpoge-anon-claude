module

public import P.ResidueBoxFamilies.RampProfiles.NeZeroMatrixSubringBoxData
public import P.ResidueBoxFamilies.RampProfiles.ThinNEq
public import P.ResidueBoxFamilies.RampProfiles.AddBoundThinThinData
public import P.ResidueBoxFamilies.RampProfiles.ArtinLSeriesCondition
public import P.BoxTileEstimates.ModulusFrames.Frame
public import P.ResidueBoxFamilies.ProductApproximation.ExpToNat
public import P.ResidueBoxFamilies.ResidueFamilyEstimates.EtaleCoordinatesCondition

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace ArtinLSeries.RampProfiles.NEqSqrtTheory

open ZeroFreeHalfPlane ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction ArtinLSeries.FamilyOperations ArtinLSeries.BoxShearEstimates ArtinLSeries.FilterExpCondition ArtinLSeries.RampProfiles

open Classical

structure MatrixNEqStepPowLeData (ce c : ℕ) (Θ B x : ℝ) (sc : UltrafilterTendstoAtTopRepData) (h η : ℝ) (n m : ℕ) (τ : Type) [Fintype τ] (M N e : ℕ)
    (P : τ → MatrixInProof) (E : τ → ℕ) (U : ℝ) : Prop where
  isDedekindDomainNeIsIntegral : RpowLeRpowOfExponentLeRpowOneTheory.AddBoundThinThinData ce c B x sc h
  n_eq : sc.n = n
  step : PowLeNamesEtaBoxData c Θ sc h η M
  nonempty : Nonempty τ
  card_le : (Fintype.card τ : ℝ) ≤ 2 * Θ
  posCardLe : Θ ^ 25 ≤ N
  expBound_3 : (N : ℝ) ≤ sc.T ^ (1 / 2000 : ℝ)
  natAbsLeSubgroup : (m : ℝ) ≤ n
  logInProof_80 : ∀ α, (P α).SubringLamCondition m 0 (logInProof_3 η)
  ackBound_10 : ∀ α, E α ≤ e
  hPowBound_44 : ∀ α, sc.Y ^ (3 * sc.n) * (h * sc.T) ^ c ≤ 2 ^ E α
  hLogBound_30 : e * Real.log 2 ≤ Θ
  hLogBound_29 : η ≤ (e * Real.log 2) ^ (-3 : ℝ)
  hLogLeN : c * Real.log (h * sc.T) ≤ n
  arithmeticAllDegreesFormLe : sc.T ^ (1 / 1000 : ℝ) / 10 ≤ U

namespace AbsExpSubOneSubIdLeCeilNonnegTheory

theorem logBound_674 (sc : UltrafilterTendstoAtTopRepData) : (7 : ℝ) ≤ sc.Y ∧ 1 ≤ Real.log sc.Y := by
  have hY : (7 : ℝ) ≤ sc.Y := by
    obtain ⟨P₀, hP₀⟩ : sc.ω.S.Nonempty := by
      by_contra hNeInProof
      rw [Finset.not_nonempty_iff_eq_empty] at hNeInProof
      have h1 := sc.ω.expLeAdd
      rw [hNeInProof, Finset.sum_empty] at h1
      norm_num at h1
    have h7 : (7 : ℝ) ≤ ((P₀ : ℕ) : ℝ) := by exact_mod_cast sc.ω.naturalInProof P₀ hP₀
    exact h7.trans (sc.existsComputableEffectiveCase P₀ hP₀).2
  refine ⟨hY, ?_⟩
  rw [Real.le_log_iff_exp_le (by linarith)]
  have := Real.exp_one_lt_d9
  linarith

theorem xLePow_20 {X : ℝ} (hX : 1 ≤ X) : ∃ k : ℕ, X ≤ (2 : ℝ) ^ k ∧ (2 : ℝ) ^ k ≤ 2 * X := by
  have hex : ∃ k : ℕ, X ≤ (2 : ℝ) ^ k := by
    obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt X (by norm_num : (1 : ℝ) < 2)
    exact ⟨k, hk.le⟩
  refine ⟨Nat.find hex, Nat.find_spec hex, ?_⟩
  rcases hk : Nat.find hex with _ | j
  · rw [pow_zero]
    linarith
  · have hlt : (2 : ℝ) ^ j < X := not_le.mp (Nat.find_min hex (by omega))
    rw [pow_succ]
    linarith

theorem logBound_199 {h η Θ : ℝ} (hh : 0 < h) (hη : 0 < η) (existsCongr : η ≤ 1 / 50) (hΘ : 100 ≤ Θ) (hLe_65 : η⁻¹ ≤ Θ) :
    (MeasurableCeilLtSelfPowTheory.expToNat hh hη existsCongr 0 (logInProof_3 η)).β = h ∧
      ((MeasurableCeilLtSelfPowTheory.expToNat hh hη existsCongr 0 (logInProof_3 η)).K : ℝ) ≤ Θ ∧
      Real.exp ((MeasurableCeilLtSelfPowTheory.expToNat hh hη existsCongr 0 (logInProof_3 η)).K * (MeasurableCeilLtSelfPowTheory.expToNat hh hη existsCongr 0 (logInProof_3 η)).η)
        ≤ 2 := by
  set g := MeasurableCeilLtSelfPowTheory.expToNat hh hη existsCongr 0 (logInProof_3 η) with hg
  have hβ : g.β = h := by
    show h * Real.exp (((0 : ℤ) : ℝ) * η) = h
    simp
  have hLogEqLogLtLog : 0 < Real.log 1.8 := Real.log_pos (by norm_num)
  have hLogEqLogNonneg_24 : Real.log 1.8 ≤ 0.8 := by
    have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 1.8)
    linarith
  have hPowDistinct : (0 : ℤ) ≤ logInProof_3 η - 0 := by
    rw [sub_zero]
    exact Int.ceil_nonneg (div_nonneg hLogEqLogLtLog.le hη.le)
  have hSubgroupBound : ((g.K : ℕ) : ℤ) = logInProof_3 η := by
    show (((logInProof_3 η - 0).toNat : ℕ) : ℤ) = _
    rw [Int.toNat_of_nonneg hPowDistinct, sub_zero]
  have hMulDistinct_2 : (g.K : ℝ) = ((logInProof_3 η : ℤ) : ℝ) := by
    have h2 : ((g.K : ℕ) : ℝ) = (((g.K : ℕ) : ℤ) : ℝ) := by norm_cast
    rw [h2, hSubgroupBound]
  have hK1 : (g.K : ℝ) ≤ Real.log 1.8 / η + 1 := by
    rw [hMulDistinct_2]
    exact (Int.ceil_lt_add_one _).le
  have expInProof_150 : (g.K : ℝ) * η ≤ Real.log 1.8 + η := by
    have := mul_le_mul_of_nonneg_right hK1 hη.le
    rw [add_mul, div_mul_cancel₀ _ hη.ne', one_mul] at this
    exact this
  have hPowEqBy_32 : (g.K : ℝ) ≤ Θ := by
    have h1 : Real.log 1.8 / η = Real.log 1.8 * η⁻¹ := div_eq_mul_inv _ _
    have h2 := mul_le_mul hLogEqLogNonneg_24 hLe_65 (inv_nonneg.2 hη.le) (by norm_num)
    linarith
  have hExpEqBy_51 : Real.exp (1 / 50) ≤ 10 / 9 := by
    have h1 := Real.abs_exp_sub_one_sub_id_le (x := 1 / 50) (by rw [abs_of_pos (by norm_num)]; norm_num)
    linarith [(abs_le.1 h1).2]
  refine ⟨hβ, hPowEqBy_32, ?_⟩
  show Real.exp ((g.K : ℝ) * η) ≤ 2
  have h1 : Real.exp ((g.K : ℝ) * η) ≤ Real.exp (Real.log 1.8 + η) := Real.exp_le_exp.2 expInProof_150
  rw [Real.exp_add, Real.exp_log (by norm_num)] at h1
  have h2 : Real.exp η ≤ Real.exp (1 / 50) := Real.exp_le_exp.2 existsCongr
  linarith

theorem subfieldIdentity_2 {ce c : ℕ} {Θ B x : ℝ} {sc : UltrafilterTendstoAtTopRepData} {h η : ℝ} {n m : ℕ} {τ : Type} [Fintype τ] {M N e : ℕ}
    {P : τ → MatrixInProof} {E : τ → ℕ} {U : ℝ} (hce : 20 ≤ ce) (hc : 2500 ≤ c)
    (H : MatrixNEqStepPowLeData ce c Θ B x sc h η n m τ M N e P E U) : ResidueFamilyEstimates.TendstoNhdsCondition sc := by
  have coefficientNormInProof : (1 : ℝ) ≤ sc.T := le_trans (by norm_num) sc.tEqLeSelfPowLe
  have hΘ : (100 : ℝ) ≤ Θ := H.step.ge
  have hOneStrictBound_2 : (1 : ℝ) ≤ Θ := by linarith
  have hpowImpl : Θ ^ c ≤ sc.T := H.step.pow_le
  refine ⟨?_, ?_, ?_⟩
  · have h1 : (10 : ℝ) ^ 5000 = ((10 : ℝ) ^ 2) ^ 2500 := by rw [← pow_mul]
    rw [h1]
    have h2 : ((10 : ℝ) ^ 2) ^ 2500 ≤ Θ ^ 2500 :=
      pow_le_pow_left₀ (by norm_num) (by norm_num; linarith) 2500
    exact h2.trans ((pow_le_pow_right₀ hOneStrictBound_2 hc).trans hpowImpl)
  · have h1 : Θ ^ (1000 : ℕ) ≤ sc.T := (pow_le_pow_right₀ hOneStrictBound_2 (by omega)).trans hpowImpl
    have h2 := Real.rpow_le_rpow (by positivity) h1 (by norm_num : (0 : ℝ) ≤ 1 / 1000)
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)] at h2
    norm_num at h2
    exact H.step.oneLeMulOfOneLeOfOneLe.trans h2
  · rw [H.isDedekindDomainNeIsIntegral.fderivEqElim, show (-20 : ℝ) = -((20 : ℕ) : ℝ) by norm_num, Real.rpow_neg (by positivity),
      Real.rpow_natCast]
    exact inv_anti₀ (by positivity) (pow_le_pow_right₀ coefficientNormInProof hce)

theorem mid {c₀ ce c : ℕ} {Θ B x : ℝ} {sc : UltrafilterTendstoAtTopRepData} {h η : ℝ} {n m : ℕ} {τ : Type} [Fintype τ] {M N e : ℕ}
    {P : τ → MatrixInProof} {E : τ → ℕ} {U : ℝ} (hh : 0 < h) (hη : 0 < η) (existsCongr : η ≤ 1 / 50) (hce : c₀ ≤ ce)
    (hc : 2 * c₀ + 3000 ≤ c) (H : MatrixNEqStepPowLeData ce c Θ B x sc h η n m τ M N e P E U) :
    ArtinLSeries.SubmoduleSubmoduleConditionCondition c₀ sc (MeasurableCeilLtSelfPowTheory.expToNat hh hη existsCongr 0 (logInProof_3 η)) (2 * Θ) (e * Real.log 2) := by
  have hcc : c₀ ≤ c := by omega
  have coefficientNormInProof : (1 : ℝ) ≤ sc.T := le_trans (by norm_num) sc.tEqLeSelfPowLe
  have hΘ : (100 : ℝ) ≤ Θ := H.step.ge
  have hOneStrictBound_2 : (1 : ℝ) ≤ Θ := by linarith
  have hPowBound_3 : Θ ≤ sc.T := le_trans (le_self_pow₀ hOneStrictBound_2 (by omega)) H.step.pow_le
  have hh1Impl : (1 : ℝ) ≤ h := (one_le_pow₀ coefficientNormInProof).trans H.isDedekindDomainNeIsIntegral.hPowLeH
  have hhT : (1 : ℝ) ≤ h * sc.T := by nlinarith
  obtain ⟨hβ, hPowEqBy_32, hExpEqExpLeExp⟩ := logBound_199 hh hη existsCongr hΘ H.step.eta
  set g := MeasurableCeilLtSelfPowTheory.expToNat hh hη existsCongr 0 (logInProof_3 η) with hg
  have hContinuousEqContinuousCircleMap : (sc.T ^ c)⁻¹ ≤ (sc.T ^ c₀)⁻¹ := inv_anti₀ (by positivity) (pow_le_pow_right₀ coefficientNormInProof hcc)
  have hAddLeFoldl : ParWidthFactorialBoundTestData c₀ sc g := by
    show (_ ∧ _) ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _
    refine ⟨⟨?_, ?_⟩, hPowEqBy_32.trans hPowBound_3, hExpEqExpLeExp.trans (by linarith [sc.tEqLeSelfPowLe]), ?_, ?_, ?_, H.isDedekindDomainNeIsIntegral.realInProof_7,
      fun Q hQ => ⟨(H.isDedekindDomainNeIsIntegral.thin Q hQ).1, (H.isDedekindDomainNeIsIntegral.thin Q hQ).2.trans ?_⟩, H.isDedekindDomainNeIsIntegral.powBoundInProof_17⟩
    · rw [H.isDedekindDomainNeIsIntegral.fderivEqElim]
      exact inv_anti₀ (by positivity) (pow_le_pow_right₀ coefficientNormInProof hce)
    · rw [hβ]
      exact H.isDedekindDomainNeIsIntegral.hLe_13
    · rw [hβ]
      exact (pow_le_pow_right₀ coefficientNormInProof hcc).trans H.isDedekindDomainNeIsIntegral.hPowLeH
    · rw [hβ]
      exact (pow_le_pow_right₀ hhT hcc).trans H.isDedekindDomainNeIsIntegral.mulBoundInProof_2
    · rw [hβ]
      exact (pow_le_pow_right₀ hhT hcc).trans H.isDedekindDomainNeIsIntegral.hPowBound
    · exact mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg _)
  obtain ⟨hPowEqPowLtOne, hLogBound_41⟩ := logBound_674 sc
  have hY0Impl : 0 < sc.Y := by linarith
  have hLogBound_37 : 1 ≤ Real.log (h * sc.T) := by
    rw [Real.le_log_iff_exp_le (by linarith)]
    have := Real.exp_one_lt_d9
    have : (100 : ℝ) ≤ h * sc.T := by nlinarith [sc.tEqLeSelfPowLe]
    linarith
  obtain ⟨α₀⟩ := H.nonempty
  have hz : 3 * sc.n * Real.log sc.Y + c * Real.log (h * sc.T) ≤ e * Real.log 2 := by
    have h1 := H.hPowBound_44 α₀
    have h2 : (2 : ℝ) ^ E α₀ ≤ 2 ^ e := pow_le_pow_right₀ (by norm_num) (H.ackBound_10 α₀)
    have h3 := Real.log_le_log (mul_pos (pow_pos hY0Impl _) (pow_pos (by linarith) _)) (h1.trans h2)
    rw [Real.log_mul (pow_pos hY0Impl _).ne' (pow_pos (by linarith) _).ne', Real.log_pow, Real.log_pow,
      Real.log_pow] at h3
    push_cast at h3
    linarith
  have hLeTransIdentity_13 : (100 : ℝ) ≤ c * Real.log (h * sc.T) := by
    have : (3000 : ℝ) ≤ c := by exact_mod_cast (show 3000 ≤ c by omega)
    nlinarith
  have hn0Impl : (0 : ℝ) ≤ sc.n := Nat.cast_nonneg _
  have logInProof_151 : (sc.n : ℝ) ≤ sc.n * Real.log sc.Y := by nlinarith
  have hStarEqBy : 2 * Θ ≤ Θ ^ 2 := by nlinarith
  refine ⟨hAddLeFoldl, by nlinarith, H.hLogBound_30.trans (by linarith), ?_, by nlinarith, by nlinarith, by linarith, hExpEqExpLeExp,
    ?_, ?_⟩
  · calc (2 * Θ) ^ c₀ ≤ (Θ ^ 2) ^ c₀ := pow_le_pow_left₀ (by linarith) hStarEqBy c₀
      _ = Θ ^ (2 * c₀) := by rw [← pow_mul]
      _ ≤ Θ ^ c := pow_le_pow_right₀ hOneStrictBound_2 (by omega)
      _ ≤ sc.T := H.step.pow_le
  · show η ≤ ((e * Real.log 2) ^ 3)⁻¹
    have h1 := H.hLogBound_29
    have hz0Impl : (0 : ℝ) ≤ e * Real.log 2 := by nlinarith
    rwa [show (-3 : ℝ) = -((3 : ℕ) : ℝ) by norm_num, Real.rpow_neg hz0Impl, Real.rpow_natCast] at h1
  · rw [hβ]
    exact (pow_le_pow_right₀ hhT hcc).trans H.isDedekindDomainNeIsIntegral.hPowBound_5

theorem fieldIdentity {c₀ ce c : ℕ} {Θ B x : ℝ} {sc : UltrafilterTendstoAtTopRepData} {h η : ℝ} {n m : ℕ} {τ : Type} [Fintype τ] {M N e : ℕ}
    {P : τ → MatrixInProof} {E : τ → ℕ} {U : ℝ} (hh : 0 < h) (hη : 0 < η) (existsCongr : η ≤ 1 / 50)
    (hc : 2 * c₀ + 3000 ≤ c) (H : MatrixNEqStepPowLeData ce c Θ B x sc h η n m τ M N e P E U) :
    ∃ Ω : τ → ℕ, ArtinLSeries.Frame c₀ sc (MeasurableCeilLtSelfPowTheory.expToNat hh hη existsCongr 0 (logInProof_3 η)) (2 * Θ) (e * Real.log 2) N
      (fun α => (P α).of_applyInProof h η) (fun α => 2 ^ E α) Ω := by
  have coefficientNormInProof : (1 : ℝ) ≤ sc.T := le_trans (by norm_num) sc.tEqLeSelfPowLe
  have hΘ : (100 : ℝ) ≤ Θ := H.step.ge
  have hh1Impl : (1 : ℝ) ≤ h := (one_le_pow₀ coefficientNormInProof).trans H.isDedekindDomainNeIsIntegral.hPowLeH
  have hhT : (1 : ℝ) ≤ h * sc.T := by nlinarith
  have hMulEqLeMulOfOneLeLeft_6 : sc.T ≤ h * sc.T := by nlinarith
  obtain ⟨hPowEqPowLtOne, -⟩ := logBound_674 sc
  have hHahnSeriesIdentity : (1 : ℝ) ≤ sc.Y := by linarith
  have hβ : (MeasurableCeilLtSelfPowTheory.expToNat hh hη existsCongr 0 (logInProof_3 η)).β = h := (logBound_199 hh hη existsCongr hΘ H.step.eta).1
  have hq : ∀ α, sc.Y ^ sc.n * (h * sc.T) ^ c₀ ≤ (2 : ℝ) ^ E α := by
    intro α
    have h1 : sc.Y ^ sc.n ≤ sc.Y ^ (3 * sc.n) := pow_le_pow_right₀ hHahnSeriesIdentity (by omega)
    have h2 : (h * sc.T) ^ c₀ ≤ (h * sc.T) ^ c := pow_le_pow_right₀ hhT (by omega)
    exact (mul_le_mul h1 h2 (by positivity) (by positivity)).trans (H.hPowBound_44 α)
  have hMulLeJ : ∀ α, (h * sc.T) ^ c ≤ (2 : ℝ) ^ E α := fun α =>
    (le_mul_of_one_le_left (by positivity) (one_le_pow₀ hHahnSeriesIdentity)).trans (H.hPowBound_44 α)
  have htwo : 2 * sc.T ^ c₀ ≤ (h * sc.T) ^ c := by
    have h0 : (0 : ℝ) ≤ sc.T ^ c₀ := by positivity
    calc 2 * sc.T ^ c₀ ≤ sc.T * sc.T ^ c₀ := by nlinarith [sc.tEqLeSelfPowLe]
      _ = sc.T ^ (c₀ + 1) := by ring
      _ ≤ (h * sc.T) ^ (c₀ + 1) := pow_le_pow_left₀ (by linarith) hMulEqLeMulOfOneLeLeft_6 _
      _ ≤ (h * sc.T) ^ c := pow_le_pow_right₀ hhT (by omega)
  obtain ⟨k, hk1Impl, hk2Impl⟩ := xLePow_20 (one_le_pow₀ coefficientNormInProof : (1 : ℝ) ≤ sc.T ^ c₀)
  have hSubmoduleIdentity_18 : ∀ α, k ≤ E α := fun α =>
    (pow_le_pow_iff_right₀ (by norm_num : (1 : ℝ) < 2)).mp ((hk2Impl.trans htwo).trans (hMulLeJ α))
  have hsplit : ∀ α, ((2 ^ E α : ℕ) : ℝ) = (2 : ℝ) ^ k * ((2 ^ (E α - k) : ℕ) : ℝ) := by
    intro α
    push_cast
    rw [← pow_add, Nat.add_sub_cancel' (hSubmoduleIdentity_18 α)]
  refine ⟨fun α => 2 ^ (E α - k), H.card_le, ?_, ?_,
    fun α => (MeasurableCeilLtSelfPowTheory.measurableConditionOfApply_2 (P α) (H.logInProof_80 α) hh hη existsCongr).2.2.1,
    fun α => ?_, fun α => ?_, fun α => ?_, fun α => ?_, fun α => ?_⟩
  · have expInProof_148 : (2 : ℝ) ^ 20 ≤ Θ ^ 5 :=
      calc (2 : ℝ) ^ 20 = 16 ^ 5 := by norm_num
        _ ≤ Θ ^ 5 := pow_le_pow_left₀ (by norm_num) (by linarith) 5
    calc (2 * Θ) ^ 20 = 2 ^ 20 * Θ ^ 20 := mul_pow _ _ _
      _ ≤ Θ ^ 5 * Θ ^ 20 := mul_le_mul_of_nonneg_right expInProof_148 (by positivity)
      _ = Θ ^ 25 := by ring
      _ ≤ N := H.posCardLe
  · exact H.expBound_3.trans (Real.rpow_le_rpow_of_exponent_le coefficientNormInProof (by norm_num))
  · rw [hβ]
    push_cast
    exact hq α
  · push_cast
    rw [Real.log_pow]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast H.ackBound_10 α) (Real.log_nonneg (by norm_num))
  · exact pow_dvd_pow 2 (Nat.sub_le _ _)
  · rw [hsplit]
    exact mul_le_mul_of_nonneg_right hk1Impl (by positivity)
  · rw [hsplit]
    exact mul_le_mul_of_nonneg_right hk2Impl (by positivity)

theorem subgroupPowLePowRight {ce c : ℕ} {Θ B x : ℝ} {sc : UltrafilterTendstoAtTopRepData} {h η : ℝ} {n m : ℕ} {τ : Type} [Fintype τ] {M N e : ℕ}
    {P : τ → MatrixInProof} {E : τ → ℕ} {U : ℝ} (hce : 20 ≤ ce) (hc : 2500 ≤ c)
    (H : MatrixNEqStepPowLeData ce c Θ B x sc h η n m τ M N e P E U) : ElimBoundHRData ((h * sc.T) ^ 2) sc.T (1 / sc.T) := by
  have coefficientNormInProof : (1 : ℝ) ≤ sc.T := le_trans (by norm_num) sc.tEqLeSelfPowLe
  have hh1Impl : (1 : ℝ) ≤ h := (one_le_pow₀ coefficientNormInProof).trans H.isDedekindDomainNeIsIntegral.hPowLeH
  have hhT : (1 : ℝ) ≤ h * sc.T := by nlinarith
  have hMulEqLeMulOfOneLeLeft_6 : sc.T ≤ h * sc.T := by nlinarith
  have intermediateFieldInProof_131 : sc.T ^ 4 ≤ h := (pow_le_pow_right₀ coefficientNormInProof (by omega)).trans H.isDedekindDomainNeIsIntegral.hPowLeH
  have hPowLeT_3 : (10 : ℝ) ^ 9 ≤ sc.T :=
    (pow_le_pow_right₀ (by norm_num) (by norm_num : 9 ≤ 5000)).trans (subfieldIdentity_2 hce hc H).1
  refine ⟨?_, hPowLeT_3, ?_, ?_, le_rfl, (div_le_one (by linarith)).2 coefficientNormInProof, ⟨sc.ω, ?_⟩⟩
  · have : (100 : ℝ) ≤ h * sc.T := by linarith [sc.tEqLeSelfPowLe]
    nlinarith
  · nlinarith
  · calc sc.T ^ 8 ≤ sc.T ^ 10 := pow_le_pow_right₀ coefficientNormInProof (by norm_num)
      _ = (sc.T ^ 4 * sc.T) ^ 2 := by ring
      _ ≤ (h * sc.T) ^ 2 := pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_right intermediateFieldInProof_131 (by linarith)) 2
  · rw [← pow_mul]
    exact (pow_le_pow_right₀ hhT (by omega)).trans H.isDedekindDomainNeIsIntegral.hPowBound

end AbsExpSubOneSubIdLeCeilNonnegTheory

theorem artinLSeriesGtOfApply : ∀ c₀ : ℕ, ∃ naturalInProof_34 : ℕ, ∀ ce : ℕ, naturalInProof_34 ≤ ce → ∃ c₁ : ℕ, ∀ c : ℕ, c₁ ≤ c →
    ∀ (Θ B x : ℝ) (w : PairMemDomUpperData) (sc : UltrafilterTendstoAtTopRepData) (h η : ℝ) (n m : ℕ) (τ : Type) [Fintype τ] (M N e : ℕ) (P : τ → MatrixInProof)
      (E : τ → ℕ) (U : ℝ) (hh : 0 < h) (hη : 0 < η) (existsCongr : η ≤ 1 / 50),
    MatrixNEqStepPowLeData ce c Θ B x sc h η n m τ M N e P E U →
    ResidueFamilyEstimates.TendstoNhdsCondition sc ∧ ArtinLSeries.SubmoduleSubmoduleConditionCondition c₀ sc (MeasurableCeilLtSelfPowTheory.expToNat hh hη existsCongr 0 (logInProof_3 η)) (2 * Θ) (e * Real.log 2) ∧
      (∃ Ω : τ → ℕ, ArtinLSeries.Frame c₀ sc (MeasurableCeilLtSelfPowTheory.expToNat hh hη existsCongr 0 (logInProof_3 η)) (2 * Θ) (e * Real.log 2) N
        (fun α => (P α).of_applyInProof h η) (fun α => 2 ^ E α) Ω) ∧
      ElimBoundHRData ((h * sc.T) ^ 2) sc.T (1 / sc.T) := by
  intro c₀
  refine ⟨c₀ + 20, fun ce hce => ⟨2 * c₀ + 3000, fun c hc => ?_⟩⟩
  intro Θ B x _ sc h η n m τ _ M N e P E U hh hη existsCongr H
  exact ⟨AbsExpSubOneSubIdLeCeilNonnegTheory.subfieldIdentity_2 (by omega) (by omega) H, AbsExpSubOneSubIdLeCeilNonnegTheory.mid hh hη existsCongr (by omega) hc H,
    AbsExpSubOneSubIdLeCeilNonnegTheory.fieldIdentity hh hη existsCongr hc H, AbsExpSubOneSubIdLeCeilNonnegTheory.subgroupPowLePowRight (by omega) (by omega) H⟩

end ArtinLSeries.RampProfiles.NEqSqrtTheory
