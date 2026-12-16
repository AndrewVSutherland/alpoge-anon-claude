module
public import P.ResidueBoxFamilies.RationalPointProperty.Matrix2
public import P.ResidueBoxFamilies.RationalPointProperty.RangeFilter
public import P.BoxTileEstimates.RationalApproximation.FilterIndicator
public import P.GaloisPrimeEstimates.ScaleParameters.RangeIoi
public import P.ResidueBoxFamilies.RationalPointProperty.MeasurableConditionFull
public import P.ResidueBoxFamilies.RationalPointProperty.LogIdentity
public import P.ResidueBoxFamilies.BoxSideParameters.LeTransMaxBound
public import P.ResidueBoxFamilies.RampProfiles.ExistsNeZeroMeasurableCondition
public import P.GaloisPrimeEstimates.ScaleParameters.LogBound

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace ArtinLSeries.Base.BaseCeilLtAddOneTheory

open ZeroFreeHalfPlane ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction ArtinLSeries.RampProfiles

theorem addLePow_190 {Θ : ℝ} (hΘ : 100 ≤ Θ) : Θ * (Θ + 2) ≤ Θ ^ 3 := by
  have h1 : Θ + 2 ≤ Θ ^ 2 := by nlinarith
  calc Θ * (Θ + 2) ≤ Θ * Θ ^ 2 := mul_le_mul_of_nonneg_left h1 (by linarith)
    _ = Θ ^ 3 := by ring

theorem addLePow_248 {Θ : ℝ} (hΘ : 100 ≤ Θ) (k : ℕ) : 40 * ((k : ℝ) + 20) * Θ ≤ Θ ^ (k + 3) := by
  have h1 : (1 : ℝ) + (k : ℝ) * 99 ≤ 100 ^ k := by
    have := one_add_mul_le_pow (show (-2 : ℝ) ≤ 99 by norm_num) k
    norm_num at this ⊢
    linarith
  have h2 : (100 : ℝ) ^ k ≤ Θ ^ k := pow_le_pow_left₀ (by norm_num) hΘ k
  have h3 : (10000 : ℝ) ≤ Θ ^ 2 := by nlinarith
  have hFrameIdentity_4 : 0 ≤ Θ := by linarith
  have hk : 40 * ((k : ℝ) + 20) ≤ 100 ^ k * 10000 := by linarith
  calc 40 * ((k : ℝ) + 20) * Θ ≤ (100 ^ k * 10000) * Θ := mul_le_mul_of_nonneg_right hk hFrameIdentity_4
    _ ≤ (Θ ^ k * Θ ^ 2) * Θ := by gcongr
    _ = Θ ^ (k + 3) := by ring

theorem powBoundInProof_1344 {Θ T : ℝ} (hΘ : 1 ≤ Θ) (hT0Impl : 0 < T) {k c : ℕ} (realInProof_40 : 1000 * k ≤ c) (isPreconnectedInProof_12 : Θ ^ c ≤ T) :
    Θ ^ k ≤ T ^ (1 / 1000 : ℝ) := by
  have h0 : (0 : ℝ) ≤ Θ ^ k := by positivity
  rw [show (1 / 1000 : ℝ) = (1000 : ℝ)⁻¹ by norm_num, Real.le_rpow_inv_iff_of_pos h0 hT0Impl.le (by norm_num),
    show (1000 : ℝ) = ((1000 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, ← pow_mul]
  exact le_trans (pow_le_pow_right₀ hΘ (by omega)) isPreconnectedInProof_12

theorem logLeAdd_33 {T T' Θ : ℝ} {e m : ℕ} (hT0Impl : 0 < T) (he : e * Real.log 2 ≤ 9 / 20 * T') (hMBound_6 : (m : ℝ) ≤ Θ)
    (hLogBound_37 : Real.log T ≤ Θ) :
    Real.log ((2 ^ e : ℝ) * 3 ^ m * (m + 1) * T ^ 10) ≤ 9 / 20 * T' + 13 * Θ := by
  have hm1 : (0 : ℝ) < (m : ℝ) + 1 := by positivity
  rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) hm1.ne',
    Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow, Real.log_pow]
  have hLogIdentity_5 : Real.log 3 ≤ 2 := by
    have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 3 by norm_num)
    linarith
  have hlm : Real.log ((m : ℝ) + 1) ≤ m := by
    have := Real.log_le_sub_one_of_pos hm1
    linarith
  have hFrameIdentity_4 : 0 ≤ Θ := le_trans (Nat.cast_nonneg m) hMBound_6
  have h3 : (m : ℝ) * Real.log 3 ≤ Θ * 2 := mul_le_mul hMBound_6 hLogIdentity_5 (Real.log_nonneg (by norm_num)) hFrameIdentity_4
  push_cast
  linarith

theorem logBound_652 {A B T' Θ : ℝ} {k : ℕ} (hA1 : 1 ≤ A) (hΘ : 100 ≤ Θ)
    (hLogLeAdd_3 : Real.log A ≤ 9 / 20 * T' + 13 * Θ) (hLogBound_43 : Real.log B ≤ ((k : ℝ) + 1) * Θ)
    (hkeyImpl : 40 * ((k : ℝ) + 20) * Θ ≤ T') :
    Real.log ⌈max A B⌉₊ ≤ T' / 2 := by
  have hFrameIdentity_4 : 0 ≤ Θ := by linarith
  have hk0Impl : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have hCardEqNames : 0 ≤ (k : ℝ) * Θ := mul_nonneg hk0Impl hFrameIdentity_4
  have hMaxEqLeTrans_2 : 1 ≤ max A B := hA1.trans (le_max_left _ _)
  have hLogEqLam : Real.log (max A B) ≤ 9 / 20 * T' + ((k : ℝ) + 20) * Θ := by
    rcases le_total A B with hab | hab
    · rw [max_eq_right hab]
      nlinarith
    · rw [max_eq_left hab]
      nlinarith
  have hq0Impl : 0 < ⌈max A B⌉₊ := Nat.ceil_pos.mpr (lt_of_lt_of_le one_pos hMaxEqLeTrans_2)
  have hCastPosIdentity : (0 : ℝ) < ⌈max A B⌉₊ := by exact_mod_cast hq0Impl
  have h1 : (⌈max A B⌉₊ : ℝ) ≤ 2 * max A B := by
    have := Nat.ceil_lt_add_one (show (0 : ℝ) ≤ max A B by linarith)
    linarith
  have h2 := Real.log_le_log hCastPosIdentity h1
  rw [Real.log_mul (by norm_num) (by linarith)] at h2
  have hLogIdentity_3 : Real.log 2 ≤ 1 := by
    have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)
    linarith
  nlinarith

theorem logBound_291 (hH : ZeroFreeHalfPlane.NeZeroMeasurableConditionCondition) : ∀ ce C : ℕ, ∃ c₀ : ℕ, ∀ c : ℕ, c₀ ≤ c →
    ∀ (B x : ℝ) (w : ZeroFreeHalfPlane.PairMemDomUpperData) (sc : UltrafilterTendstoAtTopRepData) (h η ε Θ : ℝ) (m κ kl hMap N R : ℕ),
    ∀ hS : InjectiveMulVecCondition ce C c B x sc h η ε Θ m κ kl hMap N R,
    ∀ i₀ : ℕ, (i₀ : ℝ) * η ≤ C * Real.log Θ + 1 →
    ∀ e : ℕ, e * Real.log 2 ≤ 9 / 20 * sc.T ^ (1 / 1000 : ℝ) →
      ZeroFreeHalfPlane.rangeIoi sc.n (FullImpl.rangeIndicator_2 (expMulPos h η hS.hh hS.hη hS.existsCongr i₀ hMap)
          fun i => if i ∈ BoxNeZeroTheory.rangeFilter_19 η i₀ hMap then m else 0)
        (FullImpl.rangeIndicator_2 (expMulPos h η hS.hh hS.hη hS.existsCongr i₀ hMap)
          fun i => if i ∈ BoxNeZeroTheory.rangeFilter_19 η i₀ hMap then m else 0) ≤ sc.T ∧
      ∃ (q : ℕ) (_ : NeZero q), (2 ^ e : ℝ) * 3 ^ m * (m + 1) * sc.T ^ 10 ≤ q ∧
        Real.log q ≤ sc.T ^ (1 / 1000 : ℝ) / 2 ∧
        Nonempty (w.AtTopMeasureCondition sc q (FullImpl.rangeIndicator_2 (expMulPos h η hS.hh hS.hη hS.existsCongr i₀ hMap)
          fun i => if i ∈ BoxNeZeroTheory.rangeFilter_19 η i₀ hMap then m else 0)) := by
  intro ce C
  obtain ⟨cF, hF⟩ := BoxShearEstimates.MeasurableCeilLtSelfPowTheory.existsNeZeroMeasurableCondition hH ce
  obtain ⟨continuousGtFderiv, hD⟩ := RampProfiles.logIdentity_48 0 (max cF C)
  refine ⟨max continuousGtFderiv (1000 * (cF + 3) + 3000), fun c hc => ?_⟩
  intro B x w sc h η ε Θ m κ kl hMap N R hS i₀ hi₀ e he
  have hComputableGt : continuousGtFderiv ≤ c := le_trans (le_max_left _ _) hc
  have hCBound_2 : 1000 * (cF + 3) + 3000 ≤ c := le_trans (le_max_right _ _) hc
  have hT0Impl : (0 : ℝ) < sc.T := lt_of_lt_of_le (by norm_num) sc.tEqLeSelfPowLe
  have coefficientNormInProof : (1 : ℝ) ≤ sc.T := le_trans (by norm_num) sc.tEqLeSelfPowLe
  have hLe_50 : (100 : ℝ) ≤ Θ := hS.leTransLe
  have hOneStrictBound_2 : (1 : ℝ) ≤ Θ := le_trans (by norm_num) hLe_50
  have hFrameIdentity_4 : (0 : ℝ) < Θ := lt_of_lt_of_le (by norm_num) hLe_50
  have isPreconnectedInProof_12 : Θ ^ c ≤ sc.T := hS.hPowBound_11
  have hx : 1 ≤ x := by
    have h2 : 1 < ⌈x⌉₊ := lt_of_lt_of_le (by norm_num) (le_trans hS.hLe_33 hS.isDedekindDomainNeIsIntegral.addBound_6)
    have := (Nat.lt_ceil.mp h2).le
    exact_mod_cast this
  have hCutOutInWeightIdentity := CutOutInWeightImpl.PostCarrier.leTransMaxBound hx hComputableGt hS.isDedekindDomainNeIsIntegral
  have hPowEqLeTrans_117 : Θ ^ continuousGtFderiv ≤ sc.T := le_trans (pow_le_pow_right₀ hOneStrictBound_2 hComputableGt) isPreconnectedInProof_12
  have hLogBound_55 : 0 ≤ Real.log Θ := Real.log_nonneg hOneStrictBound_2
  have hi₀' : (i₀ : ℝ) * η ≤ ((max cF C : ℕ) : ℝ) * Real.log Θ + 1 := by
    refine hi₀.trans ?_
    have : (C : ℝ) ≤ ((max cF C : ℕ) : ℝ) := by exact_mod_cast le_max_right cF C
    have := mul_le_mul_of_nonneg_right this hLogBound_55
    linarith
  obtain ⟨invLeInv, hStepIdentity_2, hExpLeMul_5⟩ := hD ce B x sc h η Θ hS.hh hS.hη hS.existsCongr i₀ hMap hCutOutInWeightIdentity (Nat.zero_le _) hS.subfieldIdentity_2 hLe_50
    hPowEqLeTrans_117 hS.hLe_37 hi₀' hS.hLogIdentity
  obtain ⟨hst, hSubmoduleGtSubmoduleCard, h1b, hsupp⟩ := OneSubInvLeLogOfPosMeasurableSumTheory.measurableConditionFull hS.hh hS.hη hS.existsCongr hS.natAbsLeSubgroup i₀ hMap hS.hLogIdentity
  have hAddBound_15 : (1 : ℝ) ≤ (expMulPos h η hS.hh hS.hη hS.existsCongr i₀ hMap).β := (one_le_pow₀ coefficientNormInProof).trans hStepIdentity_2.2.2.1
  have formHeightInProof_10 : (expMulPos h η hS.hh hS.hη hS.existsCongr i₀ hMap).β ≤ h := by
    show h * Real.exp (-((i₀ : ℝ) * η)) ≤ h
    exact mul_le_of_le_one_right hS.hh.le (Real.exp_le_one_iff.mpr (by
      have : 0 ≤ (i₀ : ℝ) * η := mul_nonneg (Nat.cast_nonneg _) hS.hη.le
      linarith))
  have hh1Impl : (1 : ℝ) ≤ h := hAddBound_15.trans formHeightInProof_10
  have hPowEqPowLtOne : (7 : ℝ) ≤ sc.Y := by
    obtain ⟨P, hP⟩ := Finset.nonempty_of_sum_ne_zero (s := sc.ω.S) (f := sc.ω.w) (by rw [sc.ω.expLeAdd]; norm_num)
    have h7 : (7 : ℝ) ≤ (P : ℕ) := by exact_mod_cast sc.ω.naturalInProof P hP
    exact h7.trans (sc.existsComputableEffectiveCase P hP).2
  have hY0Impl : (0 : ℝ) < sc.Y := lt_of_lt_of_le (by norm_num) hPowEqPowLtOne
  have hLogBound_41 : 1 ≤ Real.log sc.Y := by
    rw [Real.le_log_iff_exp_le hY0Impl]
    exact le_trans (le_of_lt (lt_trans Real.exp_one_lt_d9 (by norm_num))) hPowEqPowLtOne
  have hNBound_8 : (sc.n : ℝ) ≤ Θ := by
    have := mul_le_mul_of_nonneg_left hLogBound_41 (Nat.cast_nonneg sc.n)
    linarith [hS.hLogBound_18]
  have hLogLeS_3 : Real.log h ≤ Θ := by
    have hhT : h ≤ h * sc.T := le_mul_of_one_le_right (by linarith) coefficientNormInProof
    exact (Real.log_le_log hS.hh hhT).trans hS.hLogBound_11
  have hLogBound_37 : Real.log sc.T ≤ Θ := by
    have hhT : sc.T ≤ h * sc.T := le_mul_of_one_le_left hT0Impl.le hh1Impl
    exact (Real.log_le_log hT0Impl hhT).trans hS.hLogBound_11
  have transvectionInProof_6 : ZeroFreeHalfPlane.rangeIoi sc.n (FullImpl.rangeIndicator_2 (expMulPos h η hS.hh hS.hη hS.existsCongr i₀ hMap) fun i => if i ∈ BoxNeZeroTheory.rangeFilter_19 η i₀ hMap then m else 0) (FullImpl.rangeIndicator_2 (expMulPos h η hS.hh hS.hη hS.existsCongr i₀ hMap) fun i => if i ∈ BoxNeZeroTheory.rangeFilter_19 η i₀ hMap then m else 0) ≤ sc.T := by
    have hLamIdentity_3 : (1 : ℝ) ≤ 3 * h := by linarith
    refine (ZeroFreeHalfPlane.rangeIoiLeLog hst.1 h1b hLamIdentity_3 fun j μ hNeInProof =>
      ⟨lt_of_le_of_lt hAddBound_15 (hsupp j μ hNeInProof).1, (hsupp j μ hNeInProof).2⟩).trans ?_
    have realInProof_36 : Real.log (3 * h) = Real.log 3 + Real.log h := Real.log_mul (by norm_num) hS.hh.ne'
    have hLogIdentity_5 : Real.log 3 ≤ 2 := by
      have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 3 by norm_num)
      linarith
    have hAlgebraMapNeZero : 0 ≤ Real.log (3 * h) := Real.log_nonneg hLamIdentity_3
    calc (sc.n : ℝ) * Real.log (3 * h) ≤ Θ * (Θ + 2) := mul_le_mul hNBound_8 (by rw [realInProof_36]; linarith) hAlgebraMapNeZero hFrameIdentity_4.le
      _ ≤ Θ ^ 3 := addLePow_190 hLe_50
      _ ≤ Θ ^ c := pow_le_pow_right₀ hOneStrictBound_2 (by omega)
      _ ≤ sc.T := isPreconnectedInProof_12
  have hkeyImpl : 40 * ((cF : ℝ) + 20) * Θ ≤ sc.T ^ (1 / 1000 : ℝ) :=
    (addLePow_248 hLe_50 cF).trans (powBoundInProof_1344 hOneStrictBound_2 hT0Impl (by omega) isPreconnectedInProof_12)
  have hScEqHT : sc.T ^ (1 / 1000 : ℝ) ≤ sc.T := by
    calc sc.T ^ (1 / 1000 : ℝ) ≤ sc.T ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le coefficientNormInProof (by norm_num)
      _ = sc.T := Real.rpow_one _
  obtain ⟨A, hAEqAdd⟩ : ∃ A : ℝ, A = (2 ^ e : ℝ) * 3 ^ m * (m + 1) * sc.T ^ 10 := ⟨_, rfl⟩
  obtain ⟨rulesImpl, hBdefImpl⟩ : ∃ rulesImpl : ℝ, rulesImpl = sc.Y ^ sc.n * (h * sc.T) ^ cF := ⟨_, rfl⟩
  have hA1 : 1 ≤ A := by
    rw [hAEqAdd]
    have h1 : (1 : ℝ) ≤ 2 ^ e := one_le_pow₀ (by norm_num)
    have h2 : (1 : ℝ) ≤ 3 ^ m := one_le_pow₀ (by norm_num)
    have h3 : (1 : ℝ) ≤ (m : ℝ) + 1 := by linarith [(Nat.cast_nonneg m : (0 : ℝ) ≤ m)]
    have h4 : (1 : ℝ) ≤ sc.T ^ 10 := one_le_pow₀ coefficientNormInProof
    have := mul_le_mul (mul_le_mul (mul_le_mul h1 h2 (by norm_num) (by positivity)) h3 (by norm_num)
      (by positivity)) h4 (by norm_num) (by positivity)
    simpa using this
  have hMBound_6 : (m : ℝ) ≤ Θ := hS.realInProof_9
  have hLogLeAdd_3 : Real.log A ≤ 9 / 20 * sc.T ^ (1 / 1000 : ℝ) + 13 * Θ := hAEqAdd ▸ logLeAdd_33 hT0Impl he hMBound_6 hLogBound_37
  have hLogBound_43 : Real.log rulesImpl ≤ ((cF : ℝ) + 1) * Θ := by
    rw [hBdefImpl, Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow]
    have h1 : (sc.n : ℝ) * Real.log sc.Y ≤ Θ := hS.hLogBound_18
    have h2 : (cF : ℝ) * Real.log (h * sc.T) ≤ cF * Θ := mul_le_mul_of_nonneg_left hS.hLogBound_11 (Nat.cast_nonneg _)
    linarith
  have hMaxEqLeTrans_2 : 1 ≤ max A rulesImpl := hA1.trans (le_max_left _ _)
  have hq0Impl : 0 < ⌈max A rulesImpl⌉₊ := Nat.ceil_pos.mpr (lt_of_lt_of_le one_pos hMaxEqLeTrans_2)
  have hNeZeroEqNe_3 : NeZero ⌈max A rulesImpl⌉₊ := ⟨hq0Impl.ne'⟩
  have logInProof_150 : Real.log ⌈max A rulesImpl⌉₊ ≤ sc.T ^ (1 / 1000 : ℝ) / 2 :=
    logBound_652 hA1 hLe_50 hLogLeAdd_3 hLogBound_43 hkeyImpl
  refine ⟨transvectionInProof_6, ⌈max A rulesImpl⌉₊, hNeZeroEqNe_3, ?_, logInProof_150, ?_⟩
  · rw [← hAEqAdd]
    exact (le_max_left _ _).trans (Nat.le_ceil _)
  · have hBaseIdentity_4 : (1 : ℝ) ≤ (expMulPos h η hS.hh hS.hη hS.existsCongr i₀ hMap).β * sc.T := by nlinarith
    have hExistsCongrIdentity_2 : ((expMulPos h η hS.hh hS.hη hS.existsCongr i₀ hMap).β * sc.T) ^ cF ≤ sc.G :=
      (pow_le_pow_right₀ hBaseIdentity_4 (le_max_left cF C)).trans hExpLeMul_5
    have hYDvdQ : sc.Y ^ sc.n * ((expMulPos h η hS.hh hS.hη hS.existsCongr i₀ hMap).β * sc.T) ^ cF ≤ ⌈max A rulesImpl⌉₊ := by
      refine le_trans ?_ ((le_max_right A rulesImpl).trans (Nat.le_ceil _))
      rw [hBdefImpl]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity)
        (mul_le_mul_of_nonneg_right formHeightInProof_10 hT0Impl.le) cF) (by positivity)
    exact hF w sc (expMulPos h η hS.hh hS.hη hS.existsCongr i₀ hMap) (ZeroFreeHalfPlane.InvAntiLeMulOfOneLeRightTheory.coefficientNormOneLePow   hStepIdentity_2 (le_max_left cF C))
      hExistsCongrIdentity_2 hS.isDedekindDomainNeIsIntegral.fderivEqElim invLeInv.1.2 _ _ hst hSubmoduleGtSubmoduleCard h1b hYDvdQ
      (logInProof_150.trans (le_trans (by linarith [Real.rpow_nonneg hT0Impl.le (1 / 1000 : ℝ)])    hScEqHT))

end ArtinLSeries.Base.BaseCeilLtAddOneTheory
