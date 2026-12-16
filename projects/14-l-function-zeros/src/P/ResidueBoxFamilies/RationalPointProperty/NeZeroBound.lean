module

public import P.ResidueBoxFamilies.RationalPointProperty.Matrix2
public import P.ResidueBoxFamilies.RationalPointProperty.SubringIdentityIdentity
public import P.ResidueBoxFamilies.RationalPointProperty.NeZeroMatrixToNNRealData
public import P.ResidueBoxFamilies.RationalPointProperty.SubmoduleLeAdd
public import P.ResidueBoxFamilies.OrderReduction.ElimBoundHRData
public import P.ResidueBoxFamilies.RationalPointProperty.ZModGtRestrict
public import P.ResidueBoxFamilies.RationalPointProperty.RestrictLog
public import P.ResidueBoxFamilies.RationalPointProperty.ZModRpowNonneg
public import P.ResidueBoxFamilies.RationalPointProperty.RestrictGtCard
public import P.ResidueBoxFamilies.RationalPointProperty.RestrictLeCard
public import P.ResidueBoxFamilies.RationalPointProperty.ExpBound
public import P.ResidueBoxFamilies.RampProfiles.ExistsNeZeroMeasurableCondition
public import P.GaloisPrimeEstimates.ScaleParameters.LogBound

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace ArtinLSeries.Base.SubringMatrixCondition_2.LeRpowInvIffOfPosMPosTheory

open ZeroFreeHalfPlane ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction ArtinLSeries.FamilyOperations ArtinLSeries.ResidueFamilyEstimates ArtinLSeries.RampProfiles ArtinLSeries.Filter

theorem neZeroBound_4 (hH : ZeroFreeHalfPlane.NeZeroMeasurableConditionCondition) : ∃ naturalInProof_34 : ℕ, ∀ ce : ℕ, naturalInProof_34 ≤ ce → ∃ c₀ : ℕ, ∀ C c : ℕ, c₀ ≤ c →
    ∀ (B x : ℝ) (w : ZeroFreeHalfPlane.PairMemDomUpperData) (sc : UltrafilterTendstoAtTopRepData) (h η ε Θ : ℝ) (m κ kl hMap N R : ℕ),
    InjectiveMulVecCondition ce C c B x sc h η ε Θ m κ kl hMap N R →
    ∀ W : ℕ, (W : ℝ) ≤ N →
    ∃ (Q : ℕ) (_ : NeZero Q), (W : ℝ) * sc.T ^ 10 ≤ Q ∧ Real.log Q ≤ sc.T ^ (1 / 1000 : ℝ) ∧
      ∀ α : matrixInProof_2 κ m, Nonempty (w.AtTopMeasureCondition sc Q ((logbPrimeSmul m η (-(kl : ℤ)) α.2).of_applyInProof h η)) := by
  refine ⟨0, fun ce _ => ?_⟩
  obtain ⟨cF, hF⟩ := ArtinLSeries.BoxShearEstimates.MeasurableCeilLtSelfPowTheory.existsNeZeroMeasurableCondition hH ce
  refine ⟨max cF (3000 * (cF + 2)), fun C c hc => ?_⟩
  intro B x w sc h η ε Θ m κ kl hMap N R hS W hWDvdN
  have hcF : cF ≤ c := le_trans (le_max_left _ _) hc
  have hTotalDegreeLePow : 3000 * (cF + 2) ≤ c := le_trans (le_max_right _ _) hc
  have hT0Impl : (0 : ℝ) < sc.T := lt_of_lt_of_le (by norm_num) sc.tEqLeSelfPowLe
  have coefficientNormInProof : (1 : ℝ) ≤ sc.T := le_trans (by norm_num) sc.tEqLeSelfPowLe
  have hOneStrictBound_2 : (1 : ℝ) ≤ Θ := le_trans (by norm_num) hS.leTransLe
  have hFrameIdentity_4 : (0 : ℝ) ≤ Θ := by linarith
  have hCardEqBy_6 : SubringOrderExponentTestData cF sc (expMulPos h η hS.hh hS.hη hS.existsCongr kl hMap) sc.T :=
    ZeroFreeHalfPlane.InvAntiLeMulOfOneLeRightTheory.coefficientNormOneLePow hS.wide hcF
  have hAddBound_15 : (1 : ℝ) ≤ (expMulPos h η hS.hh hS.hη hS.existsCongr kl hMap).β := (one_le_pow₀ coefficientNormInProof).trans hS.wide.2.2.1
  have hBaseIdentity_4 : (1 : ℝ) ≤ (expMulPos h η hS.hh hS.hη hS.existsCongr kl hMap).β * sc.T := by nlinarith
  have hHIdentity : ((expMulPos h η hS.hh hS.hη hS.existsCongr kl hMap).β * sc.T) ^ cF ≤ sc.G :=
    (pow_le_pow_right₀ hBaseIdentity_4 hcF).trans hS.hExistsCongrBound
  have formHeightInProof_10 : (expMulPos h η hS.hh hS.hη hS.existsCongr kl hMap).β ≤ h := by
    show h * Real.exp (-(kl * η)) ≤ h
    exact mul_le_of_le_one_right hS.hh.le
      (Real.exp_le_one_iff.2 (neg_nonpos.2 (mul_nonneg (Nat.cast_nonneg _) hS.hη.le)))
  have logInProof_149 : (expMulPos h η hS.hh hS.hη hS.existsCongr kl hMap).β * sc.T ≤ Real.exp Θ := by
    calc (expMulPos h η hS.hh hS.hη hS.existsCongr kl hMap).β * sc.T ≤ h * sc.T := mul_le_mul_of_nonneg_right formHeightInProof_10 hT0Impl.le
      _ = Real.exp (Real.log (h * sc.T)) := (Real.exp_log (mul_pos hS.hh hT0Impl)).symm
      _ ≤ Real.exp Θ := Real.exp_le_exp.2 hS.hLogBound_11
  have hY : |sc.Y| ^ sc.n ≤ Real.exp Θ := by
    rcases le_or_gt |sc.Y| 1 with hy | hy
    · exact (pow_le_one₀ (abs_nonneg _) hy).trans (Real.one_le_exp hFrameIdentity_4)
    · have hy0 : 0 < |sc.Y| := by linarith
      calc |sc.Y| ^ sc.n = Real.exp (Real.log (|sc.Y| ^ sc.n)) := (Real.exp_log (pow_pos hy0 _)).symm
        _ = Real.exp (sc.n * Real.log sc.Y) := by rw [Real.log_pow, Real.log_abs]
        _ ≤ Real.exp Θ := Real.exp_le_exp.2 hS.hLogBound_18
  have hN : (N : ℝ) ≤ Real.exp Θ := by
    rcases Nat.eq_zero_or_pos N with h0 | h0
    · rw [h0, Nat.cast_zero]; exact (Real.exp_pos _).le
    · calc (N : ℝ) = Real.exp (Real.log N) := (Real.exp_log (by exact_mod_cast h0)).symm
        _ ≤ Real.exp Θ := Real.exp_le_exp.2 hS.expBound_3
  have hz0Impl : 0 ≤ |sc.Y| ^ sc.n * ((expMulPos h η hS.hh hS.hη hS.existsCongr kl hMap).β * sc.T) ^ cF := by positivity
  have hzb : |sc.Y| ^ sc.n * ((expMulPos h η hS.hh hS.hη hS.existsCongr kl hMap).β * sc.T) ^ cF ≤
      Real.exp ((cF + 1) * Θ) := by
    calc |sc.Y| ^ sc.n * ((expMulPos h η hS.hh hS.hη hS.existsCongr kl hMap).β * sc.T) ^ cF
        ≤ Real.exp Θ * Real.exp Θ ^ cF :=
          mul_le_mul hY (pow_le_pow_left₀ (by linarith) logInProof_149 cF) (by positivity) (by positivity)
      _ = Real.exp ((cF + 1) * Θ) := by rw [← Real.exp_nat_mul, ← Real.exp_add]; congr 1; ring
  have hA0Impl : (0 : ℝ) < ((W : ℝ) + 1) * sc.T ^ 10 := by positivity
  have hA1 : (1 : ℝ) ≤ (⌈((W : ℝ) + 1) * sc.T ^ 10⌉₊ : ℕ) := Nat.one_le_cast.2 (Nat.ceil_pos.2 hA0Impl)
  have hPowEqLeCeil_7 : ((W : ℝ) + 1) * sc.T ^ 10 ≤ (⌈((W : ℝ) + 1) * sc.T ^ 10⌉₊ : ℕ) := Nat.le_ceil _
  have hAle : ((⌈((W : ℝ) + 1) * sc.T ^ 10⌉₊ : ℕ) : ℝ) ≤ ((W : ℝ) + 1) * sc.T ^ 10 + 1 :=
    (Nat.ceil_lt_add_one hA0Impl.le).le
  set z := |sc.Y| ^ sc.n * ((expMulPos h η hS.hh hS.hη hS.existsCongr kl hMap).β * sc.T) ^ cF with hz
  have hBc := Nat.ceil_lt_add_one hz0Impl
  have hDetIdentityBound := Nat.le_ceil z
  set Q : ℕ := ⌈((W : ℝ) + 1) * sc.T ^ 10⌉₊ * (⌈z⌉₊ + 1) with hQ
  have hQc : (Q : ℝ) = (⌈((W : ℝ) + 1) * sc.T ^ 10⌉₊ : ℕ) * ((⌈z⌉₊ : ℕ) + 1) := by rw [hQ]; push_cast; ring
  have hB1 : (1 : ℝ) ≤ ((⌈z⌉₊ : ℕ) : ℝ) + 1 := by linarith [(Nat.cast_nonneg ⌈z⌉₊ : (0 : ℝ) ≤ _)]
  have hAevalGtElim : Q ≠ 0 := by
    intro h0
    have : (Q : ℝ) = 0 := by exact_mod_cast h0
    rw [hQc] at this
    nlinarith
  haveI : NeZero Q := ⟨hAevalGtElim⟩
  have hQPos : (0 : ℝ) < Q := by exact_mod_cast Nat.pos_of_ne_zero hAevalGtElim
  have hOneLeMul_3 : ((⌈((W : ℝ) + 1) * sc.T ^ 10⌉₊ : ℕ) : ℝ) ≤ Q := by
    rw [hQc]; exact le_mul_of_one_le_right (by linarith) hB1
  have hQz : z ≤ Q := by
    rw [hQc]
    calc z ≤ ((⌈z⌉₊ : ℕ) : ℝ) + 1 := by linarith
      _ ≤ _ := le_mul_of_one_le_left (by linarith) hA1
  have hleInProof : (Q : ℝ) ≤ 9 * sc.T ^ 10 * Real.exp ((cF + 2 : ℕ) * Θ) := by
    have hExpBound_10 : (1 : ℝ) ≤ sc.T ^ 10 := one_le_pow₀ coefficientNormInProof
    have hW : (W : ℝ) + 1 ≤ N + 1 := by linarith
    have hA : ((⌈((W : ℝ) + 1) * sc.T ^ 10⌉₊ : ℕ) : ℝ) ≤ 3 * Real.exp Θ * sc.T ^ 10 := by
      have he1 := Real.one_le_exp hFrameIdentity_4
      calc ((⌈((W : ℝ) + 1) * sc.T ^ 10⌉₊ : ℕ) : ℝ) ≤ ((W : ℝ) + 1) * sc.T ^ 10 + 1 := hAle
        _ ≤ ((N : ℝ) + 2) * sc.T ^ 10 := by nlinarith
        _ ≤ 3 * Real.exp Θ * sc.T ^ 10 := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    have hB : ((⌈z⌉₊ : ℕ) : ℝ) + 1 ≤ 3 * Real.exp ((cF + 1) * Θ) := by
      have he1 := Real.one_le_exp (mul_nonneg (by positivity : (0 : ℝ) ≤ cF + 1) hFrameIdentity_4)
      linarith
    have e : Real.exp Θ * Real.exp ((cF + 1) * Θ) = Real.exp ((cF + 2 : ℕ) * Θ) := by
      rw [← Real.exp_add]; congr 1; push_cast; ring
    calc (Q : ℝ) ≤ (3 * Real.exp Θ * sc.T ^ 10) * (3 * Real.exp ((cF + 1) * Θ)) := by
          rw [hQc]; exact mul_le_mul hA hB (by linarith) (by positivity)
      _ = 9 * sc.T ^ 10 * (Real.exp Θ * Real.exp ((cF + 1) * Θ)) := by ring
      _ = 9 * sc.T ^ 10 * Real.exp ((cF + 2 : ℕ) * Θ) := by rw [e]
  have hLogLePow_12 : Real.log Q ≤ 8 + 10 * Real.log sc.T + (cF + 2 : ℕ) * Θ := by
    have h9Impl : Real.log 9 ≤ 8 := by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 9)]
    calc Real.log Q ≤ Real.log (9 * sc.T ^ 10 * Real.exp ((cF + 2 : ℕ) * Θ)) := Real.log_le_log hQPos hleInProof
      _ = Real.log 9 + 10 * Real.log sc.T + (cF + 2 : ℕ) * Θ := by
          rw [Real.log_mul (by positivity) (Real.exp_pos _).ne', Real.log_mul (by norm_num) (by positivity),
            Real.log_pow, Real.log_exp]; push_cast; ring
      _ ≤ _ := by linarith
  set u := sc.T ^ (1 / 3000 : ℝ) with hu
  have hu0 : 0 ≤ u := Real.rpow_nonneg hT0Impl.le _
  have hPowNonnegIdentity : Θ ^ (cF + 2) ≤ u := by
    have h0 : (0 : ℝ) ≤ Θ ^ (cF + 2) := by positivity
    rw [hu, show (1 / 3000 : ℝ) = (3000 : ℝ)⁻¹ by norm_num, Real.le_rpow_inv_iff_of_pos h0 hT0Impl.le (by norm_num),
      show (3000 : ℝ) = ((3000 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, ← pow_mul]
    exact (pow_le_pow_right₀ hOneStrictBound_2 (by omega)).trans hS.hPowBound_11
  have hk : ((cF + 2 : ℕ) : ℝ) ≤ Θ ^ (cF + 2) := by
    have h2 : ((cF + 2 : ℕ) : ℝ) ≤ 2 ^ (cF + 2) := by exact_mod_cast (Nat.lt_two_pow_self).le
    exact h2.trans (pow_le_pow_left₀ (by norm_num) (by linarith [hS.leTransLe]) _)
  have hMulLeU : Θ ≤ u := (le_self_pow₀ hOneStrictBound_2 (by omega)).trans hPowNonnegIdentity
  have hbig : (10 : ℝ) ^ 4 ≤ u := by
    have h1 : Θ ^ 2 ≤ Θ ^ (cF + 2) := pow_le_pow_right₀ hOneStrictBound_2 (by omega)
    have h2 : (100 : ℝ) ^ 2 ≤ Θ ^ 2 := pow_le_pow_left₀ (by norm_num) hS.leTransLe 2
    linarith [show (10 : ℝ) ^ 4 = 100 ^ 2 by norm_num]
  have hLogBound_37 : Real.log sc.T ≤ 3000 * u := by
    have := Real.log_le_rpow_div hT0Impl.le (by norm_num : (0 : ℝ) < 1 / 3000)
    rw [hu]; linarith [show sc.T ^ (1 / 3000 : ℝ) / (1 / 3000) = 3000 * sc.T ^ (1 / 3000 : ℝ) by ring]
  have hu3 : u ^ 3 = sc.T ^ (1 / 1000 : ℝ) := by
    rw [hu, ← Real.rpow_natCast, ← Real.rpow_mul hT0Impl.le]; norm_num
  have hCardEqNames : ((cF + 2 : ℕ) : ℝ) * Θ ≤ u * u := mul_le_mul (hk.trans hPowNonnegIdentity) hMulLeU hFrameIdentity_4 hu0
  have e1 : 10 ^ 4 * u ≤ u * u := mul_le_mul_of_nonneg_right hbig hu0
  have e2 : 10 ^ 4 * (u * u) ≤ u ^ 3 := by
    rw [show u ^ 3 = u * (u * u) by ring]; exact mul_le_mul_of_nonneg_right hbig (by positivity)
  have differentiableOnEqExp : Real.log Q ≤ sc.T ^ (1 / 1000 : ℝ) := by rw [← hu3]; linarith
  have hLogEqBy_297 : Real.log Q ≤ sc.T := by
    refine differentiableOnEqExp.trans ?_
    calc sc.T ^ (1 / 1000 : ℝ) ≤ sc.T ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le coefficientNormInProof (by norm_num)
      _ = sc.T := Real.rpow_one _
  refine ⟨Q, inferInstance, ?_, differentiableOnEqExp, fun α => ?_⟩
  · calc (W : ℝ) * sc.T ^ 10 ≤ ((W : ℝ) + 1) * sc.T ^ 10 :=
          mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      _ ≤ _ := hPowEqLeCeil_7.trans hOneLeMul_3
  · obtain ⟨hon, hst, hle1, -⟩ := NatCastCeilEqCeilToNNRealOneTheory.ofApplyLeLog hS.hh hS.hη hS.existsCongr hS.ε_pos hS.cardDepLe hS.m_pos hS.hLogIdentity
      hS.finCasesEq α.2
    have hPowBound_79 : sc.Y ^ sc.n * ((expMulPos h η hS.hh hS.hη hS.existsCongr kl hMap).β * sc.T) ^ cF ≤ Q := by
      refine le_trans ?_ hQz
      refine mul_le_mul_of_nonneg_right ?_ (by positivity)
      exact (le_abs_self _).trans (abs_pow sc.Y sc.n).le
    exact hF w sc _ hCardEqBy_6 hHIdentity hS.isDedekindDomainNeIsIntegral.fderivEqElim hS.hExistsCongrBound_2 _ Q
      ⟨hst.1, hst.2.1, hst.2.2.1, fun k hk => hst.2.2.2 k (le_trans hS.natAbsLeSubgroup hk)⟩ hon hle1 hPowBound_79 hLogEqBy_297

end ArtinLSeries.Base.SubringMatrixCondition_2.LeRpowInvIffOfPosMPosTheory
