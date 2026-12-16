module

public import P.ResidueBoxFamilies.ProductApproximation.PowBound
public import P.ResidueBoxFamilies.ProductApproximation.ULeLog
public import P.BoxTileEstimates.ModulusFrames.Frame
public import P.ResidueBoxFamilies.ProductApproximation.ExpToNat

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinLSeries.CutOutInWeightImpl.SubringCondition_2.LogLeLogIffPowLeTheory

open ZeroFreeHalfPlane ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction ArtinLSeries.FamilyOperations ArtinLSeries.BoxShearEstimates

theorem sNeToFinset : ∀ c' : ℕ, ∃ naturalInProof_34 C₀ : ℕ, ∀ ce : ℕ, naturalInProof_34 ≤ ce → ∃ c : ℕ, ∀ {B x carrierInProof_13 Θ : ℝ} {sc : UltrafilterTendstoAtTopRepData} {h η : ℝ}
    {M : ℕ} {z : ℝ} (hh : 0 < h) (hη : 0 < η) (existsCongr : η ≤ 1 / 50), 1 ≤ x → MetricSpaceCountablePolynomialDep ce c C₀ B x carrierInProof_13 Θ sc h η M →
    100 ≤ z → z ≤ carrierInProof_13 → sc.n * Real.log sc.Y ≤ z → ArtinLSeries.SubmoduleSubmoduleConditionCondition c' sc (ArtinLSeries.BoxShearEstimates.MeasurableCeilLtSelfPowTheory.expToNat hh hη existsCongr 0 (FilterExpCondition.logInProof_3 η)) Θ z := by
  intro c'
  refine ⟨c', 3, fun ce hce => ⟨c' + 1, ?_⟩⟩
  intro B x carrierInProof_13 Θ sc h η M z hh hη existsCongr hx st hz submoduleFrame_36 hnz
  have hcc : c' ≤ c' + 1 := by omega
  have coefficientNormInProof : (1 : ℝ) ≤ sc.T := le_trans (by norm_num) sc.tEqLeSelfPowLe
  have hOneStrictBound_2 : (1 : ℝ) ≤ Θ := le_trans (by norm_num) st.step.ge
  have hPowBound_3 : Θ ≤ sc.T := le_trans (le_self_pow₀ hOneStrictBound_2 (by omega)) st.step.pow_le
  have hh1Impl : (1 : ℝ) ≤ h := (one_le_pow₀ coefficientNormInProof).trans st.isDedekindDomainNeIsIntegral.hPowLeH
  have hhT : (1 : ℝ) ≤ h * sc.T := by nlinarith
  set g := ArtinLSeries.BoxShearEstimates.MeasurableCeilLtSelfPowTheory.expToNat hh hη existsCongr 0 (FilterExpCondition.logInProof_3 η) with hg
  have hβ : g.β = h := by
    show h * Real.exp (((0 : ℤ) : ℝ) * η) = h
    simp
  have hLogEqLogLtLog : 0 < Real.log 1.8 := Real.log_pos (by norm_num)
  have hLogEqLogNonneg_24 : Real.log 1.8 ≤ 0.8 := by
    have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 1.8)
    linarith
  have hPowDistinct : (0 : ℤ) ≤ FilterExpCondition.logInProof_3 η - 0 := by
    rw [sub_zero]
    exact Int.ceil_nonneg (div_nonneg hLogEqLogLtLog.le hη.le)
  have hSubgroupBound : ((g.K : ℕ) : ℤ) = FilterExpCondition.logInProof_3 η := by
    show (((FilterExpCondition.logInProof_3 η - 0).toNat : ℕ) : ℤ) = _
    rw [Int.toNat_of_nonneg hPowDistinct, sub_zero]
  have hMulDistinct_2 : (g.K : ℝ) = ((FilterExpCondition.logInProof_3 η : ℤ) : ℝ) := by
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
    have hinv : η⁻¹ ≤ Θ := st.step.eta
    have h1 : Real.log 1.8 / η = Real.log 1.8 * η⁻¹ := div_eq_mul_inv _ _
    have h2 := mul_le_mul hLogEqLogNonneg_24 hinv (inv_nonneg.2 hη.le) (by norm_num)
    have h3 : (100 : ℝ) ≤ Θ := st.step.ge
    linarith
  have hExpEqBy_51 : Real.exp (1 / 50) ≤ 10 / 9 := by
    have h1 := Real.abs_exp_sub_one_sub_id_le (x := 1 / 50) (by rw [abs_of_pos (by norm_num)]; norm_num)
    linarith [(abs_le.1 h1).2]
  have hExpEqExpLeExp : Real.exp (g.K * g.η) ≤ 2 := by
    show Real.exp ((g.K : ℝ) * η) ≤ 2
    have h1 : Real.exp ((g.K : ℝ) * η) ≤ Real.exp (Real.log 1.8 + η) := Real.exp_le_exp.2 expInProof_150
    rw [Real.exp_add, Real.exp_log (by norm_num)] at h1
    have h2 : Real.exp η ≤ Real.exp (1 / 50) := Real.exp_le_exp.2 existsCongr
    linarith
  have hContinuousEqContinuousCircleMap : (sc.T ^ (c' + 1))⁻¹ ≤ (sc.T ^ c')⁻¹ := inv_anti₀ (by positivity) (pow_le_pow_right₀ coefficientNormInProof hcc)
  have hAddLeFoldl : ParWidthFactorialBoundTestData c' sc g := by
    show (_ ∧ _) ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _
    refine ⟨⟨?_, ?_⟩, hPowEqBy_32.trans hPowBound_3, hExpEqExpLeExp.trans (by linarith [sc.tEqLeSelfPowLe]), ?_, ?_, ?_, st.isDedekindDomainNeIsIntegral.realInProof_7,
      fun P hP => ⟨(st.isDedekindDomainNeIsIntegral.thin P hP).1, (st.isDedekindDomainNeIsIntegral.thin P hP).2.trans ?_⟩, st.isDedekindDomainNeIsIntegral.powBoundInProof_17⟩
    · rw [st.isDedekindDomainNeIsIntegral.fderivEqElim]
      exact inv_anti₀ (by positivity) (pow_le_pow_right₀ coefficientNormInProof hce)
    · rw [hβ]
      exact st.isDedekindDomainNeIsIntegral.hLe_13
    · rw [hβ]
      exact (pow_le_pow_right₀ coefficientNormInProof hcc).trans st.isDedekindDomainNeIsIntegral.hPowLeH
    · rw [hβ]
      exact (pow_le_pow_right₀ hhT hcc).trans st.isDedekindDomainNeIsIntegral.mulBoundInProof_2
    · rw [hβ]
      exact (pow_le_pow_right₀ hhT hcc).trans st.isDedekindDomainNeIsIntegral.hPowBound
    · exact mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg _)
  have hn : (sc.n : ℝ) ≤ z := by
    obtain ⟨P, hP⟩ : sc.ω.S.Nonempty := by
      by_contra hNeInProof
      rw [Finset.not_nonempty_iff_eq_empty] at hNeInProof
      have h1 := sc.ω.expLeAdd
      rw [hNeInProof, Finset.sum_empty] at h1
      norm_num at h1
    have h7 : (7 : ℝ) ≤ sc.Y := by
      have h1 : (7 : ℝ) ≤ ((P : ℕ) : ℝ) := by exact_mod_cast sc.ω.naturalInProof P hP
      exact le_trans h1 (sc.existsComputableEffectiveCase P hP).2
    have hExpIdentity_2 : Real.exp 1 ≤ 3 := by
      have h1 := Real.abs_exp_sub_one_sub_id_le (x := 1) (by norm_num)
      linarith [(abs_le.1 h1).2]
    have hLogBound_41 : 1 ≤ Real.log sc.Y := by
      calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
        _ ≤ Real.log sc.Y := Real.log_le_log (Real.exp_pos 1) (by linarith)
    have hn0Impl : (0 : ℝ) ≤ sc.n := Nat.cast_nonneg _
    nlinarith
  refine ⟨hAddLeFoldl, hz, submoduleFrame_36.trans st.hLe_14, (pow_le_pow_right₀ hOneStrictBound_2 hcc).trans st.step.pow_le, hn, hnz, hPowEqBy_32, hExpEqExpLeExp,
    ?_, ?_⟩
  · show η ≤ (z ^ 3)⁻¹
    have hz0Impl : (0 : ℝ) < z := by linarith
    have h1 : carrierInProof_13 ^ (-((3 : ℕ) : ℝ)) = (carrierInProof_13 ^ 3)⁻¹ := by
      rw [Real.rpow_neg (by linarith [st.hLe_20]), Real.rpow_natCast]
    have h2 := st.hLe_3
    rw [h1] at h2
    exact h2.trans (inv_anti₀ (pow_pos hz0Impl 3) (pow_le_pow_left₀ hz0Impl.le submoduleFrame_36 3))
  · rw [hβ]
    exact (pow_le_pow_right₀ hhT hcc).trans st.isDedekindDomainNeIsIntegral.hPowBound_5

end ArtinLSeries.CutOutInWeightImpl.SubringCondition_2.LogLeLogIffPowLeTheory
