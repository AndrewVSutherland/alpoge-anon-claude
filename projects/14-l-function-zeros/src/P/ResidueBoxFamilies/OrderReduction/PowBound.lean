module

public import P.ResidueBoxFamilies.OrderReduction.PadicAlgCl

@[expose] public section

open scoped NNReal

noncomputable section

namespace ArtinLSeries.BoxShearEstimates.MaxCasesThinTheory

open ZeroFreeHalfPlane ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction ArtinLSeries.BoxShearEstimates

theorem mulLeMulOfNonnegLeftCastNonneg_3 {ω : TotalDegreeRegularCondition} {Y : ℕ} {ζ ζ' : ℝ} (h : ω.ValFrameCondition Y ζ) (hζ : ζ ≤ ζ') : ω.ValFrameCondition Y ζ' := by
  intro P hP
  obtain ⟨h1, h2⟩ := h P hP
  refine ⟨h1, h2.trans ?_⟩
  exact mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg Y)

theorem powBoundInProof_745 {c c' : ℕ} (hc : 2 * c' + 10 ≤ c) {Θ : ℝ} {sc : UltrafilterTendstoAtTopRepData} {h η : ℝ} {M : ℕ}
    (hE : padicAlgCl c Θ sc h η M) {t : ℝ≥0} (ht : sc.T ^ c ≤ (t : ℝ)) (intermediateFieldAdjoin_53 : (t : ℝ) ≤ h) :
    padicAlgCl c' Θ sc h η M ∧ sc.T ^ c' ≤ (t : ℝ) ∧ ((t : ℝ) * sc.G * sc.T) ^ c' ≤ sc.ω.Λ ∧
      sc.e ≤ (sc.T ^ c')⁻¹ ∧ sc.T ^ 10 ≤ (t : ℝ) ∧ 1 ≤ t := by
  have hT : (10 : ℝ) ^ 5000 ≤ sc.T := hE.subfieldIdentity_2.1
  have coefficientNormInProof : 1 ≤ sc.T := le_trans (one_le_pow₀ (by norm_num)) hT
  have hcc : c' ≤ c := by omega
  have h10Impl : 10 ≤ c := by omega
  have isPreconnectedInProof_12 : sc.T ^ c' ≤ sc.T ^ c := pow_le_pow_right₀ coefficientNormInProof hcc
  have hScEqHT_2 : 1 ≤ sc.T ^ c := one_le_pow₀ coefficientNormInProof
  have hh1Impl : 1 ≤ h := hScEqHT_2.trans hE.maxBound
  have hhT : 1 ≤ h * sc.T := one_le_mul_of_one_le_of_one_le hh1Impl coefficientNormInProof
  have hG1Impl : 1 ≤ sc.G := coefficientNormInProof.trans sc.maxBound
  have hΘ : 1 ≤ Θ := by
    have h3 : Real.exp 1 ≤ sc.T := by
      have he := Real.exp_one_lt_d9
      norm_num at he
      have realInProof_81 : (3 : ℝ) ≤ sc.T :=
        le_trans (le_trans (by norm_num : (3 : ℝ) ≤ 10) (le_self_pow₀ (by norm_num) (by norm_num))) hT
      exact le_of_lt (lt_of_lt_of_le (he.trans (by norm_num)) realInProof_81)
    have differentiableOnEqExp : (1 : ℝ) ≤ Real.log sc.T :=
      calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
        _ ≤ Real.log sc.T := Real.log_le_log (Real.exp_pos 1) h3
    exact differentiableOnEqExp.trans hE.logBound_22
  have hPowEqInvAnti_5 : (sc.T ^ c)⁻¹ ≤ (sc.T ^ c')⁻¹ := inv_anti₀ (by positivity) isPreconnectedInProof_12
  have hcR : -(c : ℝ) ≤ -(c' : ℝ) := by
    have : (c' : ℝ) ≤ c := by exact_mod_cast hcc
    linarith
  have hMaxEqBy_2 : padicAlgCl c' Θ sc h η M :=
    { subfieldIdentity_2 := hE.subfieldIdentity_2
      addLeLog := hE.addLeLog.trans hPowEqInvAnti_5
      hLe_13 := hE.hLe_13
      mulBoundInProof_2 := (pow_le_pow_right₀ hhT hcc).trans hE.mulBoundInProof_2
      hPowBound := (pow_le_pow_right₀ hhT hcc).trans hE.hPowBound
      realInProof_7 := hE.realInProof_7
      thin := mulLeMulOfNonnegLeftCastNonneg_3 hE.thin hPowEqInvAnti_5
      powBoundInProof_17 := hE.powBoundInProof_17
      hPowBound_5 := (pow_le_pow_right₀ hhT hcc).trans hE.hPowBound_5
      hPowBound_10 := (pow_le_pow_right₀ hΘ hcc).trans hE.hPowBound_10
      maxBound := isPreconnectedInProof_12.trans hE.maxBound
      hCardLePow := hE.hCardLePow
      hValuePos_2 := hE.hValuePos_2
      hLe_3 := hE.hLe_3.trans (Real.rpow_le_rpow_of_exponent_le hΘ hcR)
      logBound_22 := hE.logBound_22
      hLogBound_13 := hE.hLogBound_13
      hLogBound_7 := hE.hLogBound_7
      hPowBound_8 := hE.hPowBound_8
      hPowBound_16 := (pow_le_pow_right₀ hG1Impl hcc).trans hE.hPowBound_16 }
  refine ⟨hMaxEqBy_2, isPreconnectedInProof_12.trans ht, ?_, hE.addLeLog.trans hPowEqInvAnti_5, (pow_le_pow_right₀ coefficientNormInProof h10Impl).trans ht, ?_⟩
  · have ht0Impl : (0 : ℝ) ≤ t := NNReal.coe_nonneg t
    have hT0Impl : (0 : ℝ) ≤ sc.T := zero_le_one.trans coefficientNormInProof
    have hG0Impl : (0 : ℝ) ≤ sc.G := zero_le_one.trans hG1Impl
    have hm1 : 1 ≤ max (h * sc.T) sc.G := hhT.trans (le_max_left _ _)
    have hprodImpl : (t : ℝ) * sc.G * sc.T ≤ max (h * sc.T) sc.G * max (h * sc.T) sc.G :=
      calc (t : ℝ) * sc.G * sc.T = ((t : ℝ) * sc.T) * sc.G := by ring
        _ ≤ (h * sc.T) * sc.G :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right intermediateFieldAdjoin_53 hT0Impl) hG0Impl
        _ ≤ max (h * sc.T) sc.G * max (h * sc.T) sc.G :=
          mul_le_mul (le_max_left _ _) (le_max_right _ _) hG0Impl (zero_le_one.trans hm1)
    have hpowImpl : ((t : ℝ) * sc.G * sc.T) ^ c' ≤ max (h * sc.T) sc.G ^ c :=
      calc ((t : ℝ) * sc.G * sc.T) ^ c'
          ≤ (max (h * sc.T) sc.G * max (h * sc.T) sc.G) ^ c' :=
            pow_le_pow_left₀ (mul_nonneg (mul_nonneg ht0Impl hG0Impl) hT0Impl) hprodImpl c'
        _ = max (h * sc.T) sc.G ^ (2 * c') := by rw [← sq, ← pow_mul]
        _ ≤ max (h * sc.T) sc.G ^ c := pow_le_pow_right₀ hm1 (by omega)
    refine hpowImpl.trans ?_
    rcases max_cases (h * sc.T) sc.G with ⟨hmxImpl, _⟩ | ⟨hmxImpl, _⟩
    · rw [hmxImpl]; exact hE.hPowBound
    · rw [hmxImpl]; exact hE.hPowBound_16
  · have h1t : (1 : ℝ) ≤ t := hScEqHT_2.trans ht
    exact_mod_cast h1t

end ArtinLSeries.BoxShearEstimates.MaxCasesThinTheory
