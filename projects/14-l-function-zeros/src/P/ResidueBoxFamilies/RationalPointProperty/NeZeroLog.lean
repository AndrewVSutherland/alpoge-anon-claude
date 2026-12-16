module
public import P.ResidueBoxFamilies.RationalPointProperty.Matrix2
public import P.ResidueBoxFamilies.RampProfiles.ExistsNeZeroMeasurableCondition
public import P.ResidueBoxFamilies.ProductApproximation.ExpToNat
public import P.BoxTileEstimates.SaturatedSystems.CoefficientNormLeTrans

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace ArtinLSeries.Base.HjjMPosTheory

open ZeroFreeHalfPlane ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction ArtinLSeries.Base

theorem hjjSubringIdentity {η : ℝ} {m i kl hMap : ℕ} (hη : 0 < η) (hm : 1 ≤ m) (hLogIdentity_7 : Real.log 2 / η ≤ hMap) :
    (matrixInProof_128 η m i).SubringLamCondition m (-(kl : ℤ)) hMap := by
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro k j j' hjj'
    simp only [matrixInProof_128, RampProfiles.subringIdentity]
    split_ifs
    · apply Real.toNNReal_le_toNNReal
      have h1 : (j : ℝ) ≤ j' := by exact_mod_cast hjj'
      have h2 := div_le_div_of_nonneg_right (by linarith : (i : ℝ) + j ≤ i + j') hm0.le
      linarith
    · exact le_rfl
  · intro j k
    simp only [matrixInProof_128, RampProfiles.subringIdentity]
    split_ifs
    · rw [Real.toNNReal_le_one]
      have : 0 ≤ ((i : ℝ) + j) / m := by positivity
      linarith
    · exact zero_le_one
  · intro j k hj
    simp only [matrixInProof_128, RampProfiles.subringIdentity]
    split_ifs
    · rw [Real.toNNReal_eq_zero, sub_nonpos, le_div_iff₀ hm0]
      have h1 : (m : ℝ) ≤ j := by exact_mod_cast hj
      have h2 : (0 : ℝ) ≤ i := by positivity
      linarith
    · rfl
  · intro j k hNeInProof
    have hb : RampProfiles.ExpCondition_6 η k := by
      by_contra hb
      exact hNeInProof (by simp [matrixInProof_128, hb])
    obtain ⟨h1, h2⟩ := hb
    constructor
    · have hk0Impl : (0 : ℤ) ≤ k := by
        by_contra hk
        have hk' : (k : ℝ) ≤ -1 := by exact_mod_cast (by omega : k ≤ -1)
        have : Real.exp (k * η) ≤ 1 := Real.exp_le_one_iff.2 (by nlinarith)
        linarith
      omega
    · have h3 : ((k : ℝ) + 1) * η ≤ Real.log (8 / 5) := by
        have := Real.log_le_log (Real.exp_pos _) h2
        rwa [Real.log_exp] at this
      have h4 : Real.log (8 / 5) < Real.log 2 := Real.log_lt_log (by norm_num) (by norm_num)
      have h6Impl : (k : ℝ) + 1 < Real.log 2 / η := by
        rw [lt_div_iff₀ hη]
        linarith
      have h7 : (k : ℝ) < ((hMap : ℤ) : ℝ) := by push_cast; linarith
      exact_mod_cast h7

theorem neZeroLog (hH : ZeroFreeHalfPlane.NeZeroMeasurableConditionCondition) : ∀ ce : ℕ, ∃ c₀ : ℕ, ∀ c : ℕ, c₀ ≤ c →
    ∀ (C : ℕ) (B x : ℝ) (w : ZeroFreeHalfPlane.PairMemDomUpperData) (sc : UltrafilterTendstoAtTopRepData) (h η ε Θ : ℝ) (m κ kl hMap N R : ℕ),
    InjectiveMulVecCondition ce C c B x sc h η ε Θ m κ kl hMap N R →
    ∀ (Q : ℕ) [NeZero Q], (h * sc.T) ^ c ≤ Q → 3 * sc.n * Real.log sc.Y ≤ Real.log Q →
      Real.log Q ≤ sc.T ^ (1 / 1000 : ℝ) → ∀ i : ℕ, Nonempty (w.AtTopMeasureCondition sc Q ((matrixInProof_128 η m i).of_applyInProof h η)) := by
  intro ce
  obtain ⟨cF, hF⟩ := BoxShearEstimates.MeasurableCeilLtSelfPowTheory.existsNeZeroMeasurableCondition hH ce
  refine ⟨max (2 * cF) 1, fun c hc => ?_⟩
  intro C B x w sc h η ε Θ m κ kl hMap N R hS Q _ hQ h3 hLogLePow_12 i
  have hMulEqLeTrans_18 : 2 * cF ≤ c := le_trans (le_max_left _ _) hc
  have hcF : cF ≤ c := by omega
  have hSet := hS.isDedekindDomainNeIsIntegral
  have hTBound_2 : (100 : ℝ) ≤ sc.T := sc.tEqLeSelfPowLe
  have coefficientNormInProof : (1 : ℝ) ≤ sc.T := by linarith
  have hh1Impl : 1 ≤ h := le_trans (one_le_pow₀ coefficientNormInProof) hSet.hPowLeH
  have listHeightLog : 0 < h := hS.hh
  have hMulEqOneLeMulOfOneLeOfOneLe : 1 ≤ h * sc.T := by nlinarith
  have hValueNonneg_21 : 0 < η := hS.hη
  have hLe_62 : η ≤ 1 / 50 := hS.existsCongr
  have hHahnSeriesIdentity : 1 ≤ sc.Y := by
    obtain ⟨P, hP⟩ : sc.ω.S.Nonempty := Finset.nonempty_of_sum_ne_zero (by rw [sc.ω.expLeAdd]; norm_num)
    have h1 := (sc.existsComputableEffectiveCase P hP)
    have h2 : 1 ≤ sc.lo := le_trans (one_le_pow₀ hMulEqOneLeMulOfOneLeOfOneLe) hSet.mulBoundInProof_2
    linarith [h1.1, h1.2]
  have hEvalEqZero : BoxShearEstimates.MeasurableCeilLtSelfPowTheory.expToNat listHeightLog hValueNonneg_21 hLe_62 (-(kl : ℤ)) (hMap : ℤ) = hS.normLePow := by
    simp only [InjectiveMulVecCondition.normLePow, expMulPos, BoxShearEstimates.MeasurableCeilLtSelfPowTheory.expToNat]
    congr 1
    · push_cast
      ring_nf
    · first
        | omega
        | (rw [show ((hMap : ℤ) - -(kl : ℤ)) = ((kl + hMap : ℕ) : ℤ) by push_cast; ring]
           exact Int.toNat_natCast _)
  have formHeightInProof_10 : hS.normLePow.β ≤ h := by
    simp only [InjectiveMulVecCondition.normLePow, expMulPos]
    have existsDenCast : (0 : ℝ) ≤ kl * η := by positivity
    have : Real.exp (-(kl * η)) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
    nlinarith
  have filterInProof_54 : 0 < hS.normLePow.β := hS.normLePow.hValuePos
  have hLogIdentity_7 : Real.log 2 / η ≤ hMap := by rw [hS.hLogIdentity]; exact Nat.le_ceil _
  obtain ⟨hIs, hle, hdiscInProof_2, -⟩ := BoxShearEstimates.MeasurableCeilLtSelfPowTheory.measurableConditionOfApply_2 (matrixInProof_128 η m i) (hjjSubringIdentity hValueNonneg_21 hS.m_pos hLogIdentity_7)
    listHeightLog hValueNonneg_21 hLe_62
  rw [hEvalEqZero] at hdiscInProof_2
  have hAevalIdentity_69 : MeasurableCondition sc.n ((matrixInProof_128 η m i).of_applyInProof h η) :=
    ⟨hIs.1, hIs.2.1, hIs.2.2.1, fun j hj => hIs.2.2.2 j (le_trans hS.natAbsLeSubgroup hj)⟩
  have logInProof_149 : 0 ≤ hS.normLePow.β * sc.T := by positivity
  have hB : (hS.normLePow.β * sc.T) ^ cF ≤ (h * sc.T) ^ cF :=
    pow_le_pow_left₀ logInProof_149 (mul_le_mul_of_nonneg_right formHeightInProof_10 (by linarith)) cF
  have hG : (hS.normLePow.β * sc.T) ^ cF ≤ sc.G := by
    rcases le_total (hS.normLePow.β * sc.T) 1 with hle1 | hProdEqBy
    · exact le_trans (pow_le_one₀ logInProof_149 hle1) (le_trans (one_le_pow₀ hMulEqOneLeMulOfOneLeOfOneLe) hSet.hPowBound_5)
    · exact le_trans (pow_le_pow_right₀ hProdEqBy hcF) hS.hExistsCongrBound
  have hQ1Impl : (1 : ℝ) ≤ Q := by exact_mod_cast Nat.one_le_iff_ne_zero.2 (NeZero.ne Q)
  have hAevalGtElim : (0 : ℝ) < Q := by linarith
  have hSqrtBound_2 : 0 < sc.Y ^ sc.n := by positivity
  have hA : (sc.Y ^ sc.n) ^ 3 ≤ (Q : ℝ) := by
    rw [← Real.log_le_log_iff (by positivity) hAevalGtElim, Real.log_pow, Real.log_pow]
    push_cast
    linarith
  have hB2 : ((hS.normLePow.β * sc.T) ^ cF) ^ 2 ≤ (Q : ℝ) := by
    calc ((hS.normLePow.β * sc.T) ^ cF) ^ 2 ≤ ((h * sc.T) ^ cF) ^ 2 := pow_le_pow_left₀ (by positivity) hB 2
      _ = (h * sc.T) ^ (2 * cF) := by rw [← pow_mul, Nat.mul_comm cF 2]
      _ ≤ (h * sc.T) ^ c := pow_le_pow_right₀ hMulEqOneLeMulOfOneLeOfOneLe hMulEqLeTrans_18
      _ ≤ Q := hQ
  have hMulLeAlgebraicNumbers : sc.Y ^ sc.n * (hS.normLePow.β * sc.T) ^ cF ≤ Q := by
    refine le_of_pow_le_pow_left₀ (n := 6) (by norm_num) hAevalGtElim.le ?_
    calc (sc.Y ^ sc.n * (hS.normLePow.β * sc.T) ^ cF) ^ 6
        = ((sc.Y ^ sc.n) ^ 3) ^ 2 * (((hS.normLePow.β * sc.T) ^ cF) ^ 2) ^ 3 := by ring
      _ ≤ (Q : ℝ) ^ 2 * (Q : ℝ) ^ 3 :=
        mul_le_mul (pow_le_pow_left₀ (by positivity) hA 2) (pow_le_pow_left₀ (by positivity) hB2 3)
          (by positivity) (by positivity)
      _ = (Q : ℝ) ^ 5 := by ring
      _ ≤ (Q : ℝ) ^ 6 := pow_le_pow_right₀ hQ1Impl (by norm_num)
  have hLogBound_37 : Real.log Q ≤ sc.T := by
    refine le_trans hLogLePow_12 ?_
    calc sc.T ^ (1 / 1000 : ℝ) ≤ sc.T ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le coefficientNormInProof (by norm_num)
      _ = sc.T := Real.rpow_one _
  exact hF w sc hS.normLePow (FullImpl.MulLeMulOfNonnegLeftCeilMonoTheory.TsubLeTsubRightTsubLeSelfTheory.coefficientNormOneLePow hcF hS.wide) hG hSet.fderivEqElim hS.hExistsCongrBound_2 _ Q hAevalIdentity_69 hdiscInProof_2 hle
    hMulLeAlgebraicNumbers hLogBound_37

end ArtinLSeries.Base.HjjMPosTheory
