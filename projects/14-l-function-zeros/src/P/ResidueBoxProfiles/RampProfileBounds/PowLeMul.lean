module
public import P.ResidueBoxProfiles.RampProfileBounds.EnvRLe

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinLSeries.CutOutInWeightImpl.EnvBoxTheory_3

open ZeroFreeHalfPlane ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction ArtinLSeries.FamilyOperations ArtinLSeries.ProjectiveLineCones ArtinLSeries.CutOutInWeightImpl

theorem powLeMul_22 {sc : UltrafilterTendstoAtTopRepData} (hT : ResidueFamilyEstimates.TendstoNhdsCondition sc) {M t : ℝ} (hM₁ : 1 ≤ M) (hM : M ≤ sc.T ^ (1 / 1000 : ℝ))
    (ht : sc.T ≤ t) :
    2 / t + 2 * ZeroFreeHalfPlane.toFunToLex (M * sc.T ^ (-10 : ℝ)) (sc.T ^ (1 / 2000 : ℝ)) ≤ 2 * ResidueFamilyEstimates.oneInProof sc 8 := by
  set T := sc.T with hTdef
  have hTBound_2 : (100 : ℝ) ≤ T := sc.tEqLeSelfPowLe
  have hT0Impl : 0 < T := by linarith
  have coefficientNormInProof : (1 : ℝ) ≤ T := by linarith
  have hM0Impl : 0 ≤ M := by linarith
  have hLogLePow_14 : M ≤ T ^ (1 : ℝ) :=
    hM.trans (Real.rpow_le_rpow_of_exponent_le coefficientNormInProof (by norm_num))
  have inlInProof_57 : 0 ≤ M * T ^ (-10 : ℝ) := mul_nonneg hM0Impl (Real.rpow_nonneg hT0Impl.le _)
  have hτ : M * T ^ (-10 : ℝ) ≤ T ^ (-9 : ℝ) := by
    calc M * T ^ (-10 : ℝ) ≤ T ^ (1 : ℝ) * T ^ (-10 : ℝ) :=
          mul_le_mul_of_nonneg_right hLogLePow_14 (Real.rpow_nonneg hT0Impl.le _)
      _ = T ^ (-9 : ℝ) := by rw [← Real.rpow_add hT0Impl]; norm_num
  have ltTransPolynomialIdentityLt : (M * T ^ (-10 : ℝ)) ^ ((3 : ℝ) / 4) ≤ T ^ (-6 : ℝ) := by
    calc (M * T ^ (-10 : ℝ)) ^ ((3 : ℝ) / 4) ≤ (T ^ (-9 : ℝ)) ^ ((3 : ℝ) / 4) :=
          Real.rpow_le_rpow inlInProof_57 hτ (by norm_num)
      _ = T ^ (-27 / 4 : ℝ) := by rw [← Real.rpow_mul hT0Impl.le]; norm_num
      _ ≤ T ^ (-6 : ℝ) := Real.rpow_le_rpow_of_exponent_le coefficientNormInProof (by norm_num)
  have hh : T ^ (1 / 2000 : ℝ) ≤ T ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le coefficientNormInProof (by norm_num)
  have hLogCard_2 : M * T ^ (-10 : ℝ) * T ^ (1 / 2000 : ℝ) ≤ T ^ (-6 : ℝ) := by
    calc M * T ^ (-10 : ℝ) * T ^ (1 / 2000 : ℝ) ≤ T ^ (-9 : ℝ) * T ^ (1 : ℝ) :=
          mul_le_mul hτ hh (Real.rpow_nonneg hT0Impl.le _) (Real.rpow_nonneg hT0Impl.le _)
      _ = T ^ (-8 : ℝ) := by rw [← Real.rpow_add hT0Impl]; norm_num
      _ ≤ T ^ (-6 : ℝ) := Real.rpow_le_rpow_of_exponent_le coefficientNormInProof (by norm_num)
  have hsq : (2 * T ^ (-3 : ℝ)) ^ 2 = 4 * T ^ (-6 : ℝ) := by
    rw [mul_pow, ← Real.rpow_natCast (T ^ (-3 : ℝ)), ← Real.rpow_mul hT0Impl.le]; norm_num
  have hk : ZeroFreeHalfPlane.toFunToLex (M * T ^ (-10 : ℝ)) (T ^ (1 / 2000 : ℝ)) ≤ 2 * T ^ (-3 : ℝ) := by
    unfold ZeroFreeHalfPlane.toFunToLex
    calc Real.sqrt (3 * (M * T ^ (-10 : ℝ)) ^ ((3 : ℝ) / 4)
          + M * T ^ (-10 : ℝ) * T ^ (1 / 2000 : ℝ))
        ≤ Real.sqrt ((2 * T ^ (-3 : ℝ)) ^ 2) := by
          apply Real.sqrt_le_sqrt; rw [hsq]; linarith
      _ = 2 * T ^ (-3 : ℝ) := Real.sqrt_sq (by positivity)
  have h3 : T ^ (-3 : ℝ) ≤ T ^ (-1 : ℝ) := Real.rpow_le_rpow_of_exponent_le coefficientNormInProof (by norm_num)
  have hinv : T ^ (-1 : ℝ) = 1 / T := by rw [Real.rpow_neg_one, one_div]
  have htT : 2 / t ≤ 2 / T := div_le_div_of_nonneg_left (by norm_num) hT0Impl ht
  have hs : (3 : ℝ) ≤ T ^ (1 / 2 : ℝ) := by
    rw [← Real.sqrt_eq_rpow]; rw [Real.le_sqrt (by norm_num) hT0Impl.le]; linarith
  have hfin : 3 * T ^ (-1 : ℝ) ≤ T ^ (-((1 / 3 : ℝ) ^ 8)) := by
    calc 3 * T ^ (-1 : ℝ) ≤ T ^ (1 / 2 : ℝ) * T ^ (-1 : ℝ) :=
          mul_le_mul_of_nonneg_right hs (Real.rpow_nonneg hT0Impl.le _)
      _ = T ^ (-1 / 2 : ℝ) := by rw [← Real.rpow_add hT0Impl]; norm_num
      _ ≤ T ^ (-((1 / 3 : ℝ) ^ 8)) := Real.rpow_le_rpow_of_exponent_le coefficientNormInProof (by norm_num)
  have hErrBound : ResidueFamilyEstimates.oneInProof sc 8 = T ^ (-((1 / 3 : ℝ) ^ 8)) := rfl
  rw [hErrBound]
  have : 2 / T = 2 * T ^ (-1 : ℝ) := by rw [hinv]; ring
  nlinarith [hk, h3, htT, hfin, this]

end ArtinLSeries.CutOutInWeightImpl.EnvBoxTheory_3
