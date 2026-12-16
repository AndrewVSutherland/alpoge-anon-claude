module

public import P.ResidueBoxProfiles.ShiftedFamilyCores.MulVec

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinLSeries.ShiftedCoefficientFamilies.MeasureTheoryBigOperatorsTheory_2

open ZeroFreeHalfPlane ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction ArtinLSeries.ProjectiveLineCones ArtinLSeries.Filter ArtinLSeries.FamilyOperations ArtinLSeries.ShiftedCoefficientFamilies

variable {w : ZeroFreeHalfPlane.PairMemDomUpperData}

theorem powBoundInProof_1023 {sc : UltrafilterTendstoAtTopRepData} (hscImpl : ResidueFamilyEstimates.TendstoNhdsCondition sc) : (200 : ℝ) ≤ sc.T ^ (1 / 1100 : ℝ) := by
  have hT : (10 : ℝ) ^ 5000 ≤ sc.T := hscImpl.1
  have h1 : (200 : ℝ) ^ 1100 ≤ sc.T := by
    calc (200 : ℝ) ^ 1100 ≤ (10 ^ 3) ^ 1100 := pow_le_pow_left₀ (by norm_num) (by norm_num) 1100
      _ = 10 ^ 3300 := by rw [← pow_mul]
      _ ≤ 10 ^ 5000 := pow_le_pow_right₀ (by norm_num) (by norm_num)
      _ ≤ sc.T := hT
  have h2 : ((200 : ℝ) ^ 1100) ^ (1 / 1100 : ℝ) = 200 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
    norm_num
  calc (200 : ℝ) = ((200 : ℝ) ^ 1100) ^ (1 / 1100 : ℝ) := h2.symm
    _ ≤ sc.T ^ (1 / 1100 : ℝ) := Real.rpow_le_rpow (by positivity) h1 (by norm_num)

theorem completionIdentityLeSize {sc : UltrafilterTendstoAtTopRepData} (hscImpl : ResidueFamilyEstimates.TendstoNhdsCondition sc) {a b : ℝ} (hab : 1 / 1100 ≤ b - a) :
    200 * sc.T ^ (-b) ≤ sc.T ^ (-a) := by
  have coefficientNormInProof : (1 : ℝ) ≤ sc.T := le_trans (one_le_pow₀ (by norm_num)) hscImpl.1
  have hT0Impl : (0 : ℝ) < sc.T := by linarith
  have h1 : (200 : ℝ) ≤ sc.T ^ (b - a) :=
    (powBoundInProof_1023 hscImpl).trans (Real.rpow_le_rpow_of_exponent_le coefficientNormInProof hab)
  have h2 : sc.T ^ (-a) = sc.T ^ (b - a) * sc.T ^ (-b) := by
    rw [← Real.rpow_add hT0Impl]
    congr 1
    ring
  rw [h2]
  exact mul_le_mul_of_nonneg_right h1 (Real.rpow_nonneg hT0Impl.le _)

theorem powIdentity_166 {sc : UltrafilterTendstoAtTopRepData} (k : ℕ) : ResidueFamilyEstimates.oneInProof sc k = sc.T ^ (-((1 / 3 : ℝ) ^ k)) := rfl

theorem powBoundInProof_161 {sc : UltrafilterTendstoAtTopRepData} (hscImpl : ResidueFamilyEstimates.TendstoNhdsCondition sc) :
    sc.T ^ (1 / 1000 : ℝ) * ResidueFamilyEstimates.oneInProof sc 5 ≤ ResidueFamilyEstimates.oneInProof sc 6 / 200 ∧ 1 / sc.T ≤ ResidueFamilyEstimates.oneInProof sc 6 / 200 ∧
      ResidueFamilyEstimates.oneInProof sc 6 ≤ ResidueFamilyEstimates.oneInProof sc 7 / 200 ∧ ResidueFamilyEstimates.oneInProof sc 1 ≤ ResidueFamilyEstimates.oneInProof sc 7 / 200 ∧
      1 / sc.T ≤ ResidueFamilyEstimates.oneInProof sc 7 / 200 ∧ ResidueFamilyEstimates.oneInProof sc 6 ≤ 1 / 8 := by
  have coefficientNormInProof : (1 : ℝ) ≤ sc.T := le_trans (one_le_pow₀ (by norm_num)) hscImpl.1
  have hT0Impl : (0 : ℝ) < sc.T := by linarith
  have hinv : 1 / sc.T = sc.T ^ (-(1 : ℝ)) := by rw [Real.rpow_neg_one, one_div]
  have e5 : sc.T ^ (1 / 1000 : ℝ) * ResidueFamilyEstimates.oneInProof sc 5 = sc.T ^ (-(757 / 243000 : ℝ)) := by
    rw [powIdentity_166, ← Real.rpow_add hT0Impl]
    norm_num
  have e6 : ResidueFamilyEstimates.oneInProof sc 6 = sc.T ^ (-(1 / 729 : ℝ)) := by rw [powIdentity_166]; norm_num
  have e7Impl : ResidueFamilyEstimates.oneInProof sc 7 = sc.T ^ (-(1 / 2187 : ℝ)) := by rw [powIdentity_166]; norm_num
  have e1 : ResidueFamilyEstimates.oneInProof sc 1 = sc.T ^ (-(1 / 3 : ℝ)) := by rw [powIdentity_166]; norm_num
  have g1 := completionIdentityLeSize hscImpl (a := 1 / 729) (b := 757 / 243000) (by norm_num)
  have g2 := completionIdentityLeSize hscImpl (a := 1 / 729) (b := 1) (by norm_num)
  have continuousLinearMapInProof := completionIdentityLeSize hscImpl (a := 1 / 2187) (b := 1 / 729) (by norm_num)
  have subgroupInProof_2 := completionIdentityLeSize hscImpl (a := 1 / 2187) (b := 1 / 3) (by norm_num)
  have decayLog := completionIdentityLeSize hscImpl (a := 1 / 2187) (b := 1) (by norm_num)
  have liftExistsNatGe := completionIdentityLeSize hscImpl (a := 0) (b := 1 / 729) (by norm_num)
  rw [neg_zero, Real.rpow_zero] at liftExistsNatGe
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [e5, e6]; linarith
  · rw [hinv, e6]; linarith
  · rw [e6, e7Impl]; linarith
  · rw [e1, e7Impl]; linarith
  · rw [hinv, e7Impl]; linarith
  · rw [e6]; linarith

end ArtinLSeries.ShiftedCoefficientFamilies.MeasureTheoryBigOperatorsTheory_2
