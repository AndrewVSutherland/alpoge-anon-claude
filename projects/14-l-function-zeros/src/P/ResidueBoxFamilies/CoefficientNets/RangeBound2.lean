module

public import P.ResidueBoxFamilies.CoefficientNets.ArtinLSeries

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinLSeries.Filter.MeasureTheoryRpowLeRpowTheory.RpowAddOneRpowIntCastTheory

open ZeroFreeHalfPlane ArithmeticProofFramework

theorem rangeBound_51 {sc : UltrafilterTendstoAtTopRepData} (hT : ResidueFamilyEstimates.TendstoNhdsCondition sc) {κ m : ℕ} {B N : ℝ} (hN : 0 < N) (hB₀ : 0 ≤ B)
    (hBN : B * sc.T ^ 4 ≤ N) (hκ : (κ : ℝ) * (m + 1) ≤ sc.T ^ (1 / 1000 : ℝ)) :
    ∑ _i ∈ Finset.range m, 2 * toFunToLex (κ * (m + 1) * B / N) (κ * (m + 1) * Real.log 3) ≤ ResidueFamilyEstimates.oneInProof sc 5 := by
  have coefficientNormInProof : (1 : ℝ) ≤ sc.T := le_trans (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 10)) hT.1
  have hT0Impl : (0 : ℝ) < sc.T := by linarith
  have pointsInProof_13 : (36 : ℝ) ≤ sc.T :=
    le_trans (by norm_num : (36 : ℝ) ≤ 10 ^ 2)
      (le_trans (pow_le_pow_right₀ (by norm_num) (by norm_num : 2 ≤ 5000)) hT.1)
  have hErrBound : ResidueFamilyEstimates.oneInProof sc 5 = sc.T ^ (-((1 / 3 : ℝ) ^ 5)) := rfl
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, hErrBound]
  rcases Nat.eq_zero_or_pos κ with hValueNonneg_22 | hValueNonneg_22
  · subst hValueNonneg_22
    have hk0Impl : toFunToLex 0 0 = 0 := by
      unfold toFunToLex
      rw [Real.zero_rpow (by norm_num)]
      simp
    simp only [Nat.cast_zero, zero_mul, zero_div, hk0Impl, mul_zero]
    exact (Real.rpow_pos_of_pos hT0Impl _).le
  have hu1 : sc.T ^ (1 / 1000 : ℝ) ≤ sc.T := by
    calc sc.T ^ (1 / 1000 : ℝ) ≤ sc.T ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le coefficientNormInProof (by norm_num)
      _ = sc.T := Real.rpow_one _
  have hOneStrictBound_3 : (1 : ℝ) ≤ κ := by exact_mod_cast hValueNonneg_22
  have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  have hm : (m : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ) := by nlinarith [mul_nonneg (sub_nonneg.mpr hOneStrictBound_3) (by linarith : (0 : ℝ) ≤ m + 1)]
  have hS : (κ : ℝ) * (m + 1) ≤ sc.T := hκ.trans hu1
  have hS0 : 0 ≤ (κ : ℝ) * (m + 1) := by positivity
  have hSetoid : B / N ≤ (sc.T ^ 4)⁻¹ := by
    rw [div_le_iff₀ hN]
    have hcoordEach_2 : 0 < sc.T ^ 4 := by positivity
    calc B = B * sc.T ^ 4 * (sc.T ^ 4)⁻¹ := by field_simp
      _ ≤ N * (sc.T ^ 4)⁻¹ := by gcongr
      _ = (sc.T ^ 4)⁻¹ * N := mul_comm _ _
  have inlInProof_57 : 0 ≤ (κ : ℝ) * (m + 1) * B / N := by positivity
  have hτ : (κ : ℝ) * (m + 1) * B / N ≤ sc.T ^ (-3 : ℝ) := by
    calc (κ : ℝ) * (m + 1) * B / N = ((κ : ℝ) * (m + 1)) * (B / N) := by ring
      _ ≤ sc.T * (sc.T ^ 4)⁻¹ := mul_le_mul hS hSetoid (div_nonneg hB₀ hN.le) hT0Impl.le
      _ = sc.T ^ (-3 : ℝ) := by
        rw [show (-3 : ℝ) = ((-3 : ℤ) : ℝ) by norm_num, Real.rpow_intCast, zpow_neg]
        field_simp
  have hCardEqBy_20 : ((κ : ℝ) * (m + 1) * B / N) ^ ((3 : ℝ) / 4) ≤ sc.T ^ (-2 : ℝ) := by
    calc ((κ : ℝ) * (m + 1) * B / N) ^ ((3 : ℝ) / 4) ≤ (sc.T ^ (-3 : ℝ)) ^ ((3 : ℝ) / 4) :=
          Real.rpow_le_rpow inlInProof_57 hτ (by norm_num)
      _ = sc.T ^ ((-3 : ℝ) * (3 / 4)) := (Real.rpow_mul hT0Impl.le _ _).symm
      _ ≤ sc.T ^ (-2 : ℝ) := Real.rpow_le_rpow_of_exponent_le coefficientNormInProof (by norm_num)
  have realInProof_36 : Real.log 3 ≤ 2 := by
    have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 3 by norm_num)
    linarith
  have hLogEqLogNonneg_95 : 0 ≤ Real.log 3 := Real.log_nonneg (by norm_num)
  have hh : (κ : ℝ) * (m + 1) * Real.log 3 ≤ 2 * sc.T := by
    calc (κ : ℝ) * (m + 1) * Real.log 3 ≤ sc.T * 2 := mul_le_mul hS realInProof_36 hLogEqLogNonneg_95 hT0Impl.le
      _ = 2 * sc.T := mul_comm _ _
  have listHeightLog : 0 ≤ (κ : ℝ) * (m + 1) * Real.log 3 := mul_nonneg hS0 hLogEqLogNonneg_95
  have hLogCard_2 : (κ : ℝ) * (m + 1) * B / N * ((κ : ℝ) * (m + 1) * Real.log 3) ≤ 2 * sc.T ^ (-2 : ℝ) := by
    calc (κ : ℝ) * (m + 1) * B / N * ((κ : ℝ) * (m + 1) * Real.log 3) ≤ sc.T ^ (-3 : ℝ) * (2 * sc.T) :=
          mul_le_mul hτ hh listHeightLog (Real.rpow_nonneg hT0Impl.le _)
      _ = 2 * (sc.T ^ (-3 : ℝ) * sc.T) := by ring
      _ = 2 * sc.T ^ (-2 : ℝ) := by
        rw [← Real.rpow_add_one hT0Impl.ne']
        norm_num
  have hk : toFunToLex ((κ : ℝ) * (m + 1) * B / N) ((κ : ℝ) * (m + 1) * Real.log 3) ≤ 3 * sc.T ^ (-1 : ℝ) := by
    unfold toFunToLex
    have hsq : (3 * sc.T ^ (-1 : ℝ)) ^ 2 = 9 * sc.T ^ (-2 : ℝ) := by
      rw [mul_pow, ← Real.rpow_natCast (sc.T ^ (-1 : ℝ)) 2, ← Real.rpow_mul hT0Impl.le]
      norm_num
    have h2 := Real.rpow_nonneg hT0Impl.le (-2 : ℝ)
    calc Real.sqrt (3 * ((κ : ℝ) * (m + 1) * B / N) ^ ((3 : ℝ) / 4) +
          (κ : ℝ) * (m + 1) * B / N * ((κ : ℝ) * (m + 1) * Real.log 3))
        ≤ Real.sqrt ((3 * sc.T ^ (-1 : ℝ)) ^ 2) := Real.sqrt_le_sqrt (by rw [hsq]; linarith)
      _ = 3 * sc.T ^ (-1 : ℝ) := Real.sqrt_sq (by positivity)
  have hk0Impl : 0 ≤ toFunToLex ((κ : ℝ) * (m + 1) * B / N) ((κ : ℝ) * (m + 1) * Real.log 3) := Real.sqrt_nonneg _
  have h6Impl : (6 : ℝ) ≤ sc.T ^ ((1 : ℝ) / 2) := by
    have e6 : (6 : ℝ) = (36 : ℝ) ^ ((1 : ℝ) / 2) := by
      rw [show (36 : ℝ) = 6 ^ 2 by norm_num, ← Real.rpow_natCast (6 : ℝ) 2, ← Real.rpow_mul (by norm_num)]
      norm_num
    rw [e6]
    exact Real.rpow_le_rpow (by norm_num) pointsInProof_13 (by norm_num)
  calc (m : ℝ) * (2 * toFunToLex ((κ : ℝ) * (m + 1) * B / N) ((κ : ℝ) * (m + 1) * Real.log 3))
      ≤ sc.T ^ (1 / 1000 : ℝ) * (2 * (3 * sc.T ^ (-1 : ℝ))) :=
        mul_le_mul hm (by linarith) (by positivity) (by positivity)
    _ = 6 * (sc.T ^ (1 / 1000 : ℝ) * sc.T ^ (-1 : ℝ)) := by ring
    _ ≤ sc.T ^ ((1 : ℝ) / 2) * (sc.T ^ (1 / 1000 : ℝ) * sc.T ^ (-1 : ℝ)) :=
        mul_le_mul_of_nonneg_right h6Impl (by positivity)
    _ = sc.T ^ ((1 : ℝ) / 2 + 1 / 1000 + (-1)) := by rw [Real.rpow_add hT0Impl, Real.rpow_add hT0Impl]; ring
    _ ≤ sc.T ^ (-((1 / 3 : ℝ) ^ 5)) := Real.rpow_le_rpow_of_exponent_le coefficientNormInProof (by norm_num)

end ArtinLSeries.Filter.MeasureTheoryRpowLeRpowTheory.RpowAddOneRpowIntCastTheory

end
