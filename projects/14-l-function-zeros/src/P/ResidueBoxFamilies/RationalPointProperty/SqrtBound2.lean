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


@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace ArtinLSeries.Base.SubringMatrixCondition_2.SqrtEqRpowRpowNegTheory

open ZeroFreeHalfPlane ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction ArtinLSeries.FamilyOperations ArtinLSeries.ResidueFamilyEstimates ArtinLSeries.RampProfiles ArtinLSeries.Filter

theorem sqrtBound_15 {sc : UltrafilterTendstoAtTopRepData} (hT : TendstoNhdsCondition sc) {M Λ : ℝ} (hM0Impl : 0 ≤ M) (hM : M ≤ sc.T ^ (1 / 1000 : ℝ))
    (hValueNonneg_23 : 0 ≤ Λ) (hΛ : Λ ≤ sc.T ^ (1 / 100 : ℝ)) :
    artinLSeries_4 sc / 2 * Real.sqrt M + Λ * toFunToLex (M * (sc.T ^ 4)⁻¹) (sc.T ^ (1 / 1000 : ℝ)) ≤ oneInProof sc 9 := by
  obtain ⟨hEqInProof_35, -, -⟩ := hT
  generalize hTdef : sc.T = T at hM hΛ hEqInProof_35 ⊢
  have expInProof_148 : (16 : ℝ) ≤ T :=
    le_trans (le_trans (by norm_num : (16 : ℝ) ≤ 10 ^ 2) (pow_le_pow_right₀ (by norm_num) (by norm_num))) hEqInProof_35
  have coefficientNormInProof : (1 : ℝ) ≤ T := le_trans (by norm_num) expInProof_148
  have hT0Impl : (0 : ℝ) < T := lt_of_lt_of_le (by norm_num) expInProof_148
  have hsq : Real.sqrt M ≤ T ^ (1 / 2000 : ℝ) := by
    calc Real.sqrt M ≤ Real.sqrt (T ^ (1 / 1000 : ℝ)) := Real.sqrt_le_sqrt hM
      _ = T ^ (1 / 2000 : ℝ) := by
        rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hT0Impl.le]; norm_num
  have hc : artinLSeries_4 sc = T ^ (-(1 / 27 : ℝ)) := by
    rw [artinLSeries_4, oneInProof, hTdef]; norm_num
  have hExpEqBy_11 : oneInProof sc 9 = (T ^ ((1 / 3 : ℝ) ^ 9))⁻¹ := by
    rw [oneInProof, hTdef, Real.rpow_neg hT0Impl.le]
  rw [hExpEqBy_11]
  obtain ⟨b, hb⟩ : ∃ b : ℝ, b = T ^ ((1 / 3 : ℝ) ^ 9) := ⟨_, rfl⟩
  rw [← hb]
  have hb0Impl : 0 < b := hb ▸ Real.rpow_pos_of_pos hT0Impl _
  have ht1Impl : artinLSeries_4 sc / 2 * Real.sqrt M ≤ b⁻¹ / 2 := by
    rw [hc]
    have hexpImpl : T ^ (-(1 / 27 : ℝ)) * T ^ (1 / 2000 : ℝ) ≤ b⁻¹ := by
      rw [← Real.rpow_add hT0Impl, hb, ← Real.rpow_neg hT0Impl.le]
      exact Real.rpow_le_rpow_of_exponent_le coefficientNormInProof (by norm_num)
    calc T ^ (-(1 / 27 : ℝ)) / 2 * Real.sqrt M ≤ T ^ (-(1 / 27 : ℝ)) / 2 * T ^ (1 / 2000 : ℝ) :=
          mul_le_mul_of_nonneg_left hsq (by positivity)
      _ = (T ^ (-(1 / 27 : ℝ)) * T ^ (1 / 2000 : ℝ)) / 2 := by ring
      _ ≤ b⁻¹ / 2 := by linarith
  have inlInProof_57 : 0 ≤ M * (T ^ 4)⁻¹ := by positivity
  have hPowEqPowLePowRight_4 : T ^ (1 / 1000 : ℝ) ≤ T := by
    calc T ^ (1 / 1000 : ℝ) ≤ T ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le coefficientNormInProof (by norm_num)
      _ = T := Real.rpow_one T
  have hτ : M * (T ^ 4)⁻¹ ≤ (T ^ 3)⁻¹ := by
    calc M * (T ^ 4)⁻¹ ≤ T * (T ^ 4)⁻¹ := mul_le_mul_of_nonneg_right (hM.trans hPowEqPowLePowRight_4) (by positivity)
      _ = (T ^ 3)⁻¹ := by
        rw [show T ^ 4 = T * T ^ 3 by ring, mul_inv, ← mul_assoc, mul_inv_cancel₀ hT0Impl.ne', one_mul]
  have hCardEqBy_20 : (M * (T ^ 4)⁻¹) ^ ((3 : ℝ) / 4) ≤ (T ^ 2)⁻¹ := by
    calc (M * (T ^ 4)⁻¹) ^ ((3 : ℝ) / 4) ≤ ((T ^ 3)⁻¹) ^ ((3 : ℝ) / 4) :=
          Real.rpow_le_rpow inlInProof_57 hτ (by norm_num)
      _ = T ^ ((-3 : ℝ) * (3 / 4)) := by
          rw [← Real.rpow_natCast, ← Real.rpow_neg hT0Impl.le, ← Real.rpow_mul hT0Impl.le]; norm_num
      _ ≤ T ^ (-2 : ℝ) := Real.rpow_le_rpow_of_exponent_le coefficientNormInProof (by norm_num)
      _ = (T ^ 2)⁻¹ := by rw [Real.rpow_neg hT0Impl.le]; norm_cast
  have hκ : toFunToLex (M * (T ^ 4)⁻¹) (T ^ (1 / 1000 : ℝ)) ≤ 2 / T := by
    have hinImpl : 3 * (M * (T ^ 4)⁻¹) ^ ((3 : ℝ) / 4) + M * (T ^ 4)⁻¹ * T ^ (1 / 1000 : ℝ) ≤ (2 / T) ^ 2 := by
      have h2 : M * (T ^ 4)⁻¹ * T ^ (1 / 1000 : ℝ) ≤ (T ^ 3)⁻¹ * T :=
        mul_le_mul hτ hPowEqPowLePowRight_4 (Real.rpow_nonneg hT0Impl.le _) (by positivity)
      have e1 : (T ^ 3)⁻¹ * T = (T ^ 2)⁻¹ := by
        rw [show T ^ 3 = T ^ 2 * T by ring, mul_inv, mul_assoc, inv_mul_cancel₀ hT0Impl.ne', mul_one]
      have e2 : (2 / T) ^ 2 = 4 * (T ^ 2)⁻¹ := by rw [div_pow, div_eq_mul_inv]; norm_num
      rw [e2]; linarith
    rw [ZeroFreeHalfPlane.toFunToLex, ← Real.sqrt_sq (by positivity : (0 : ℝ) ≤ 2 / T)]
    exact Real.sqrt_le_sqrt hinImpl
  have hCardIdentity_56 : Λ * toFunToLex (M * (T ^ 4)⁻¹) (T ^ (1 / 1000 : ℝ)) ≤ b⁻¹ / 2 := by
    have hab : T ^ (1 / 100 : ℝ) * b ≤ T ^ (1 / 2 : ℝ) := by
      rw [hb, ← Real.rpow_add hT0Impl]
      exact Real.rpow_le_rpow_of_exponent_le coefficientNormInProof (by norm_num)
    have hcc : T ^ (1 / 2 : ℝ) * T ^ (1 / 2 : ℝ) = T := by rw [← Real.rpow_add hT0Impl]; norm_num
    have lamInProof_97 : 4 ≤ T ^ (1 / 2 : ℝ) := by
      have e4 : (4 : ℝ) = (16 : ℝ) ^ (1 / 2 : ℝ) := by
        rw [show (16 : ℝ) = 4 ^ 2 by norm_num, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
      rw [e4]; exact Real.rpow_le_rpow (by norm_num) expInProof_148 (by norm_num)
    have key : 4 * (T ^ (1 / 100 : ℝ) * b) ≤ T := by
      calc 4 * (T ^ (1 / 100 : ℝ) * b) ≤ 4 * T ^ (1 / 2 : ℝ) := by linarith
        _ ≤ T ^ (1 / 2 : ℝ) * T ^ (1 / 2 : ℝ) :=
          mul_le_mul_of_nonneg_right lamInProof_97 (Real.rpow_nonneg hT0Impl.le _)
        _ = T := hcc
    have hValueNonneg_22 : 0 ≤ toFunToLex (M * (T ^ 4)⁻¹) (T ^ (1 / 1000 : ℝ)) := by rw [ZeroFreeHalfPlane.toFunToLex]; exact Real.sqrt_nonneg _
    have hb' : b ≠ 0 := hb0Impl.ne'
    have hT' : T ≠ 0 := hT0Impl.ne'
    calc Λ * toFunToLex (M * (T ^ 4)⁻¹) (T ^ (1 / 1000 : ℝ)) ≤ T ^ (1 / 100 : ℝ) * (2 / T) :=
          mul_le_mul hΛ hκ hValueNonneg_22 (Real.rpow_nonneg hT0Impl.le _)
      _ = (4 * (T ^ (1 / 100 : ℝ) * b) / T) * (b⁻¹ / 2) := by field_simp; ring
      _ ≤ 1 * (b⁻¹ / 2) := mul_le_mul_of_nonneg_right ((div_le_one hT0Impl).2 key) (by positivity)
      _ = b⁻¹ / 2 := one_mul _
  linarith

end ArtinLSeries.Base.SubringMatrixCondition_2.SqrtEqRpowRpowNegTheory
