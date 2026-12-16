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

namespace ArtinLSeries.Base.SubringMatrixCondition_2.SqrtEqRpowRpowNegOneTheory

open ZeroFreeHalfPlane ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction ArtinLSeries.FamilyOperations ArtinLSeries.ResidueFamilyEstimates ArtinLSeries.RampProfiles ArtinLSeries.Filter

theorem sqrtBound_26 {sc : UltrafilterTendstoAtTopRepData} (hT : TendstoNhdsCondition sc) {M Λ : ℝ} (hM0Impl : 0 ≤ M) (hM : M ≤ sc.T ^ (1 / 1000 : ℝ))
    (hValueNonneg_23 : 0 ≤ Λ) (hΛ : Λ ≤ sc.T ^ (1 / 100 : ℝ)) :
    Λ * toFunToLex ((sc.T ^ 9)⁻¹) (sc.T ^ (1 / 1000 : ℝ)) + oneInProof sc 3 + 2 * (oneInProof sc 2 * Real.sqrt M) ≤ oneInProof sc 9 := by
  obtain ⟨hEqInProof_35, -, -⟩ := hT
  have e2 : oneInProof sc 2 = sc.T ^ (-(1 / 9 : ℝ)) := by rw [ArtinLSeries.ResidueFamilyEstimates.oneInProof]; norm_num
  have e3Impl : oneInProof sc 3 = sc.T ^ (-(1 / 27 : ℝ)) := by rw [ArtinLSeries.ResidueFamilyEstimates.oneInProof]; norm_num
  have intermediateFieldIndepConditionMap : oneInProof sc 9 = sc.T ^ (-((1 / 3 : ℝ) ^ 9)) := rfl
  rw [e2, e3Impl, intermediateFieldIndepConditionMap]
  generalize hTdef : sc.T = T at hM hΛ hEqInProof_35 ⊢
  have expInProof_148 : (16 : ℝ) ≤ T :=
    le_trans (le_trans (by norm_num : (16 : ℝ) ≤ 10 ^ 2) (pow_le_pow_right₀ (by norm_num) (by norm_num))) hEqInProof_35
  have coefficientNormInProof : (1 : ℝ) ≤ T := le_trans (by norm_num) expInProof_148
  have hT0Impl : (0 : ℝ) < T := lt_of_lt_of_le (by norm_num) expInProof_148
  obtain ⟨u, hu⟩ : ∃ u : ℝ, u = T ^ (-(1 / 27 : ℝ)) := ⟨_, rfl⟩
  rw [← hu]
  have h5 : (5 : ℝ) ≤ T ^ (1 / 54 : ℝ) := by
    have hp : (5 : ℝ) ^ 54 ≤ T :=
      calc (5 : ℝ) ^ 54 ≤ 10 ^ 54 := by norm_num
        _ ≤ 10 ^ 5000 := pow_le_pow_right₀ (by norm_num) (by norm_num)
        _ ≤ T := hEqInProof_35
    have e5 : (5 : ℝ) = ((5 : ℝ) ^ 54) ^ (1 / 54 : ℝ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
    calc (5 : ℝ) = ((5 : ℝ) ^ 54) ^ (1 / 54 : ℝ) := e5
      _ ≤ T ^ (1 / 54 : ℝ) := Real.rpow_le_rpow (by positivity) hp (by norm_num)
  have h4 : 5 * u ≤ T ^ (-((1 / 3 : ℝ) ^ 9)) := by
    have hs : u = T ^ (-(1 / 54 : ℝ)) * T ^ (-(1 / 54 : ℝ)) := by
      rw [hu, ← Real.rpow_add hT0Impl]; norm_num
    have hpos : 0 < T ^ (1 / 54 : ℝ) := Real.rpow_pos_of_pos hT0Impl _
    have hs1 : 5 * T ^ (-(1 / 54 : ℝ)) ≤ 1 := by
      rw [Real.rpow_neg hT0Impl.le, ← div_eq_mul_inv, div_le_one hpos]; exact h5
    have hs2Impl : T ^ (-(1 / 54 : ℝ)) ≤ T ^ (-((1 / 3 : ℝ) ^ 9)) :=
      Real.rpow_le_rpow_of_exponent_le coefficientNormInProof (by norm_num)
    have hnn : 0 ≤ T ^ (-(1 / 54 : ℝ)) := Real.rpow_nonneg hT0Impl.le _
    calc 5 * u = (5 * T ^ (-(1 / 54 : ℝ))) * T ^ (-(1 / 54 : ℝ)) := by rw [hs]; ring
      _ ≤ 1 * T ^ (-(1 / 54 : ℝ)) := mul_le_mul_of_nonneg_right hs1 hnn
      _ ≤ T ^ (-((1 / 3 : ℝ) ^ 9)) := by rw [one_mul]; exact hs2Impl
  have hsq : Real.sqrt M ≤ T ^ (1 / 2000 : ℝ) := by
    calc Real.sqrt M ≤ Real.sqrt (T ^ (1 / 1000 : ℝ)) := Real.sqrt_le_sqrt hM
      _ = T ^ (1 / 2000 : ℝ) := by
        rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hT0Impl.le]; norm_num
  have hE2Impl : 2 * (T ^ (-(1 / 9 : ℝ)) * Real.sqrt M) ≤ 2 * u := by
    have hexpImpl : T ^ (-(1 / 9 : ℝ)) * T ^ (1 / 2000 : ℝ) ≤ u := by
      rw [hu, ← Real.rpow_add hT0Impl]
      exact Real.rpow_le_rpow_of_exponent_le coefficientNormInProof (by norm_num)
    have := mul_le_mul_of_nonneg_left hsq (Real.rpow_nonneg hT0Impl.le (-(1 / 9 : ℝ)))
    linarith
  have hPowEqPowLePowRight_4 : T ^ (1 / 1000 : ℝ) ≤ T := by
    calc T ^ (1 / 1000 : ℝ) ≤ T ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le coefficientNormInProof (by norm_num)
      _ = T := Real.rpow_one T
  have inlInProof_57 : 0 ≤ (T ^ 9)⁻¹ := by positivity
  have hτ : (T ^ 9)⁻¹ ≤ (T ^ 3)⁻¹ := inv_anti₀ (by positivity) (pow_le_pow_right₀ coefficientNormInProof (by norm_num))
  have hCardEqBy_20 : ((T ^ 9)⁻¹) ^ ((3 : ℝ) / 4) ≤ (T ^ 2)⁻¹ := by
    calc ((T ^ 9)⁻¹) ^ ((3 : ℝ) / 4) ≤ ((T ^ 3)⁻¹) ^ ((3 : ℝ) / 4) :=
          Real.rpow_le_rpow inlInProof_57 hτ (by norm_num)
      _ = T ^ ((-3 : ℝ) * (3 / 4)) := by
          rw [← Real.rpow_natCast, ← Real.rpow_neg hT0Impl.le, ← Real.rpow_mul hT0Impl.le]; norm_num
      _ ≤ T ^ (-2 : ℝ) := Real.rpow_le_rpow_of_exponent_le coefficientNormInProof (by norm_num)
      _ = (T ^ 2)⁻¹ := by rw [Real.rpow_neg hT0Impl.le]; norm_cast
  have hκ : toFunToLex ((T ^ 9)⁻¹) (T ^ (1 / 1000 : ℝ)) ≤ 2 / T := by
    have hinImpl : 3 * ((T ^ 9)⁻¹) ^ ((3 : ℝ) / 4) + (T ^ 9)⁻¹ * T ^ (1 / 1000 : ℝ) ≤ (2 / T) ^ 2 := by
      have h2 : (T ^ 9)⁻¹ * T ^ (1 / 1000 : ℝ) ≤ (T ^ 3)⁻¹ * T :=
        mul_le_mul hτ hPowEqPowLePowRight_4 (Real.rpow_nonneg hT0Impl.le _) (by positivity)
      have e1 : (T ^ 3)⁻¹ * T = (T ^ 2)⁻¹ := by
        rw [show T ^ 3 = T ^ 2 * T by ring, mul_inv, mul_assoc, inv_mul_cancel₀ hT0Impl.ne', mul_one]
      have e2' : (2 / T) ^ 2 = 4 * (T ^ 2)⁻¹ := by rw [div_pow, div_eq_mul_inv]; norm_num
      rw [e2']; linarith
    rw [ZeroFreeHalfPlane.toFunToLex, ← Real.sqrt_sq (by positivity : (0 : ℝ) ≤ 2 / T)]
    exact Real.sqrt_le_sqrt hinImpl
  have hCardIdentity_56 : Λ * toFunToLex ((T ^ 9)⁻¹) (T ^ (1 / 1000 : ℝ)) ≤ 2 * u := by
    have hValueNonneg_22 : 0 ≤ toFunToLex ((T ^ 9)⁻¹) (T ^ (1 / 1000 : ℝ)) := by
      rw [ZeroFreeHalfPlane.toFunToLex]; exact Real.sqrt_nonneg _
    have hexpImpl : T ^ (1 / 100 : ℝ) * T⁻¹ ≤ u := by
      rw [hu, ← Real.rpow_neg_one, ← Real.rpow_add hT0Impl]
      exact Real.rpow_le_rpow_of_exponent_le coefficientNormInProof (by norm_num)
    calc Λ * toFunToLex ((T ^ 9)⁻¹) (T ^ (1 / 1000 : ℝ)) ≤ T ^ (1 / 100 : ℝ) * (2 / T) :=
          mul_le_mul hΛ hκ hValueNonneg_22 (Real.rpow_nonneg hT0Impl.le _)
      _ = 2 * (T ^ (1 / 100 : ℝ) * T⁻¹) := by ring
      _ ≤ 2 * u := by linarith
  linarith

end ArtinLSeries.Base.SubringMatrixCondition_2.SqrtEqRpowRpowNegOneTheory
