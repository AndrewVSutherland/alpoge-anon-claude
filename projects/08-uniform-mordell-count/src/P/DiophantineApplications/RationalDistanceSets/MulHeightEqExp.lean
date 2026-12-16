module
public import P.DiophantineApplications.RationalDistanceSets.CorollariesCondition
public import P.DiophantineApplications.RationalDistanceHeights.IsFractionRingDivSurjective

public section

namespace Corollaries.RationalDistanceSets

open NumberField Height Module AbcStatement

variable {F : Type} [Field F] [NumberField F]


theorem corollariesEq (τ : F ≃ₐ[ℚ] F) (x : F) : ht (τ x) = ht x := isFractionRingDivSurjective F τ x

theorem finrankStrictBound_8 : (0 : ℝ) < finrank ℚ F := by exact_mod_cast finrank_pos

theorem valueNonneg_2 (x : F) : 0 ≤ ht x := div_nonneg (zero_le_logHeight₁ x) finrankStrictBound_8.le

theorem unfoldLogHeightEq (x : F) : ht x⁻¹ = ht x := by simp only [ht, logHeight₁_inv]

theorem unfoldLogHeightEq_2 (x : F) : ht (-x) = ht x := by simp only [ht, logHeight₁_neg]

theorem singleIdentity_7 : ht (1 : F) = 0 := by simp [ht]

theorem mulLeAdd_2 (x y : F) : ht (x * y) ≤ ht x + ht y := by
  rw [ht, ht, ht, ← add_div]
  exact div_le_div_of_nonneg_right (logHeight₁_mul_le x y) finrankStrictBound_8.le

theorem logBound_11 (x y : F) : ht (x / y) ≤ ht x + ht y := by
  rw [div_eq_mul_inv, ← unfoldLogHeightEq y]
  exact mulLeAdd_2 x y⁻¹

theorem addLeLog_2 (x y : F) : ht (x + y) ≤ ht x + ht y + Real.log 2 := by
  have h := logHeight₁_add_le x y
  rw [NumberField.totalWeight_eq_finrank] at h
  have hd := finrankStrictBound_8 (F := F)
  rw [ht, ht, ht, ← add_div, div_add' _ _ _ hd.ne']
  exact div_le_div_of_nonneg_right (by linarith) hd.le

theorem subLeLog (x y : F) : ht (x - y) ≤ ht x + ht y + Real.log 2 := by
  rw [sub_eq_add_neg, ← unfoldLogHeightEq_2 y]
  exact addLeLog_2 x (-y)

theorem mulHeightEqExp (x : F) : mulHeight₁ x = Real.exp (finrank ℚ F * ht x) := by
  rw [ht, mul_div_cancel₀ _ finrankStrictBound_8.ne', logHeight₁_eq_log_mulHeight₁,
    Real.exp_log (mulHeight₁_pos x)]

end Corollaries.RationalDistanceSets
