module
public import P.DiophantineApplications.SphereLatticePoints.LiftCondition

@[expose] public section

noncomputable section
namespace Arithmetic.IntegerPointCounting.OrderLinearOrderCondition

theorem hdiffHcast : CardConditionCondition_33 := by
  intro K K' hle hK n m hm r hr S hS hdiff
  have hRangeFilter : 0 ≤ (m : ℝ) ^ (1 / ((n : ℝ) + 1)) * (1 + r ^ 2 / √(m : ℝ)) := by positivity
  have hcast : (K n : ℝ) ≤ (K' n : ℝ) := by exact_mod_cast hle n
  calc (S.card : ℝ)
      ≤ (K n : ℝ) * (m : ℝ) ^ (1 / ((n : ℝ) + 1)) * (1 + r ^ 2 / √(m : ℝ)) := hK n m hm r hr S hS hdiff
    _ ≤ (K' n : ℝ) * (m : ℝ) ^ (1 / ((n : ℝ) + 1)) * (1 + r ^ 2 / √(m : ℝ)) := by
      rw [mul_assoc, mul_assoc]
      exact mul_le_mul_of_nonneg_right hcast hRangeFilter

end Arithmetic.IntegerPointCounting.OrderLinearOrderCondition
