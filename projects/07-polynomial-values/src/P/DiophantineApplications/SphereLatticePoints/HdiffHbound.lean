module
public import P.DiophantineApplications.SphereLatticePoints.FactorialCardConditionCondition

@[expose] public section

noncomputable section
namespace Arithmetic.IntegerPointCounting.OrderLinearOrderCondition

theorem hdiffHbound_2 : FactorialCardConditionCondition := by
  intro m₀ hdiffInProof n m hm r hr S hS hdiff
  have hε : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
  have hbound := hdiffInProof (1 / ((n : ℝ) + 1)) hε m hm r hr S hS hdiff
  have hRangeFilter : 0 ≤ (m : ℝ) ^ (1 / ((n : ℝ) + 1)) * (1 + r ^ 2 / √(m : ℝ)) := by positivity
  have hceil : factorialInProof_91 m₀ (1 / ((n : ℝ) + 1)) ≤ (⌈factorialInProof_91 m₀ (1 / ((n : ℝ) + 1))⌉₊ : ℝ) := Nat.le_ceil _
  calc (S.card : ℝ)
      ≤ factorialInProof_91 m₀ (1 / ((n : ℝ) + 1)) * (m : ℝ) ^ (1 / ((n : ℝ) + 1)) * (1 + r ^ 2 / √(m : ℝ)) := hbound
    _ ≤ (⌈factorialInProof_91 m₀ (1 / ((n : ℝ) + 1))⌉₊ : ℝ) * (m : ℝ) ^ (1 / ((n : ℝ) + 1)) * (1 + r ^ 2 / √(m : ℝ)) := by
      rw [mul_assoc, mul_assoc]
      exact mul_le_mul_of_nonneg_right hceil hRangeFilter

end Arithmetic.IntegerPointCounting.OrderLinearOrderCondition
