module
public import P.SzpiroConjecture.CanonicalHeightBounds.CorollariesCondition

public section

namespace Corollaries

open Height Real

private lemma logHeightBound_25 (a b x : ℚ) :
    logHeight₁ (a * x + b) ≤
      logHeight₁ x + (totalWeight ℚ * log 2 + logHeight₁ a + logHeight₁ b) := by
  have h₁ := logHeight₁_add_le (a * x) b
  have h₂ := logHeight₁_mul_le a x
  linarith

private lemma logHeightBound_45 {a : ℚ} (ha : a ≠ 0) (b x : ℚ) :
    logHeight₁ x ≤
      logHeight₁ (a * x + b) + (totalWeight ℚ * log 2 + logHeight₁ a + logHeight₁ b) := by
  have hx : x = a⁻¹ * ((a * x + b) - b) := by field_simp; ring
  have h₁ := logHeight₁_mul_le a⁻¹ ((a * x + b) - b)
  have h₂ := logHeight₁_sub_le (a * x + b) b
  rw [logHeight₁_inv] at h₁
  rw [← hx] at h₁
  linarith

theorem totalWeightLog : HeightLogHeightCondition := by
  intro a b ha
  refine ⟨totalWeight ℚ * log 2 + logHeight₁ a + logHeight₁ b, fun x ↦ ?_⟩
  rw [abs_sub_le_iff]
  constructor
  · linarith [logHeightBound_25 a b x]
  · linarith [logHeightBound_45 ha b x]

end Corollaries
