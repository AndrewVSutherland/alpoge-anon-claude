module
public import P.DiophantineApplications.SphereLatticePoints.NcardConditionCondition

public section

namespace Arithmetic.IntegerPointCounting.arithmeticAbelianHeights_3

theorem abelDotProductAdd : ArithmeticCondition_115 := by
  intro d m x₁ x₂ x₃ x₄ h₁ h₂ h₃ h₄ h
  have hx : x₄ = x₁ + x₂ - x₃ := by rw [h]; abel
  subst hx
  simp only [arithmeticInProof_14, dotProduct_add, add_dotProduct, sub_dotProduct, dotProduct_sub,
    dotProduct_comm x₂ x₁, dotProduct_comm x₃ x₁, dotProduct_comm x₃ x₂] at h₁ h₂ h₃ h₄ ⊢
  refine ⟨?_, ?_, ?_⟩ <;> linarith

end Arithmetic.IntegerPointCounting.arithmeticAbelianHeights_3
