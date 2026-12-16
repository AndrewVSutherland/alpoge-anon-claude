import P.BombieriLangHeights.AmpleCotangent.NumberFieldLogHeightCondition
import P.BombieriLangHeights.AmpleCotangent.HomogeneousIsHomogeneousC

noncomputable section

namespace Arithmetic.TangentFormHeights.NumberFieldMvPolynomialCondition_3

open MvPolynomial

theorem unfoldAeval_2 : AevalIsHomogeneousCondition := by
  intro F τ _ Λ s z q y b a
  classical
  unfold aevalInProof_2
  convert AmpleCotangent.HomogeneousSubmoduleIsHomogeneousTheory.aevalIsHomogeneous_2 (s.homogeneous (a, b)) _ ?_
  rintro (l | l)
  · exact isHomogeneous_C _ _
  · simp only [Sum.elim_inr]
    rw [← zero_add 1]
    refine IsHomogeneous.mul ?_ (IsHomogeneous.sum _ _ _ fun j _ ↦ isHomogeneous_C_mul_X _ _)
    split_ifs
    · exact isHomogeneous_C _ _
    · simpa using isHomogeneous_one (Fin q) F

end Arithmetic.TangentFormHeights.NumberFieldMvPolynomialCondition_3
