import P.AbcPolynomialMethod.AbcStatements.SharpInequalityAllDegrees
import P.AbcPolynomialMethod.AbcStatements.RelativeAt

namespace Arithmetic.RelativeForm
open NumberField

theorem sharpInequalityAllDegrees_of_relativeAt (h : RelativeAtTowerCondition) : AbcStatement.SharpInequalityAllDegrees :=
  fun d n F _ _ hF x h₀ h₁ => by
  have := h d n ℚ F hF x h₀ h₁
  rw [hF] at this
  simpa [discr_rat, AbcStatement.tower] using this

end Arithmetic.RelativeForm
