import P.NumberFieldHouses.IdealNormBounds.AbcStatementRelativeInequalityAt
import P.NumberFieldHouses.IdealNormBounds.PolyCanonicalEmbedding

namespace Arithmetic.E.PosMatrixSubData
open Arithmetic Arithmetic.modularFormCard

theorem oneBoundUnfold : AbcStatementRelativeInequalityAt_7 := by
  intro d ε A A' h hA F _ _ hF x h0 h1
  have h2 := hA F hF x h0 h1
  have h3 := oneBound_5 F
  unfold logDiscr at h3
  have h4 := mul_le_mul_of_nonneg_right h (by linarith : 0 ≤ 1 + Real.log |(NumberField.discr F : ℝ)|)
  linarith

end Arithmetic.E.PosMatrixSubData
