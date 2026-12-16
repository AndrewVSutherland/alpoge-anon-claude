import P.AbcPolynomialMethod.PrimitiveElementConstants.PrimitiveElementConstant
import P.AbcPolynomialMethod.TowerConstants.Below

namespace Arithmetic.E
open modularFormCard AbcStatement

namespace LamIdentityAbcStatementCondition

variable {h y c c' a b : ℕ}

theorem BelowInProof.exp (ha : BelowInProof h y c a) : BelowInProof (h + 1) y c (2 ^ a) :=
  Nat.pow_le_pow_right two_pos ha
variable (hy : 20 ≤ y) {k : ℕ} (hk : BelowInProof h y 0 k)
include hy hk

omit hy hk

end LamIdentityAbcStatementCondition
open LamIdentityAbcStatementCondition

end Arithmetic.E
