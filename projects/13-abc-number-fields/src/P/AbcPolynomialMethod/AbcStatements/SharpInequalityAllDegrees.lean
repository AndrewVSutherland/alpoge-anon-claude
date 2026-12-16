import P.AbcPolynomialMethod.AbcStatements.Tower
import P.AbcPolynomialMethod.AbcStatements.SharpInequalityAt

section

namespace AbcStatement

def SharpInequalityAllDegrees : Prop := ∀ d n : ℕ,
  SharpInequalityAt d (1 / (n + 1)) (2 ^ 2 ^ 2 ^ ((d + 3).factorial ^ (80 * (d + 1)) * (n + 2) ^ (d + 1)) : ℕ)

end AbcStatement
