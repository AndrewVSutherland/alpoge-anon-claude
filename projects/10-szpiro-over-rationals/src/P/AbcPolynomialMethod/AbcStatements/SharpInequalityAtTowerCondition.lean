module
public import P.AbcPolynomialMethod.AbcStatements.Tower
public import P.AbcPolynomialMethod.AbcStatements.SharpInequalityAt

@[expose] public section

namespace AbcStatement

def SharpInequalityAtTowerCondition_2 : Prop := ∀ d n : ℕ, SharpInequalityAt d (1 / (n + 1)) (tower (100 * (d + 1)) (d + n) : ℕ)

end AbcStatement
