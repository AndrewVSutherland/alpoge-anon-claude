module
public import P.AbcPolynomialMethod.AbcStatements.Tower

@[expose] public section

namespace AbcStatement

def NaturalInequalityAtTowerCondition : Prop := ∀ n : ℕ, NaturalInequalityAt (1 / (n + 1)) (tower 3 (10 ^ 6 * (n + 2)) : ℕ)

def RelativeInequalityAtTowerCondition : Prop := ∀ d t : ℕ, RelativeInequalityAt d (1 / (t + 1)) (tower 2 (5 * 10 ^ 5 * 2 ^ d * (t + 2)) : ℕ)

end AbcStatement
